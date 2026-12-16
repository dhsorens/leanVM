import PcsProofs.Transcript.Sponge
import PcsProofs.Transcript.Library
import VerifierProofs.FieldExtra

/-!
# The transport's moves

`ProverState`'s operations (`crates/fiat_shamir_prover/src/transcript.rs`), as extracted: each
moves the Rust transcript one move of the script and of the verifier's program along the
statement's run (`At`, `Run.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm lane toState)
open fiat_shamir_prover fiat_shamir_prover.transcript

namespace PcsProofs.Transcript.Moves

variable {α β : Type}

theorem bytes_append (a b : List Std.U8) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append

theorem bytes_length (a : List Std.U8) : (bytes a).length = a.length := List.length_map _

theorem toBytes_length (x : E) : (E.toBytes x).length = 24 := by
  simp [E.toBytes, VerifierProofs.K.toBytes_length]

theorem ds_observe : DS_OBSERVE = 1#u64 := by
  unfold DS_OBSERVE
  rfl

/-! ## `send` -/

/-- **`send` appends a scalar's 24 bytes to the proof**, where they fit. -/
theorem send_spec (ps : PS) (c0 c1 c2 : Std.U64) (h : ps.proof.val.length + 24 ≤ Usize.max) :
    ∃ v : alloc.vec.Vec Std.U8,
      ProverState.send scalar search ps (Array.make 3#usize [c0, c1, c2]) =
        ok { ps with proof := v } ∧
      bytes v.val = bytes ps.proof.val ++ E.toBytes ⟨⟨lane c0⟩, ⟨lane c1⟩, ⟨lane c2⟩⟩ := by
  obtain ⟨e, he, hev⟩ := VerifierProofs.E.new_spec c0 c1 c2
  obtain ⟨b, hb, hbv⟩ := VerifierProofs.E.to_bytes_spec e
  obtain ⟨v, hv, hvv⟩ := Library.extend_array ps.proof b h
  refine ⟨v, ?_, by rw [hvv, bytes_append, hbv, hev]⟩
  unfold ProverState.send
  rw [Keccak256Proofs.Hasher.array_index_usize _ 0#usize (by decide), Aeneas.Std.bind_ok,
    Keccak256Proofs.Hasher.array_index_usize _ 1#usize (by decide), Aeneas.Std.bind_ok,
    Keccak256Proofs.Hasher.array_index_usize _ 2#usize (by decide), Aeneas.Std.bind_ok]
  show (do
    let e ← verifier.field.E.new c0 c1 c2
    let a1 ← verifier.field.E.to_bytes e
    let v ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
      (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.U8 24#usize) ps.proof a1
    ok { ps with proof := v }) = _
  exact (Keccak256Proofs.bind_of_eq he _).trans
    ((Keccak256Proofs.bind_of_eq hb _).trans (Keccak256Proofs.bind_of_eq hv _))

/-! ## `add_scalar` -/

/-- **`add_scalar` is a `send` against a `read`.** -/
theorem add_scalar_at (fuel : Nat) (ps : PS) (x : F192) (kP : E → VerifierProgram α)
    (kS : Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps (.read kP) (.send (toE x) kS) cs proof) :
    ∃ ps', ProverState.add_scalar scalar search ps x = ok ps' ∧
      At fuel ps' (kP (toE x)) kS cs proof := by
  obtain ⟨⟨sp, rest, hfs, hrun, hproof, hfit⟩, hg⟩ := h
  rw [runTo] at hrun
  obtain ⟨⟨rest', b⟩, hr, hrest⟩ := Option.map_eq_some_iff.mp hrun
  simp only [Script.msgOf, Script.afterSend, Prod.mk.injEq] at hr hrest
  obtain ⟨rfl, rfl⟩ := hrest
  obtain ⟨fs', habs, hfs', hg'⟩ := Sponge.absorb_spec ps.fs sp hfs hg x 1#u64
  have hlen := toBytes_length (toE x)
  have hl := congrArg List.length hproof
  simp only [List.length_append, bytes_length, hlen] at hl
  obtain ⟨v, hsend, hv⟩ := send_spec { ps with fs := fs' } x.c0 x.c1 x.c2
    (by show ps.proof.val.length + 24 ≤ Usize.max; omega)
  refine ⟨{ ps with fs := fs', proof := v }, ?_, ⟨_, rest', hfs', hr, ?_, hfit⟩, hg'⟩
  · unfold ProverState.add_scalar FiatShamirState.observe
    rw [ds_observe, habs, Aeneas.Std.bind_ok]
    exact (Keccak256Proofs.bind_of_eq (Field.to_limbs_spec x) _).trans hsend
  · rw [hproof]
    show _ = bytes v.val ++ rest' ++ openingsOf ps
    rw [hv]
    simp only [List.append_assoc]
    rfl

end PcsProofs.Transcript.Moves
