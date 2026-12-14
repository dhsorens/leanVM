import VerifierProofs.Field
import VerifierProofs.FieldExtra.Loops
import Keccak256Proofs.Sponge
import Keccak256Proofs.Library

/-!
# The fields' bytes and powers: `to_bytes` and `powers` of `crates/verifier/src/field.rs`

The three functions of `field.rs` that gained bodies after `VerifierProofs/Field.lean` was stated:
`K::to_bytes` and `E::to_bytes` against the statement's `K.toBytes` and `E.toBytes`
(`formal/Statement/Field.lean`), and `powers` against the statement's `powers`
(`formal/Statement/Verifier/Multilinear.lean`). Bytes are read through `Keccak256Proofs.bytes`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open Keccak256Proofs (bytes bind_of_eq)

namespace VerifierProofs

/-- `u64::to_le_bytes`: the statement's bytes of the `K` word the lane stands for. -/
theorem to_le_bytes_toK (x : Std.U64) :
    ∃ a, core.num.U64.to_le_bytes x = ok a ∧ bytes a.val = K.toBytes (toK x) :=
  Keccak256Proofs.Sponge.to_le_bytes_eq x

/-- `K::to_bytes`: the statement's eight little-endian bytes. -/
theorem K.to_bytes_spec (a : verifier.field.K) :
    ∃ b, verifier.field.K.to_bytes a = ok b ∧ bytes b.val = K.toBytes (toK a) :=
  to_le_bytes_toK a

theorem K.toBytes_length (a : K) : (K.toBytes a).length = 8 := by
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- `E::to_bytes`: the statement's 24 bytes, limb `0` first. -/
theorem E.to_bytes_spec (a : verifier.field.E) :
    ∃ b, verifier.field.E.to_bytes a = ok b ∧ bytes b.val = E.toBytes (toE a) := by
  obtain ⟨z, hz, hzv⟩ :=
    Keccak256Proofs.array_repeat 24#usize core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u8
  obtain ⟨a0, ha0, hb0⟩ := to_le_bytes_toK a.c0
  obtain ⟨a1, ha1, hb1⟩ := to_le_bytes_toK a.c1
  obtain ⟨a2, ha2, hb2⟩ := to_le_bytes_toK a.c2
  obtain ⟨s, back, hs, hsv, hback⟩ :=
    Keccak256Proofs.array_index_mut_range_to z 8#usize (by decide)
  have hc0 : core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s a0.to_slice =
      ok a0.to_slice := Keccak256Proofs.copy_from_slice_u8 _ _ (by simp [hsv, hzv])
  obtain ⟨s3, back1, hs3, hs3v, hback1⟩ :=
    Keccak256Proofs.array_index_mut_range (back a0.to_slice) 8#usize 16#usize (by decide)
      (by decide)
  have hc1 : core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s3 a1.to_slice =
      ok a1.to_slice := Keccak256Proofs.copy_from_slice_u8 _ _ (by
        have := (back a0.to_slice).property
        simp [hs3v, List.slice])
  obtain ⟨s6, back2, hs6, hs6v, hback2⟩ :=
    Keccak256Proofs.array_index_mut_range_from (back1 a1.to_slice) 16#usize (by decide)
  have hc2 : core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s6 a2.to_slice =
      ok a2.to_slice := Keccak256Proofs.copy_from_slice_u8 _ _ (by
        have := (back1 a1.to_slice).property
        simp [hs6v])
  refine ⟨back2 a2.to_slice, ?_, ?_⟩
  · unfold verifier.field.E.to_bytes
    refine (bind_of_eq hz _).trans ?_
    refine (bind_of_eq hs _).trans ?_
    refine (bind_of_eq ha0 _).trans ?_
    refine (bind_of_eq (v := a0.to_slice) rfl _).trans ?_
    refine (bind_of_eq hc0 _).trans ?_
    refine (bind_of_eq hs3 _).trans ?_
    refine (bind_of_eq ha1 _).trans ?_
    refine (bind_of_eq (v := a1.to_slice) rfl _).trans ?_
    refine (bind_of_eq hc1 _).trans ?_
    refine (bind_of_eq hs6 _).trans ?_
    refine (bind_of_eq ha2 _).trans ?_
    refine (bind_of_eq (v := a2.to_slice) rfl _).trans ?_
    exact (bind_of_eq hc2 _).trans rfl
  · have l0 := K.toBytes_length (toK a.c0)
    have l1 := K.toBytes_length (toK a.c1)
    have l2 := K.toBytes_length (toK a.c2)
    have hz' : bytes z.val = List.replicate 8 0 ++ List.replicate 8 0 ++ List.replicate 8 0 := by
      rw [hzv]; exact Keccak256Proofs.bytes_replicate_zero 24
    rw [hback2, Keccak256Proofs.bytes_setSlice!, hback1, Keccak256Proofs.bytes_setSlice!, hback,
      Keccak256Proofs.bytes_setSlice!, hz']
    have e0 : bytes a0.to_slice.val = K.toBytes (toK a.c0) := by simpa using hb0
    have e1 : bytes a1.to_slice.val = K.toBytes (toK a.c1) := by simpa using hb1
    have e2 : bytes a2.to_slice.val = K.toBytes (toK a.c2) := by simpa using hb2
    rw [e0, e1, e2, show (8#usize).val = 8 from rfl, show (16#usize).val = 16 from rfl]
    rw [show (List.replicate 8 (0 : UInt8) ++ List.replicate 8 0 ++ List.replicate 8 0) =
        ([] ++ List.replicate 8 (0 : UInt8) ++ (List.replicate 8 0 ++ List.replicate 8 0)) by simp,
      Keccak256Proofs.setSlice!_mid' _ _ _ _ 0 rfl (by simp [l0]),
      show ([] ++ K.toBytes (toK a.c0) ++ (List.replicate 8 (0 : UInt8) ++ List.replicate 8 0)) =
        (K.toBytes (toK a.c0) ++ List.replicate 8 0 ++ List.replicate 8 0) by simp,
      Keccak256Proofs.setSlice!_mid' _ _ _ _ 8 l0 (by simp [l1]),
      show (K.toBytes (toK a.c0) ++ K.toBytes (toK a.c1) ++ List.replicate 8 (0 : UInt8)) =
        (K.toBytes (toK a.c0) ++ K.toBytes (toK a.c1) ++ List.replicate 8 0 ++ []) by simp,
      Keccak256Proofs.setSlice!_mid' _ _ _ _ 16 (by simp [l0, l1]) (by simp [l2])]
    simp [E.toBytes, E.limb, toE, toK]

open LeanVM.Protocol.Verifier (powersFrom)

private theorem powersFrom_snoc (acc base : E) (n : ℕ) (l : List E) :
    l ++ powersFrom acc base (n + 1) = (l ++ [acc]) ++ powersFrom (acc * base) base n := by
  simp [powersFrom]

/-- `powers`: the statement's `[1, base, base², …]`, `count` terms. -/
theorem powers_spec (base : verifier.field.E) (count : Std.Usize) :
    ∃ v, verifier.field.powers base count = ok v ∧
      v.val.map toE = LeanVM.Protocol.Verifier.powers (toE base) count.val := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new verifier.field.E
  unfold verifier.field.powers verifier.field.powers_loop
  rw [hv0, Aeneas.Std.bind_ok, hone, Aeneas.Std.bind_ok]
  refine Loops.range_loop _ count
    (fun i acc ↦ acc.1.length = i ∧
      acc.1.val.map toE ++ powersFrom (toE acc.2) (toE base) (count.val - i) =
        powersFrom 1 (toE base) count.val) _ ?_ ?_ 0#usize (v0, one) (by simp)
    ⟨by simp [hv0v], by simp [hv0v, honev]⟩
  · rintro i ⟨v, p⟩ hi ⟨-, hinv⟩
    refine ⟨v, ?_, ?_⟩
    · simp only [verifier.field.powers_loop.body, Keccak256Proofs.range_next_ge i count hi.ge,
        Aeneas.Std.bind_ok]
      rfl
    · simpa [hi, powersFrom, LeanVM.Protocol.Verifier.powers] using hinv
  · rintro i ⟨v, p⟩ hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i count hi
    obtain ⟨v', hv', hv'v⟩ := Loops.vec_push v p (by
      have := count.hBounds
      have : v.length = i.val := hlen
      scalar_tac)
    obtain ⟨p', hp', hp'v⟩ := E.mul_assign_spec p base
    refine ⟨i', (v', p'), hi', ?_, by simpa [hv'v, hi'] using hlen, ?_⟩
    · simp only [verifier.field.powers_loop.body, hnext, Aeneas.Std.bind_ok, hv', hp']
      rfl
    · rw [← hinv, show count.val - i.val = (count.val - i'.val) + 1 by omega, powersFrom_snoc,
        hv'v, hp'v]
      simp

end VerifierProofs
