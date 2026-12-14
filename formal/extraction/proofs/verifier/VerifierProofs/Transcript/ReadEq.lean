import VerifierProofs.Transcript.Defs
import VerifierProofs.Merkle

/-!
# `Read`'s equality

`Read::eq` of `crates/verifier/src/transcript.rs`, which `#[derive(PartialEq)]` gives, as extracted:
equality of the records.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open verifier

namespace VerifierProofs.Transcript.Reads

/-- `Read::eq` is equality. -/
theorem read_eq_spec (a b : transcript.Read) :
    ∃ r, transcript.Read.Insts.CoreCmpPartialEqRead.eq a b = ok r ∧ (r = true ↔ a = b) := by
  have hab : a = b ↔ a.scalars = b.scalars ∧ a.openings = b.openings := by
    cases a; cases b; simp
  have : Inhabited field.E := ⟨⟨0#u64, 0#u64, 0#u64⟩⟩
  obtain ⟨r1, hr1, hv1⟩ := Merkle.vec_eq field.E.Insts.CoreCmpPartialEqE
    (fun x y ↦ ⟨decide (toE x = toE y), E.eq_spec x y, by simp [toE_inj]⟩) a.scalars b.scalars
  unfold transcript.Read.Insts.CoreCmpPartialEqRead.eq
  refine (?_ : ∃ r, _ ∧ _)
  cases r1 with
  | false =>
    refine ⟨false, (Keccak256Proofs.bind_of_eq hr1 _).trans rfl, ?_⟩
    rw [hab]
    simp only [Bool.false_eq_true, false_iff] at hv1 ⊢
    exact fun h ↦ hv1 h.1
  | true =>
    have : Inhabited merkle.MerklePath := ⟨⟨0#u64, Slice.new _, Slice.new _⟩⟩
    have : Inhabited (alloc.vec.Vec merkle.MerklePath) := ⟨Slice.new _⟩
    obtain ⟨r2, hr2, hv2⟩ := Merkle.vec_eq
      (alloc.vec.Vec.Insts.CoreCmpPartialEqVec merkle.MerklePath.Insts.CoreCmpPartialEqMerklePath)
      (fun x y ↦ Merkle.vec_eq merkle.MerklePath.Insts.CoreCmpPartialEqMerklePath
        Merkle.path_eq_spec x y) a.openings b.openings
    refine ⟨r2, (Keccak256Proofs.bind_of_eq hr1 _).trans hr2, ?_⟩
    rw [hab, hv2]
    exact ⟨fun h ↦ ⟨hv1.mp rfl, h⟩, fun h ↦ h.2⟩

end VerifierProofs.Transcript.Reads
