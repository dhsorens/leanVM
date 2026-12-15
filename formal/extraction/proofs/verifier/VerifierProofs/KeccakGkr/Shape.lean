import VerifierProofs.KeccakGkr.Consts

/-!
# The Keccak shape's sizes

`KeccakShape::segments`, `pack_bits` and `slot_bits` on a shape that stands for the statement's
(`ShapeRep`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

/-- `KeccakShape::segments`: the statement's `keccakSegments`. -/
theorem segments_spec {shape : keccak.KeccakShape} {logSteps : ℕ} (h : ShapeRep shape logSteps) :
    keccak.KeccakShape.segments shape = ok 2#usize := by
  refine usize_ok_of_val _ ?_
  have hd : shape.depth.val = 12 := h.depth
  unfold keccak.KeccakShape.segments hash.ROUNDS
  step*

/-- `KeccakShape::pack_bits`: the variables of a pack's index, where the batch has a pack. -/
theorem pack_bits_spec {shape : keccak.KeccakShape} {logSteps : ℕ} (h : ShapeRep shape logSteps)
    (hpack : 4 ≤ logSteps) :
    ∃ r, keccak.KeccakShape.pack_bits shape = ok r ∧ r.val = logSteps - 4 := by
  obtain ⟨r, hr, hrv⟩ := Multilinear.usize_sub shape.log_steps 4#usize (by
    rw [h.logSteps]; exact hpack)
  refine ⟨r, ?_, by rw [hrv, h.logSteps]; rfl⟩
  unfold keccak.KeccakShape.pack_bits
  rw [PACK_BITS_eq]
  exact hr

/-- `KeccakShape::slot_bits`: the statement's `qkeccakSlotBits`. -/
theorem slot_bits_spec {shape : keccak.KeccakShape} {logSteps : ℕ} (h : ShapeRep shape logSteps) :
    keccak.KeccakShape.slot_bits shape = ok 6#usize := by
  have h50 : 25#usize * 2#usize = ok 50#usize := usize_ok_of_val _ (by step*)
  obtain ⟨lg, hlg, hlgv⟩ := Multilinear.log2_ceil_spec (UScalar.cast .U64 50#usize)
  have hlg6 : lg = 6#usize := (UScalar.eq_equiv _ _).2 (by
    rw [hlgv, show (UScalar.cast .U64 50#usize).val = 50 by scalar_tac]
    decide)
  unfold keccak.KeccakShape.slot_bits
  rw [STATE_LANES_eq]
  exact (bind_of_eq (segments_spec h) _).trans ((bind_of_eq h50 _).trans
    ((bind_of_eq (v := UScalar.cast .U64 50#usize) rfl _).trans (hlg.trans (congrArg ok hlg6))))

end VerifierProofs.KeccakGkr
