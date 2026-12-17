import PcsProofs.Multilinear

/-!
# `whir_lanes::row`

Row `l` of a table of rows of `n`, as the take of a drop, and empty past the table.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open stable_pcs

namespace PcsProofs.WhirLanes

/-- **`row` is row `l` of a table of rows of `n`**, empty past the table. -/
theorem row_eq {T : Type} (v : Slice T) (n l : Std.Usize) (hl : l.val < Usize.max)
    (h : (l.val + 1) * n.val ≤ Usize.max) :
    ∃ s, whir_lanes.row v n l = ok s ∧
      s.val = if (l.val + 1) * n.val ≤ v.length then (v.val.drop (l.val * n.val)).take n.val
        else [] := by
  have hle : l.val * n.val ≤ (l.val + 1) * n.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul l n (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add l 1#usize (by scalar_tac)
  have hi1v' : i1.val = l.val + 1 := hi1v
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul i1 n (by rw [hi1v']; exact h)
  have hi2v' : i2.val = (l.val + 1) * n.val := by rw [hi2v, hi1v']
  have hiv' : i.val = l.val * n.val := hiv
  have hii : i ≤ i2 := by scalar_tac
  unfold whir_lanes.row
  rust_steps [hi, hi1, hi2]
  by_cases hin : (l.val + 1) * n.val ≤ v.length
  · have hin' : i2 ≤ Slice.len v := by scalar_tac
    have hsub : i.val ≤ i2.val ∧ i2.val ≤ v.length := ⟨by omega, by omega⟩
    simp only [core.slice.Slice.get,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, hii, hin',
      ↓reduceIte, Aeneas.Std.bind_ok, core.option.Option.unwrap_or_default, hin,
      Slice.subslice, hsub, and_self]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.from_val, List.slice, hiv', hi2v']
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  · have hin' : ¬ i2 ≤ Slice.len v := by scalar_tac
    simp only [core.slice.Slice.get,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, hii, hin',
      ↓reduceIte, Aeneas.Std.bind_ok, core.option.Option.unwrap_or_default, hin]
    exact ⟨_, rfl, rfl⟩

end PcsProofs.WhirLanes
