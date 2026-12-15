import VerifierProofs.Layout.Consts
import VerifierProofs.Layout.Library

/-!
# Rust library items and constants the walk reads

`RangeInclusive::contains` on `u64` and `usize`, `Option::expect`, the casts between `u64` and
`usize` of small values, a range of a `Vec`, and the constants of `lib.rs`, `layout.rs` and
`whir.rs` the walk compares against, each as what it returns.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Walk

/-- `start..=end`. -/
theorem range_inclusive_new {T : Type} (s e : T) :
    core.ops.range.RangeInclusive.new s e =
      ok { start_ := s, end_ := e, exhausted := false } := rfl

/-- `(start..=end).contains(&x)` on `u64`. -/
theorem range_inclusive_contains_u64 (s e x : Std.U64) :
    core.ops.range.RangeInclusive.contains core.U64.Insts.CoreCmpPartialOrdU64
        core.U64.Insts.CoreCmpPartialOrdU64 core.U64.Insts.CoreCmpPartialOrdU64
        { start_ := s, end_ := e, exhausted := false } x =
      ok (decide (s.val ≤ x.val ∧ x.val ≤ e.val)) := by
  simp only [core.ops.range.RangeInclusive.contains,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound, Aeneas.Std.bind_ok,
    Layout.u64_le]
  by_cases h : s.val ≤ x.val <;> simp [h]

/-- `(start..=end).contains(&x)` on `usize`. -/
theorem range_inclusive_contains_usize (s e x : Std.Usize) :
    core.ops.range.RangeInclusive.contains core.Usize.Insts.CoreCmpPartialOrdUsize
        core.Usize.Insts.CoreCmpPartialOrdUsize core.Usize.Insts.CoreCmpPartialOrdUsize
        { start_ := s, end_ := e, exhausted := false } x =
      ok (decide (s.val ≤ x.val ∧ x.val ≤ e.val)) := by
  simp only [core.ops.range.RangeInclusive.contains,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound, Aeneas.Std.bind_ok,
    Layout.usize_le]
  by_cases h : s.val ≤ x.val <;> simp [h]

/-- `Option::expect` on a `Some`. -/
theorem expect_some {T : Type} (v : T) (msg : Str) :
    core.option.Option.expect (some v) msg = ok v := rfl

/-- A `usize` as a `u64`: the same value. -/
theorem usize_as_u64 (x : Std.Usize) :
    ∃ y : Std.U64, lift (UScalar.cast .U64 x) = ok y ∧ y.val = x.val := by
  refine ⟨UScalar.cast .U64 x, rfl, ?_⟩
  have hx : x.val < 2 ^ System.Platform.numBits := x.hBounds
  have hle : (2 : ℕ) ^ System.Platform.numBits ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> omega)
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

/-- A `u64` below `2^32` as a `usize`: the same value. -/
theorem u64_as_usize (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y : Std.Usize, lift (UScalar.cast .Usize x) = ok y ∧ y.val = x.val := by
  refine ⟨UScalar.cast .Usize x, rfl, ?_⟩
  simp only [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) Keccak256Proofs.numBits_ge))

/-- `&v[start..end]` of a `Vec`. -/
theorem vec_index_range {T : Type} (v : alloc.vec.Vec T) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ v.length) :
    ∃ t : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v
        { start := b, «end» := e } = ok t ∧ t.val = List.slice b.val e.val v.val := by
  obtain ⟨t, ht, htv⟩ := Keccak256Proofs.Hasher.slice_index_range v b e h he
  refine ⟨t, ?_, htv⟩
  have hd : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl
  rw [← ht]
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index, hd]
  exact Aeneas.Std.bind_ok _ _

theorem MAX_STACKED_LOG_eq : layout.MAX_STACKED_LOG = 30#usize := by
  unfold layout.MAX_STACKED_LOG; rfl

theorem MIN_LOG_INV_RATE_eq : whir.MIN_LOG_INV_RATE = 1#usize := by
  unfold whir.MIN_LOG_INV_RATE; rfl

theorem MAX_LOG_INV_RATE_eq : whir.MAX_LOG_INV_RATE = 4#usize := by
  unfold whir.MAX_LOG_INV_RATE; rfl

theorem MEMORY_0_eq : layout.MEMORY_0 = 0#usize := by unfold layout.MEMORY_0; rfl

end VerifierProofs.Walk
