import VerifierProofs.Multilinear

/-!
# Rust library items the layout calls

Comparisons of unsigned integers, `max`, ranges' `contains`, `Option::map`, each as what it
returns.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open Keccak256Proofs (bind_of_eq)

namespace VerifierProofs.Layout

theorem usize_le (x y : Std.Usize) :
    core.Usize.Insts.CoreCmpPartialOrdUsize.le x y = ok (decide (x.val ≤ y.val)) := by
  rcases Nat.lt_trichotomy x.val y.val with h | h | h
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_lt.2 h, h.le]
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_eq.2 h, h.le]
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_gt.2 h, h]

theorem usize_lt (x y : Std.Usize) :
    core.Usize.Insts.CoreCmpPartialOrdUsize.lt x y = ok (decide (x.val < y.val)) := by
  rcases Nat.lt_trichotomy x.val y.val with h | h | h
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_lt.2 h, h]
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, h]
  · simp [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_gt.2 h, h.le]

theorem u64_le (x y : Std.U64) :
    core.U64.Insts.CoreCmpPartialOrdU64.le x y = ok (decide (x.val ≤ y.val)) := by
  rcases Nat.lt_trichotomy x.val y.val with h | h | h
  · simp [core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd, Nat.compare_eq_lt.2 h, h.le]
  · simp [core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd, Nat.compare_eq_eq.2 h, h.le]
  · simp [core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd, Nat.compare_eq_gt.2 h, h]

/-- `a.max(b)`: the larger. -/
theorem usize_max (a b : Std.Usize) :
    ∃ m, core.Usize.Insts.CoreCmpOrd.max a b = ok m ∧ m.val = max a.val b.val := by
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [core.cmp.Ord.max, core.cmp.max, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_lt.2 h, h.le]
  · simp [core.cmp.Ord.max, core.cmp.max, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_eq.2 h, h.le]
  · simp [core.cmp.Ord.max, core.cmp.max, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_gt.2 h, h.le]

/-- `start..end` contains the items from `start` to below `end`. -/
theorem range_contains (s e x : Std.Usize) :
    core.ops.range.Range.contains core.Usize.Insts.CoreCmpPartialOrdUsize
      core.Usize.Insts.CoreCmpPartialOrdUsize core.Usize.Insts.CoreCmpPartialOrdUsize
      { start := s, «end» := e } x = ok (decide (s.val ≤ x.val ∧ x.val < e.val)) := by
  simp only [core.ops.range.Range.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.ops.range.bound_lt, core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, Aeneas.Std.bind_ok, usize_le,
    usize_lt]
  by_cases h : s.val ≤ x.val <;> simp [h]

end VerifierProofs.Layout
