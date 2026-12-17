import PcsProofs.WhirRounds.Pairs

/-!
# `whir::dot_par`

`dot_par` adds, on the pool, the `dot`s of the two tables' chunks of `CHUNK` entries, the last
one shorter. Each is the statement's `dot` of the chunks (`Field.dot_spec`), a sum over the
chunk's entries, and the chunks' sums add up to `dotA`.

The last task's bound `(t + 1)·CHUNK` is computed before the `min` with the length, so the
tables are `CHUNK` entries short of `usize::MAX`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open stable_pcs
open PcsProofs.Ntt
open PcsProofs.Multilinear (xor3 toE_xor3 toE_inj)

namespace PcsProofs.WhirRounds

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Sums -/

/-- `sumRange` is the sum. -/
theorem sumRange_eq_sum (n : ℕ) (f : ℕ → E) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumRange
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, ih, Finset.sum_range_succ]

/-- `dotA` of two tables of one size, as a sum over any range that covers them. -/
theorem dotA_eq_sum (a b : List F192) (h : a.length = b.length) (m : ℕ) (hm : a.length ≤ m) :
    dotA (tableE a) (tableE b) = ∑ i ∈ Finset.range m, (es a).getD i 0 * (es b).getD i 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = a.length + d := ⟨m - a.length, by omega⟩
  rw [dotA, sumRange_eq_sum, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range d) (fun l _ ↦ by simp [es]), add_zero]
  have hsz : min (tableE a).size (tableE b).size = a.length := by simp [tableE, es, h]
  rw [hsz]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [tableE, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The statement's `dot` of two lists of one length, as a sum over any range that covers
them. -/
theorem dot_eq_sum (a b : List E) (h : a.length = b.length) (m : ℕ) (hm : a.length ≤ m) :
    LeanVM.Protocol.Verifier.dot a b = ∑ i ∈ Finset.range m, a.getD i 0 * b.getD i 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = a.length + d := ⟨m - a.length, by omega⟩
  rw [Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range d) (fun l _ ↦ by simp), add_zero]
  show sumE (List.zipWith (· * ·) a b) = _
  rw [Multilinear.sumE_eq_sum, show (List.zipWith (· * ·) a b).length = a.length by simp [h]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < a.length := Finset.mem_range.1 hi
  exact zipWith_getD _ _ _ _ hi' (by omega)

/-! ## The pool -/

/-- **`map_reduce` under `F192`'s sum from zero, with `dot_par`'s closures, for tasks specified
by what they stand for**: the sum of the tasks' values. -/
theorem map_reduce_dot {M : Type} (instM : core.ops.function.Fn M Std.Usize F192) (n : Std.Usize)
    (map : M) (P : ℕ → E)
    (h : ∀ i : Std.Usize, i.val < n.val → ∃ y, instM.call map i = ok y ∧ toE y = P i.val) :
    ∃ y, stable_parallel.map_reduce
        whir.dot_par.closure_1.Insts.CoreOpsFunctionFnOnceTupleF192 instM
        whir.dot_par.closure_3.Insts.CoreOpsFunctionFnPairF192F192F192 n () map () = ok y ∧
      toE y = ∑ i ∈ Finset.range n.val, P i := by
  have h' : ∀ k, k < n.val →
      ∃ y, (∀ i : Std.Usize, i.val = k → instM.call map i = ok y) ∧ toE y = P k := by
    intro k hk
    obtain ⟨i, rfl⟩ := Multilinear.usize_of_lt n k hk
    obtain ⟨y, hy, hP⟩ := h i hk
    refine ⟨y, fun i' hi' ↦ ?_, hP⟩
    rw [(UScalar.eq_equiv _ _).2 hi']
    exact hy
  choose g hg using h'
  have hred := Pool.map_reduce_spec
    whir.dot_par.closure_1.Insts.CoreOpsFunctionFnOnceTupleF192 instM
    whir.dot_par.closure_3.Insts.CoreOpsFunctionFnPairF192F192F192 n () map ()
    ⟨0#u64, 0#u64, 0#u64⟩ (fun k ↦ if hk : k < n.val then g k hk else default) xor3
    Field.zero_eq
    (fun i hi ↦ by
      rw [dite_eq_left hi]
      exact (hg i.val hi).1 i rfl)
    (fun a b ↦ Field.add_eq a b)
    (fun a b c ↦ toE_inj (by rw [toE_xor3, toE_xor3, toE_xor3, toE_xor3, add_assoc]))
    (fun a b ↦ toE_inj (by rw [toE_xor3, toE_xor3, add_comm]))
    (fun a ↦ toE_inj (by
      rw [toE_xor3]
      exact zero_add _))
  refine ⟨_, hred, ?_⟩
  rw [Multilinear.toE_foldl_xor3, Multilinear.foldl_range_add]
  refine (zero_add _).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk' : k < n.val := Finset.mem_range.1 hk
  rw [dite_eq_left hk']
  exact (hg k hk').2

/-! ## `dot_par` -/

/-- **A task of `dot_par`**: the `dot` of the two tables' chunk, as the sum over its `CHUNK`
entries, those past the tables zero. -/
theorem dot_task (a b : Slice F192) (h : a.length = b.length) (t : Std.Usize)
    (ht : t.val * 4096 ≤ a.length) (hfit : (t.val + 1) * 4096 ≤ Usize.max) :
    ∃ y, whir.dot_par.closure_2.Insts.CoreOpsFunctionFnTupleUsizeF192.call (a, a, b) t = ok y ∧
      toE y = ∑ l ∈ Finset.range 4096,
        (es a.val).getD (t.val * 4096 + l) 0 * (es b.val).getD (t.val * 4096 + l) 0 := by
  have h' : a.val.length = b.val.length := h
  have ht' : t.val * 4096 ≤ a.val.length := ht
  obtain ⟨lo, hlo, hlov⟩ := VerifierProofs.Multilinear.usize_mul t 4096#usize
    (le_trans (Nat.mul_le_mul_right 4096 (Nat.le_succ t.val)) hfit)
  have hlov' : lo.val = t.val * 4096 := hlov
  obtain ⟨t1, ht1, ht1v⟩ := VerifierProofs.Multilinear.usize_add t 1#usize
    (le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) hfit)
  have ht1v' : t1.val = t.val + 1 := ht1v
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul t1 4096#usize (by
    rw [ht1v']; exact hfit)
  have hi3v' : i3.val = (t.val + 1) * 4096 := by rw [← ht1v']; exact hi3v
  obtain ⟨hi, hhi, hhiv⟩ := VerifierProofs.Whir.Queries.usize_min i3 (Slice.len a)
  have hhiv' : hi.val = min ((t.val + 1) * 4096) a.val.length := by rw [hhiv, hi3v']; rfl
  obtain ⟨sa, hsa, hsav⟩ := slice_range a lo hi (by omega) (by
    show hi.val ≤ a.val.length; omega)
  obtain ⟨sb, hsb, hsbv⟩ := slice_range b lo hi (by omega) (by
    show hi.val ≤ b.val.length; omega)
  have hsal : sa.val.length = hi.val - lo.val := by rw [hsav]; simp; omega
  have hsbl : sb.val.length = hi.val - lo.val := by rw [hsbv]; simp; omega
  obtain ⟨y, hy, hyv⟩ := Field.dot_spec sa sb (by
    show sa.val.length = sb.val.length; rw [hsal, hsbl])
  have hentry : ∀ (s x : Slice F192), x.val.length = a.val.length →
      s.val = (x.val.drop lo.val).take (hi.val - lo.val) → ∀ l, l < 4096 →
      (es s.val).getD l 0 = (es x.val).getD (t.val * 4096 + l) 0 := by
    intro s x hxl hs l hl
    rw [hs, ← hlov']
    simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      List.getElem?_drop]
    by_cases hlt : l < hi.val - lo.val
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt, List.getElem?_eq_none (by omega)]
  refine ⟨y, ?_, ?_⟩
  · unfold whir.dot_par.closure_2.Insts.CoreOpsFunctionFnTupleUsizeF192.call
    have hrange : whir.dot_par.closure.Insts.CoreOpsFunctionFnTupleUsizeRangeUsize.call a t =
        ok { start := lo, «end» := hi } := by
      unfold whir.dot_par.closure.Insts.CoreOpsFunctionFnTupleUsizeRangeUsize.call
      rsteps [WhirRounds.chunk_eq, hlo, ht1, hi3, VerifierProofs.Library.slice_len a, hhi]
      rfl
    rsteps [hrange, hsa, hsb]
    exact hy
  · rw [hyv, dot_eq_sum _ _ (by simp [es, hsal, hsbl]) 4096 (by simp [es, hsal]; omega)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l < 4096 := Finset.mem_range.1 hl
    rw [hentry sa a rfl hsav l hl', hentry sb b h'.symm hsbv l hl']

/-- **`dot_par` is `dotA`**, on tables as long as each other and `CHUNK` entries short of
`usize::MAX`. -/
theorem dot_par_eq (a b : Slice F192) (h : a.length = b.length)
    (hfit : a.length + 4096 ≤ Usize.max) :
    ∃ c, whir.dot_par a b = ok c ∧ toE c = dotA (tableE a.val) (tableE b.val) := by
  have h' : a.val.length = b.val.length := h
  have hfit' : a.val.length + 4096 ≤ Usize.max := hfit
  obtain ⟨n, hn, hn1, hn2⟩ := div_ceil_spec (Slice.len a) 4096#usize (by decide) hfit
  have hn1' : a.val.length ≤ n.val * 4096 := hn1
  have hn2' : n.val * 4096 < a.val.length + 4096 := hn2
  obtain ⟨c, hc, hcv⟩ := map_reduce_dot
    whir.dot_par.closure_2.Insts.CoreOpsFunctionFnTupleUsizeF192 n (a, a, b)
    (fun t ↦ ∑ l ∈ Finset.range 4096,
      (es a.val).getD (t * 4096 + l) 0 * (es b.val).getD (t * 4096 + l) 0)
    (fun t ht ↦ by
      have ht' : t.val < n.val := ht
      exact dot_task a b h t (by show _ ≤ a.val.length; omega) (by omega))
  refine ⟨c, ?_, ?_⟩
  · unfold whir.dot_par
    have hass : massert (Slice.len a = Slice.len b) = ok () := by
      simp [massert, (UScalar.eq_equiv _ _).2 (show (Slice.len a).val = (Slice.len b).val from h)]
    rsteps [VerifierProofs.Library.slice_len a, VerifierProofs.Library.slice_len b, hass,
      WhirRounds.chunk_eq, hn]
    exact hc
  · rw [hcv, dotA_eq_sum _ _ h' (n.val * 4096) hn1', Multilinear.sum_range_rows]

end PcsProofs.WhirRounds
