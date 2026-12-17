import PcsProofs.Multilinear.Eq

/-!
# `multilinear::mle_eval` and `mle_eval_par`

Both split the point into its first ten coordinates (fewer for a shorter point) and the rest,
build the two equality tables, and add, over the rows of `2^10` words, the high table's entry
times the `dot` of the row with the low table (`rowTerm`). `mle_eval` adds the rows in a loop,
`mle_eval_par` on the pool, over the rows the table has. The statement's `mleK` of the table
with zeros past its end is that sum (`mleK_rows`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bind_of_eq)
open Keccak256Proofs.Hasher (loop_induct)
open stable_primitives

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## `dot` -/

/-- The closure of `dot`'s fold: one product, unreduced, added to the sum. -/
theorem dot_call (acc : field.gf2_64x3.F192Unreduced) (w : F192) (k : F64) :
    multilinear.dot.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedPairShared0F192Shared1F64F192Unreduced.call_mut
      () (acc, (w, k)) = ok (Field.xorU acc (Field.mulBaseU w k), ()) := by
  unfold multilinear.dot.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedPairShared0F192Shared1F64F192Unreduced.call_mut
  exact (bind_of_eq (Field.mul_base_unreduced_eq w k) _).trans
    ((bind_of_eq (Field.bitxor_eq _ _) _).trans rfl)

/-- `sumE` of a list with one more entry in front. -/
theorem sumE_cons (a : E) (l : List E) : sumE (a :: l) = a + sumE l := by
  have h : ∀ (l : List E) (e : E), l.foldl (· + ·) e = e + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro e; exact (add_zero e).symm
    | cons b l ih =>
      intro e
      rw [List.foldl_cons, List.foldl_cons, ih (e + b), ih (0 + b)]
      ring
  rw [sumE, List.foldl_cons, h, zero_add]
  rfl

/-- **`dot` of a table over `E` and a row over `K`** is the sum of their products. -/
theorem dot_eq (w : Slice F192) (k : Slice F64) (h : w.length = k.length) :
    ∃ c, multilinear.dot w k = ok c ∧ toE c = ∑ l ∈ Finset.range w.length,
      (tableE w.val).getD l 0 * ofK ((ks k.val).getD l 0) := by
  have hlen : w.val.length = k.val.length := h
  obtain ⟨z, hz, hzv⟩ := Field.unreduced_zero_spec
  obtain ⟨acc, hacc, haccv⟩ := VerifierProofs.Library.fold_list
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F192)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F64))
    multilinear.dot.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedPairShared0F192Shared1F64F192Unreduced
    () VerifierProofs.Library.zipRep (· = ·)
    (fun it hrep ↦ ⟨it, VerifierProofs.Library.zipRep_nil it hrep⟩)
    (fun it p rest hrep ↦ by
      obtain ⟨it', hnext, hrep'⟩ := VerifierProofs.Library.zipRep_cons it p rest hrep
      exact ⟨p, it', hnext, rfl, hrep'⟩)
    (fun l acc ↦ Field.redU acc + sumE (l.map fun p ↦ toE p.1 * ofK (toK p.2)) =
      sumE ((w.val.zip k.val).map fun p ↦ toE p.1 * ofK (toK p.2)))
    (fun p x rest acc hpx hinv ↦ by
      subst hpx
      refine ⟨_, dot_call acc p.1 p.2, ?_⟩
      rw [← hinv, Field.redU_xorU, Field.redU_mulBaseU, List.map_cons, sumE_cons]
      ring)
    (w.val.zip k.val) { it1 := w, it2 := k } z
    (VerifierProofs.Library.zipRep_init w k h) (by rw [hzv]; exact zero_add _)
  rw [List.map_nil, show sumE [] = 0 from rfl, add_zero] at haccv
  obtain ⟨c, hc, hcv⟩ := Field.unreduced_reduce_spec acc
  refine ⟨c, ?_, ?_⟩
  · unfold multilinear.dot
    refine (bind_of_eq (VerifierProofs.Library.slice_iter w) _).trans ?_
    refine (bind_of_eq (VerifierProofs.Library.zip_slices w k) _).trans ?_
    exact (bind_of_eq hz _).trans ((bind_of_eq hacc _).trans hc)
  · rw [hcv, haccv, sumE_eq_sum, List.length_map, List.length_zip, ← hlen, Nat.min_self]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l < w.val.length := Finset.mem_range.1 hl
    have hlk : l < k.val.length := by omega
    simp [tableE, es, ks, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hl', hlk]

/-! ## A row -/

/-- A row's term: the high table's entry times the `dot` of the row with the low table. -/
def rowTerm (lo hi : List E) (tab : List F64) (h : ℕ) : E :=
  (eqTable hi).getD h 0 * ∑ l ∈ Finset.range (2 ^ lo.length),
    (eqTable lo).getD l 0 * ofK ((ks tab).getD (h * 2 ^ lo.length + l) 0)

/-- A Rust table that stands for `eqTable` of `n` coordinates has `2^n` entries. -/
theorem eq_length (v : List F192) (p : List E) (h : tableE v = eqTable p) :
    v.length = 2 ^ p.length := by
  have := congrArg Array.size h
  rw [eqTable_size] at this
  simpa [tableE, es] using this

/-- **A row's term**, from the entry of the high table and the row's words. -/
theorem row_term (lo hi : List E) (high low : alloc.vec.Vec F192) (table : Slice F64)
    (hhigh : tableE high.val = eqTable hi) (hlow : tableE low.val = eqTable lo) (h : Std.Usize)
    (f : F192) (hf : high.val[h.val]? = some f) (row : Slice F64)
    (hrow : row.val = (table.val.drop (h.val * 2 ^ lo.length)).take (2 ^ lo.length))
    (hfit : (h.val + 1) * 2 ^ lo.length ≤ table.length) :
    ∃ d y, multilinear.dot low row = ok d ∧
      field.gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul f d = ok y ∧
      toE y = rowTerm lo hi table.val h.val := by
  have hll := eq_length _ _ hlow
  rw [Nat.add_mul, Nat.one_mul] at hfit
  have htl : table.val.length = table.length := rfl
  have hrl : row.val.length = 2 ^ lo.length := by
    rw [hrow, List.length_take, List.length_drop]
    omega
  obtain ⟨d, hd, hdv⟩ := dot_eq low row (by
    show low.val.length = row.val.length
    rw [hll, hrl])
  obtain ⟨y, hy, hyv⟩ := Field.mul_spec f d
  refine ⟨d, y, hd, hy, ?_⟩
  have hdl : (low : Slice F192).length = 2 ^ lo.length := hll
  rw [hyv, hdv, rowTerm, ← hhigh, tableE_getD _ _ _ hf, hdl, hlow]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < 2 ^ lo.length := Finset.mem_range.1 hl
  congr 2
  simp only [ks, hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hl',
    ↓reduceIte, List.getElem?_drop]

/-! ## The split of the point -/

/-- `MLE_LOW_VARS` is ten. -/
theorem MLE_LOW_VARS_eq : multilinear.MLE_LOW_VARS = 10#usize := by
  unfold multilinear.MLE_LOW_VARS
  rfl

/-- `MLE_PAR_LEN` is `4096`. -/
theorem MLE_PAR_LEN_eq : multilinear.MLE_PAR_LEN = ok 4096#usize := by
  unfold multilinear.MLE_PAR_LEN
  have hb : (12#i32).toNat < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have : (1#usize <<< 12#i32) ⦃ z => z.val = 4096 ⦄ := by
    step*
    rw [z_post]
    have : (4096 : ℕ) < Usize.size := by scalar_tac
    exact Nat.mod_eq_of_lt this
  obtain ⟨c, hc, hv⟩ := WP.spec_imp_exists this
  rw [hc]
  exact congrArg ok ((UScalar.eq_equiv _ _).2 hv)

/-- **The point's two parts**, as both evaluations take them: the low part of at most ten
coordinates with its table, and the slice of the rest. -/
theorem split_point (point : Slice F192) (h : 2 ^ point.length ≤ Usize.max) :
    ∃ (lv : Std.Usize) (s : Slice F192) (low : alloc.vec.Vec F192) (s1 : Slice F192),
      core.Usize.Insts.CoreCmpOrd.min point.len multilinear.MLE_LOW_VARS = ok lv ∧
      core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice F192) point
        { «end» := lv } = ok s ∧
      multilinear.eq_table_serial s = ok low ∧
      core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice F192) point
        { start := lv } = ok s1 ∧
      tableE low.val = eqTable (es s.val) ∧ es point.val = es s.val ++ es s1.val ∧
      (es s.val).length = min point.length 10 ∧
      (es s1.val).length = point.length - min point.length 10 := by
  have hpl : point.val.length = point.length := rfl
  obtain ⟨lv, hlv, hlvv⟩ := VerifierProofs.Whir.Queries.usize_min point.len 10#usize
  have hlvv' : lv.val = min point.length 10 := hlvv
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.slice_index_to point lv (by omega)
  have hsl : s.val.length = min point.length 10 := by
    rw [hsv, List.length_take]
    omega
  obtain ⟨low, hlow, hlowv⟩ := eq_table_serial_eq s (by
    show 2 ^ s.val.length ≤ _
    rw [hsl]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _)) h)
  obtain ⟨s1, hs1, hs1v⟩ := VerifierProofs.Library.slice_index_from point lv (by omega)
  refine ⟨lv, s, low, s1, by rw [MLE_LOW_VARS_eq]; exact hlv, hs, hlow, hs1, hlowv, ?_, ?_, ?_⟩
  · rw [hsv, hs1v]
    simp only [es, ← List.map_append]
    rw [List.take_append_drop]
  · simpa [es] using hsl
  · simp only [es, List.length_map, hs1v, List.length_drop]
    omega

/-! ## `mle_eval` -/

/-- **`mle_eval` is `mleK`**, on a table of `2^n` words for a point of `n` coordinates, which
the Rust asserts. -/
theorem mle_eval_eq (table : Slice F64) (point : Slice F192)
    (hlen : table.length = 2 ^ point.length) (h : 2 ^ point.length ≤ Usize.max) :
    ∃ y, multilinear.mle_eval table point = ok y ∧
      toE y = mleK (padK (2 ^ point.length) table.val) (es point.val) := by
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Library.usize_shl_one point.len h
  have hass : massert (table.len = i1) = ok () := by
    have : table.len = i1 := (UScalar.eq_equiv _ _).2 (by
      rw [hi1v]
      exact hlen)
    simp [massert, this]
  obtain ⟨lv, s, low, s1, hlv, hs, hlow, hs1, hlowv, hsplit, hlo, hhi⟩ := split_point point h
  have hpow : 2 ^ (es s1.val).length * 2 ^ (es s.val).length = 2 ^ point.length := by
    rw [← pow_add, hhi, hlo]
    congr 1
    omega
  obtain ⟨high, hhigh, hhighv⟩ := eq_table_serial_eq s1 (by
    have : s1.length = (es s1.val).length := by simp [es]
    rw [this, hhi]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)) h)
  have hll := eq_length _ _ hlowv
  have hhl := eq_length _ _ hhighv
  unfold multilinear.mle_eval
  rust_steps [VerifierProofs.Library.slice_len table, VerifierProofs.Library.slice_len point, hi1,
    hass, hlv, hs, hlow, hs1, hhigh, Field.zero_eq]
  have hmax := table.property
  unfold multilinear.mle_eval_loop
  suffices hloop : ∃ y, loop (fun x : F192 × Std.Usize ↦
      multilinear.mle_eval_loop.body table low high x.1 x.2) (⟨0#u64, 0#u64, 0#u64⟩, 0#usize) =
        ok y ∧ toE y = ∑ k ∈ Finset.range (2 ^ (es s1.val).length),
          rowTerm (es s.val) (es s1.val) table.val k by
    obtain ⟨y, hy, hyv⟩ := hloop
    refine ⟨y, hy, ?_⟩
    have hrows := mleK_rows table.val (es s.val) (es s1.val) (2 ^ (es s1.val).length) le_rfl (by
      rw [hpow]
      exact hlen.le)
    rw [← hsplit] at hrows
    have hpl : (es point.val).length = point.length := by simp [es]
    rw [hpl] at hrows
    rw [hrows, hyv]
    rfl
  refine loop_induct _
    (fun x : F192 × Std.Usize ↦ x.2.val ≤ 2 ^ (es s1.val).length ∧
      toE x.1 = ∑ k ∈ Finset.range x.2.val, rowTerm (es s.val) (es s1.val) table.val k)
    _ (fun x ↦ 2 ^ (es s1.val).length - x.2.val) ?_ (⟨0#u64, 0#u64, 0#u64⟩, 0#usize)
    ⟨by scalar_tac, rfl⟩
  rintro ⟨sum, k⟩ ⟨hk, hsum⟩
  replace hk : k.val ≤ 2 ^ (es s1.val).length := hk
  replace hsum : toE sum = ∑ k ∈ Finset.range k.val, rowTerm (es s.val) (es s1.val) table.val k :=
    hsum
  have hhlen : (Slice.len high).val = 2 ^ (es s1.val).length := hhl
  have hllen : (Slice.len low).val = 2 ^ (es s.val).length := hll
  by_cases hlt : k < Slice.len high
  · have hk' : k.val < 2 ^ (es s1.val).length := by scalar_tac
    have hfit : (k.val + 1) * 2 ^ (es s.val).length ≤ table.length := by
      rw [hlen, ← hpow]
      exact Nat.mul_le_mul_right _ hk'
    have hfit' := hfit
    rw [Nat.add_mul, Nat.one_mul] at hfit'
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index high k (by
      show k.val < high.val.length
      omega)
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul k (Slice.len low) (by
      rw [hllen]
      scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add k 1#usize (by scalar_tac)
    have hi3v' : i3.val = k.val + 1 := hi3v
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_mul i3 (Slice.len low) (by
      rw [hllen, hi3v']
      scalar_tac)
    rw [hllen] at hi2v hi4v
    rw [hi3v'] at hi4v
    obtain ⟨row, hrow, hrowv⟩ := Keccak256Proofs.Hasher.slice_index_range table i2 i4
      (by rw [hi2v, hi4v, Nat.add_mul]; omega) (by rw [hi4v]; exact hfit)
    obtain ⟨d, y, hd, hy, hyv⟩ := row_term (es s.val) (es s1.val) high low table hhighv hlowv k f
      hfv row (by
        rw [hrowv, List.slice, hi2v, hi4v, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]) hfit
    obtain ⟨sum', hsum', hsum'v⟩ := Field.add_assign_spec sum y
    refine ⟨.cont (sum', i3), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · simp only [multilinear.mle_eval_loop.body, VerifierProofs.Library.vec_len, hlt, ↓reduceIte,
        hf, Aeneas.Std.bind_ok]
      refine (bind_of_eq (VerifierProofs.Library.vec_deref low) _).trans ?_
      simp only [hi2, hi3, hi4, hrow, Aeneas.Std.bind_ok]
      exact (bind_of_eq hd _).trans ((bind_of_eq hy _).trans ((bind_of_eq hsum' _).trans rfl))
    · show toE sum' = ∑ k ∈ Finset.range i3.val, _
      rw [hsum'v, hsum, hyv, hi3v', Finset.sum_range_succ]
  · refine ⟨.done sum, ?_, ?_⟩
    · simp only [multilinear.mle_eval_loop.body, VerifierProofs.Library.vec_len, hlt, ↓reduceIte,
        Aeneas.Std.bind_ok]
    · have hke : k.val = 2 ^ (es s1.val).length := by scalar_tac
      show toE sum = _
      rw [hsum, hke]

/-! ## `mle_eval_par` -/

/-- `x.is_multiple_of(y)` for a `y` that divides `x`. -/
theorem is_multiple_of_dvd (x y : Std.Usize) (hy : 0 < y.val) (h : y.val ∣ x.val) :
    core.num.Usize.is_multiple_of x y = ok true := by
  obtain ⟨m, hm, hmv⟩ := VerifierProofs.KeccakGkr.usize_mod x y hy
  have hy0 : ¬ y = 0#usize := fun h0 ↦ by
    rw [h0] at hy
    exact absurd hy (by decide)
  have hm0 : m = 0#usize := (UScalar.eq_equiv _ _).2 (by
    rw [hmv, Nat.mod_eq_zero_of_dvd h]
    rfl)
  simp only [core.num.Usize.is_multiple_of, hy0, ↓reduceIte, hm, Aeneas.Std.bind_ok, hm0,
    decide_true]

/-- **`mle_eval_par`'s task**: a row's term. -/
theorem mle_par_task (lo hi : List E) (high low : alloc.vec.Vec F192) (table : Slice F64)
    (hhigh : tableE high.val = eqTable hi) (hlow : tableE low.val = eqTable lo) (h : Std.Usize)
    (hh : h.val < 2 ^ hi.length) (hfit : (h.val + 1) * 2 ^ lo.length ≤ table.length) :
    ∃ y, multilinear.mle_eval_par.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call
        (high, low, table) h = ok y ∧ toE y = rowTerm lo hi table.val h.val := by
  have hll := eq_length _ _ hlow
  have hhl := eq_length _ _ hhigh
  have hmax := table.property
  have hllen : (Slice.len low).val = 2 ^ lo.length := hll
  have hfit' := hfit
  rw [Nat.add_mul, Nat.one_mul] at hfit'
  obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index high h (by
    show h.val < high.val.length
    omega)
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul h (Slice.len low) (by
    rw [hllen]
    scalar_tac)
  rw [hllen] at hi1v
  obtain ⟨s2, hs2, hs2v⟩ := VerifierProofs.Library.slice_index_from table i1 (by omega)
  obtain ⟨s3, hs3, hs3v⟩ := Keccak256Proofs.Hasher.slice_index_to s2 (Slice.len low) (by
    show _ ≤ s2.val.length
    rw [hs2v, List.length_drop, hllen, hi1v]
    have : table.val.length = table.length := rfl
    omega)
  obtain ⟨d, y, hd, hy, hyv⟩ := row_term lo hi high low table hhigh hlow h f hfv s3 (by
    rw [hs3v, hs2v, hllen, hi1v]) hfit
  refine ⟨y, ?_, hyv⟩
  unfold multilinear.mle_eval_par.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call
  exact (bind_of_eq hf _).trans ((bind_of_eq (VerifierProofs.Library.vec_deref low) _).trans
    ((bind_of_eq (VerifierProofs.Library.vec_len low) _).trans ((bind_of_eq hi1 _).trans
      ((bind_of_eq hs2 _).trans ((bind_of_eq hs3 _).trans ((bind_of_eq hd _).trans hy))))))

/-- **`mle_eval_par` on the pool**: the rows the table has, of `2^min(n, 10)` words each. -/
theorem mle_par_rows (table : Slice F64) (point : Slice F192)
    (hlen : table.length ≤ 2 ^ point.length) (h : 2 ^ point.length ≤ Usize.max)
    (hrows : 2 ^ min point.length 10 ∣ table.length) :
    ∃ y, (do
      let low_vars ← core.Usize.Insts.CoreCmpOrd.min point.len multilinear.MLE_LOW_VARS
      let s ← core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
          field.gf2_64x3.F192) point { «end» := low_vars }
      let low ← multilinear.eq_table_serial s
      let s1 ← core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
          field.gf2_64x3.F192) point { start := low_vars }
      let high ← multilinear.eq_table s1
      let i4 ← alloc.vec.Vec.len low
      let b ← core.num.Usize.is_multiple_of table.len i4
      massert b
      let i5 ← table.len / i4
      stable_parallel.map_reduce
        multilinear.mle_eval_par.closure_1.Insts.CoreOpsFunctionFnOnceTupleF192
        multilinear.mle_eval_par.closure.Insts.CoreOpsFunctionFnTupleUsizeF192
        multilinear.mle_eval_par.closure_2.Insts.CoreOpsFunctionFnPairF192F192F192
        i5 () (high, low, table) ()) = ok y ∧
      toE y = mleK (padK (2 ^ point.length) table.val) (es point.val) := by
  obtain ⟨lv, s, low, s1, hlv, hs, hlow, hs1, hlowv, hsplit, hlo, hhi⟩ := split_point point h
  have hpow : 2 ^ (es s1.val).length * 2 ^ (es s.val).length = 2 ^ point.length := by
    rw [← pow_add, hhi, hlo]
    congr 1
    omega
  obtain ⟨high, hhigh, hhighv⟩ := eq_table_eq _ s1 rfl (by
    have : s1.length = (es s1.val).length := by simp [es]
    rw [this, hhi]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)) h)
  have hll := eq_length _ _ hlowv
  have hllen : (Slice.len low).val = 2 ^ (es s.val).length := hll
  have hpos : 0 < 2 ^ (es s.val).length := Nat.two_pow_pos _
  rw [← hlo] at hrows
  obtain ⟨rows, hrowsdiv, hrowsv⟩ := VerifierProofs.KeccakGkr.usize_div table.len (Slice.len low)
    (by omega)
  have hrv : rows.val = table.length / 2 ^ (es s.val).length := by
    rw [hrowsv, hllen]
    rfl
  have hcover : rows.val * 2 ^ (es s.val).length = table.length := by
    rw [hrv]
    exact Nat.div_mul_cancel hrows
  have hrle : rows.val ≤ 2 ^ (es s1.val).length := by
    rw [hrv]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm, hpow]; exact hlen)
  obtain ⟨y, hy, hyv⟩ := map_reduce_sum
    multilinear.mle_eval_par.closure.Insts.CoreOpsFunctionFnTupleUsizeF192 rows (high, low, table)
    (rowTerm (es s.val) (es s1.val) table.val) fun k hk ↦
      mle_par_task (es s.val) (es s1.val) high low table hhighv hlowv k (by omega) (by
        rw [← hcover]
        exact Nat.mul_le_mul_right _ hk)
  rust_steps [hlv, hs, hlow, hs1, hhigh, VerifierProofs.Library.vec_len low,
    is_multiple_of_dvd table.len (Slice.len low) (by omega) (by rw [hllen]; exact hrows),
    show massert true = ok () from rfl, hrowsdiv]
  refine ⟨y, hy, ?_⟩
  have hmr := mleK_rows table.val (es s.val) (es s1.val) rows.val hrle hcover.ge
  rw [← hsplit] at hmr
  have hpl : (es point.val).length = point.length := by simp [es]
  rw [hpl] at hmr
  rw [hmr, hyv]
  rfl

/-- **`mle_eval_par` is `mleK`** of the table with zeros past its end, a whole number of rows of
`2^min(n, 10)` words, which the Rust asserts. -/
theorem mle_eval_par_eq (table : Slice F64) (point : Slice F192)
    (hlen : table.length ≤ 2 ^ point.length) (h : 2 ^ point.length ≤ Usize.max)
    (hrows : 2 ^ min point.length 10 ∣ table.length) :
    ∃ y, multilinear.mle_eval_par table point = ok y ∧
      toE y = mleK (padK (2 ^ point.length) table.val) (es point.val) := by
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Library.usize_shl_one point.len h
  have hi2v' : i2.val = 2 ^ point.length := hi2v
  have hass : massert (table.len <= i2) = ok () := by
    have : table.len ≤ i2 := by scalar_tac
    simp [massert, this]
  unfold multilinear.mle_eval_par
  rust_steps [VerifierProofs.Library.slice_len table, VerifierProofs.Library.slice_len point, hi2,
    hass, hi2]
  by_cases heq : table.len = i2
  · simp only [heq, ↓reduceIte, MLE_PAR_LEN_eq, Aeneas.Std.bind_ok]
    rw [← heq]
    by_cases hlt : table.len < 4096#usize
    · simp only [hlt, ↓reduceIte]
      exact mle_eval_eq table point (by
        have := congrArg (·.val) heq
        exact this.trans hi2v') h
    · simp only [hlt, ↓reduceIte]
      exact mle_par_rows table point hlen h hrows
  · simp only [heq, ↓reduceIte]
    exact mle_par_rows table point hlen h hrows

end PcsProofs.Multilinear
