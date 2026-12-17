import PcsProofs.Multilinear
import PcsProofs.Lanes
import PcsProofs.Ntt.Written

/-!
# `whir::pairs8` and `whir::fold_pairs`

`pairs8 v q` reads eight pairs of a table from pair `q`: entries `2(q + j)` and `2(q + j) + 1`,
`j < 8`, an entry past the table read as zero. `fold_pairs` folds eight pairs a task, on the
pool through `collect_chunks`, into `a + r·(a + b)`, which is `foldPairsA`'s `a·(1 + r) + b·r`.

No index overflows: a table has at most `usize::MAX` entries, so half as many pairs, and the
tasks' blocks of eight end below the half of `usize`'s range (`usize_half`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open stable_pcs

namespace PcsProofs.WhirRounds

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Numbers -/

/-- `usize`'s range is two halves, each a multiple of the tasks' `4096`. -/
theorem usize_half : ∃ N, Usize.max + 1 = 2 * N ∧ 4096 ∣ N := by
  have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h
  · exact ⟨2 ^ 31, by rw [hmax, h]; norm_num, ⟨2 ^ 19, by norm_num⟩⟩
  · exact ⟨2 ^ 63, by rw [hmax, h]; norm_num, ⟨2 ^ 51, by norm_num⟩⟩

/-- `CHUNK` is `4096`. -/
theorem chunk_eq : whir.CHUNK = ok 4096#usize := by
  unfold whir.CHUNK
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

/-- An entry of a lane value, read as the statement's. -/
theorem es_getD (l : List F192) (n : ℕ) (h : n < l.length) : (es l).getD n 0 = toE l[n]! := by
  simp [es, h]

/-- An entry of two lists combined entry by entry. -/
theorem zipWith_getD (f : E → E → E) (a b : List E) (n : ℕ) (ha : n < a.length)
    (hb : n < b.length) : (List.zipWith f a b).getD n 0 = f (a.getD n 0) (b.getD n 0) := by
  simp [List.getD_eq_getElem?_getD, ha, hb]

/-- A sum over whole tasks of `4096` is the sum over the pairs, where nothing lies past them. -/
theorem sum_tasks (n pairs : ℕ) (g : ℕ → E) (hn : pairs ≤ n * 4096)
    (hg : ∀ u, pairs ≤ u → g u = 0) :
    ∑ t ∈ Finset.range n, ∑ l ∈ Finset.range 4096, g (t * 4096 + l) =
      ∑ u ∈ Finset.range pairs, g u := by
  obtain ⟨d, hd⟩ : ∃ d, n * 4096 = pairs + d := ⟨n * 4096 - pairs, by omega⟩
  rw [← Multilinear.sum_range_rows, hd, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range d) (fun l _ ↦ hg _ (by omega)), add_zero]

/-! ## The pool -/

/-- **`collect_chunks`, for tasks specified by a relation**: word `w` is word `w mod N` of an
item the task `w / N` may return. -/
theorem collect_chunks_rel {T F : Type} {N : Std.Usize} [Inhabited (Array T N)]
    (inst : core.ops.function.Fn F Std.Usize (Array T N)) (len : Std.Usize) (fill : F)
    (P : ℕ → Array T N → Prop) (hN : 0 < N.val) (hfit : len.val + N.val ≤ Usize.max)
    (h : ∀ i : Std.Usize, i.val * N.val < len.val → ∃ y, inst.call fill i = ok y ∧ P i.val y) :
    ∃ v : alloc.vec.Vec T, collect_chunks inst len fill = ok v ∧ v.val.length = len.val ∧
      ∀ w, w < len.val → ∃ y, P (w / N.val) y ∧ v.val[w]? = y.val[w % N.val]? := by
  have h' : ∀ k, ∃ y : Array T N, k * N.val < len.val →
      (∀ i : Std.Usize, i.val = k → inst.call fill i = ok y) ∧ P k y := by
    intro k
    by_cases hk : k * N.val < len.val
    · obtain ⟨i, rfl⟩ := Multilinear.usize_of_lt len k (by nlinarith)
      obtain ⟨y, hy, hP⟩ := h i hk
      refine ⟨y, fun _ ↦ ⟨fun i' hi' ↦ ?_, hP⟩⟩
      rw [(UScalar.eq_equiv _ _).2 hi']
      exact hy
    · exact ⟨default, fun hk' ↦ absurd hk' hk⟩
  choose g hg using h'
  obtain ⟨v, hv, hvl, hvv⟩ := PcsProofs.Ntt.collect_chunks_spec inst len fill g hN hfit
    fun i hi ↦ (hg i.val hi).1 i rfl
  refine ⟨v, hv, hvl, fun w hw ↦ ⟨g (w / N.val), (hg _ ?_).2, hvv w hw⟩⟩
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hw

/-! ## `pairs8` -/

/-- An entry of a table, zero past its end: the closure `pairs8` reads through. -/
theorem get_or_zero (v : Slice F192) (i : Std.Usize) :
    ∃ x, whir.pairs8.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call v i = ok x ∧
      toE x = (tableE v.val).getD i.val 0 := by
  unfold whir.pairs8.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call core.slice.Slice.get
  by_cases h : i.val < v.length
  · obtain ⟨x, hx, hxv⟩ := VerifierProofs.Library.slice_index v i h
    have hlt : i < Slice.len v := by scalar_tac
    have hget : core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get i v = ok (some x) := by
      unfold core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
      refine (bind_of_eq (v := Slice.len v) rfl _).trans ?_
      rw [ite_eq_left hlt]
      exact (bind_of_eq hx _).trans rfl
    refine ⟨x, ?_, (Multilinear.tableE_getD _ _ _ hxv).symm⟩
    exact (bind_of_eq hget _).trans ((bind_of_eq (v := some x) rfl _).trans
      ((bind_of_eq Field.zero_eq _).trans rfl))
  · have hlt : ¬ i < Slice.len v := by scalar_tac
    have hget : core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get i v = ok none := by
      unfold core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
      refine (bind_of_eq (v := Slice.len v) rfl _).trans ?_
      rw [ite_eq_right hlt]
    refine ⟨⟨0#u64, 0#u64, 0#u64⟩, ?_, (Multilinear.tableE_getD_none _ _ (by scalar_tac)).symm⟩
    exact (bind_of_eq hget _).trans ((bind_of_eq (v := none) rfl _).trans
      ((bind_of_eq Field.zero_eq _).trans rfl))

/-- **`pairs8`** reads the eight pairs from pair `q`, zero past the table. -/
theorem pairs8_spec (v : Slice F192) (q : Std.Usize) (h : 2 * (q.val + 7) + 1 ≤ Usize.max) :
    ∃ lo hi, whir.pairs8 v q = ok (lo, hi) ∧
      (∀ n < 8, toE lo.val[n]! = (tableE v.val).getD (2 * (q.val + n)) 0) ∧
      ∀ n < 8, toE hi.val[n]! = (tableE v.val).getD (2 * (q.val + n) + 1) 0 := by
  obtain ⟨lo, hlo, hlov⟩ := Keccak256Proofs.from_fn_pred 8#usize
    whir.pairs8.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeF192 (v, q)
    (fun n x ↦ toE x = (tableE v.val).getD (2 * (q.val + n)) 0) (by
      intro j hj
      have hj' : j.val < 8 := hj
      obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add q j (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize i1 (by
        show 2 * i1.val ≤ _; omega)
      obtain ⟨x, hx, hxv⟩ := get_or_zero v i2
      refine ⟨x, ?_, by rw [hxv, hi2v, hi1v]; rfl⟩
      show whir.pairs8.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeF192.call_mut (v, q) j = _
      unfold whir.pairs8.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeF192.call_mut
      exact (bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq hx _).trans rfl)))
  obtain ⟨hi, hhi, hhiv⟩ := Keccak256Proofs.from_fn_pred 8#usize
    whir.pairs8.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeF192 (v, q)
    (fun n x ↦ toE x = (tableE v.val).getD (2 * (q.val + n) + 1) 0) (by
      intro j hj
      have hj' : j.val < 8 := hj
      obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add q j (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize i1 (by
        show 2 * i1.val ≤ _; omega)
      have hi2v' : i2.val = 2 * i1.val := hi2v
      obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add i2 1#usize (by
        show i2.val + 1 ≤ _; omega)
      obtain ⟨x, hx, hxv⟩ := get_or_zero v i3
      refine ⟨x, ?_, by rw [hxv, hi3v, hi2v', hi1v]; rfl⟩
      show whir.pairs8.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeF192.call_mut (v, q) j = _
      unfold whir.pairs8.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeF192.call_mut
      exact (bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq hi3 _).trans
        ((bind_of_eq hx _).trans rfl))))
  refine ⟨lo, hi, ?_, hlov, hhiv⟩
  unfold whir.pairs8
  exact (bind_of_eq hlo _).trans ((bind_of_eq hhi _).trans
    ((bind_of_eq (v := lo) rfl _).trans ((bind_of_eq (v := hi) rfl _).trans rfl)))

/-! ## `fold_pairs` -/

/-- `F192x8`'s product is `E`'s, entry by entry. -/
theorem lane_mul (a b : stable_primitives.field.lanes.portable.F192x8) :
    ∃ c, stable_primitives.field.lanes.portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul a b =
        ok c ∧ es c.val = List.zipWith (· * ·) (es a.val) (es b.val) := by
  obtain ⟨u, c, hu, hc, hcv⟩ := Lanes.mul_reduce_spec a b
  refine ⟨c, ?_, hcv⟩
  unfold stable_primitives.field.lanes.portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul
  exact (bind_of_eq hu _).trans hc

/-- A task of `fold_pairs`: eight pairs folded. -/
theorem fold_pairs_task (x : Slice F192) (r : F192)
    (r8 : stable_primitives.field.lanes.portable.F192x8)
    (hr8 : es r8.val = List.replicate 8 (toE r)) (i : Std.Usize)
    (h : 2 * (8 * i.val + 7) + 1 ≤ Usize.max) :
    ∃ y, whir.fold_pairs.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF1928.call (x, r8) i =
        ok y ∧
      ∀ n < 8, toE y.val[n]! =
        (tableE x.val).getD (2 * (8 * i.val + n)) 0 * (1 + toE r) +
          (tableE x.val).getD (2 * (8 * i.val + n) + 1) 0 * toE r := by
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.Multilinear.usize_mul 8#usize i (by
    show 8 * i.val ≤ _; omega)
  have hqv' : q.val = 8 * i.val := hqv
  obtain ⟨lo, hi, hp, hlo, hhi⟩ := pairs8_spec x q (by omega)
  obtain ⟨s, hs, hsv⟩ := Lanes.add_spec lo hi
  obtain ⟨m, hm, hmv⟩ := lane_mul r8 s
  obtain ⟨y, hy, hyv⟩ := Lanes.add_spec lo m
  have l8 : ∀ a : stable_primitives.field.lanes.portable.F192x8, a.val.length = 8 :=
    fun a ↦ a.property
  have e8 : ∀ a : stable_primitives.field.lanes.portable.F192x8, (es a.val).length = 8 :=
    fun a ↦ by simp [es, l8 a]
  refine ⟨y, ?_, fun n hn ↦ ?_⟩
  · unfold whir.fold_pairs.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF1928.call
    exact (bind_of_eq hq _).trans ((bind_of_eq hp _).trans ((bind_of_eq hs _).trans
      ((bind_of_eq hm _).trans ((bind_of_eq hy _).trans rfl))))
  · have hrn : (es r8.val).getD n 0 = toE r := by
      rw [hr8, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hn]
      rfl
    rw [← es_getD _ _ (by rw [l8]; exact hn), hyv,
      zipWith_getD _ _ _ _ (by rw [e8]; exact hn) (by rw [e8]; exact hn), hmv,
      zipWith_getD _ _ _ _ (by rw [e8]; exact hn) (by rw [e8]; exact hn), hsv,
      zipWith_getD _ _ _ _ (by rw [e8]; exact hn) (by rw [e8]; exact hn), hrn,
      es_getD _ _ (by rw [l8]; exact hn), es_getD _ _ (by rw [l8]; exact hn), hlo n hn,
      hhi n hn, hqv']
    ring

/-- **`fold_pairs` is `foldPairsA`.** -/
theorem fold_pairs_eq (x : Slice F192) (r : F192) :
    ∃ v, whir.fold_pairs x r = ok v ∧ tableE v.val = foldPairsA (toE r) (tableE x.val) := by
  obtain ⟨N, hN, M, rfl⟩ := usize_half
  have hxl : x.val.length ≤ Usize.max := x.property
  obtain ⟨r8, hr8, hr8v⟩ := Lanes.splat_spec r
  obtain ⟨len, hlen, hlenv⟩ := VerifierProofs.Multilinear.usize_div_two (Slice.len x)
  have hlenv' : len.val = x.val.length / 2 := hlenv
  obtain ⟨v, hv, hvl, hvv⟩ := collect_chunks_rel
    whir.fold_pairs.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF1928 len (x, r8)
    (fun i y ↦ ∀ n < 8, toE y.val[n]! =
      (tableE x.val).getD (2 * (8 * i + n)) 0 * (1 + toE r) +
        (tableE x.val).getD (2 * (8 * i + n) + 1) 0 * toE r)
    (by decide) (by show len.val + 8 ≤ _; omega)
    (fun i hi ↦ fold_pairs_task x r r8 hr8v i (by
      have : i.val * 8 < len.val := hi
      omega))
  have hsz : (tableE x.val).size = x.val.length := by simp [tableE, es]
  refine ⟨v, ?_, Multilinear.array_ext_getD _ _ ?_ fun j hj ↦ ?_⟩
  · unfold whir.fold_pairs
    exact (bind_of_eq hr8 _).trans ((bind_of_eq (VerifierProofs.Library.slice_len x) _).trans
      ((bind_of_eq hlen _).trans hv))
  · rw [Multilinear.foldPairsA_size, hsz, ← hlenv', ← hvl]
    simp [tableE, es]
  · have hj' : j < len.val := by simpa [tableE, es, hvl] using hj
    obtain ⟨y, hy, hyv⟩ := hvv j hj'
    have h8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
    have hyl : y.val.length = 8 := y.property
    have h8v : (8#usize : Std.Usize).val = 8 := rfl
    rw [h8v] at hy hyv
    rw [Multilinear.tableE_getD _ _ y.val[j % 8]! (by
        rw [hyv]
        show y.val[j % 8]? = _
        simp [hyl, h8]),
      hy _ h8, Multilinear.foldPairsA_getD _ _ _ (by rw [hsz, ← hlenv']; exact hj'),
      show 8 * (j / 8) + j % 8 = j from Nat.div_add_mod j 8]

end PcsProofs.WhirRounds
