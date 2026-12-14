import VerifierProofs.Whir.Subspace

/-!
# Opened rows: `ext_row`, `lanes_of`, `fold_row`, `batched_rows`, `final_queries_hold`

Against the statement's `extRow`, `foldRow` and the row expressions of `whirLevels`
(`formal/Statement/Verifier/Whir.lean`). `fold_row` asserts one value is left after its rounds,
where the statement's `foldRow` takes the head or zero: the theorems take that as a hypothesis.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Whir

/-! ## `ext_row` -/

/-- The `E` value a list of words holds at lane `i`, three words a lane. -/
def limbsAt (l : List K) (i : ℕ) : E :=
  E.ofLimbs (l[3 * i]?.getD 0) (l[3 * i + 1]?.getD 0) (l[3 * i + 2]?.getD 0)

/-- The statement's `extRow`, lane by lane. -/
theorem extRow_eq (l : List K) : extRow l = (List.range (l.length / 3)).map (limbsAt l) := by
  fun_induction extRow l with
  | case1 c0 c1 c2 rest ih =>
    have hlen : (c0 :: c1 :: c2 :: rest).length / 3 = rest.length / 3 + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map, ih]
    refine congrArg₂ _ rfl (List.map_congr_left fun i _ ↦ ?_)
    simp [limbsAt, Nat.mul_succ]
  | case2 l h =>
    match l, h with
    | [], _ => rfl
    | [_], _ => simp
    | [_, _], _ => simp
    | a :: b :: c :: rest, h => exact absurd rfl (h a b c rest)

/-- The `E` value the first three words of a chunk encode. -/
def chunkE (c : List field.K) : E :=
  E.ofLimbs (toK (c[0]?.getD 0#u64)) (toK (c[1]?.getD 0#u64)) (toK (c[2]?.getD 0#u64))

/-- `as_chunks::<3>`: the chunks of three words, in order. -/
theorem as_chunks_three (words : Slice field.K) :
    ∃ (s : Slice (Std.Array field.K 3#usize)) (rest : Slice field.K),
      core.slice.Slice.as_chunks 3#usize words = ok (s, rest) ∧
      s.val.map (·.val) = (List.finRange (words.val.length / 3)).map fun i ↦
        (words.val.drop (i.val * 3)).take 3 := by
  have h3 : ¬ (3#usize : Std.Usize).val = 0 := by decide
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right h3]
  refine ⟨_, _, rfl, ?_⟩
  rw [Keccak256Proofs.slice_from_val, List.map_map]
  simp [Function.comp_def]
  rfl

/-- The closure of `ext_row`: `E::new` of a chunk's three words. -/
theorem ext_row_closure (a : Std.Array field.K 3#usize) :
    ∃ e, whir.ext_row.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayK3E.call_mut () a =
        ok (e, ()) ∧ toE e = chunkE a.val := by
  have hlen : a.val.length = 3 := a.property
  obtain ⟨e, he, hev⟩ := E.new_spec a.val[0] a.val[1] a.val[2]
  refine ⟨e, ?_, by simpa [chunkE, toK] using hev⟩
  unfold whir.ext_row.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayK3E.call_mut
  have hidx : ∀ (i : Std.Usize) (h : i.val < a.val.length),
      Array.index_usize a i = ok a.val[i.val] := by
    intro i h
    have hs : Array.index_usize a i ⦃ x => x = a.val[i.val] ⦄ := by
      step*
    obtain ⟨x, hx, rfl⟩ := WP.spec_imp_exists hs
    exact hx
  exact (bind_of_eq (hidx 0#usize (by rw [hlen]; decide)) _).trans
    ((bind_of_eq (hidx 1#usize (by rw [hlen]; decide)) _).trans
    ((bind_of_eq (hidx 2#usize (by rw [hlen]; decide)) _).trans ((bind_of_eq he _).trans rfl)))

/-- A chunk of three words of a row is the row's lane. -/
theorem chunkE_take_drop (w : List field.K) (i : ℕ) (hi : i < w.length / 3) :
    chunkE ((w.drop (i * 3)).take 3) = limbsAt (w.map toK) i := by
  have h2 : 3 * i + 2 < w.length := by omega
  have e0 : w[3 * i]? = some w[3 * i] := List.getElem?_eq_getElem (by omega)
  have e1 : w[3 * i + 1]? = some w[3 * i + 1] := List.getElem?_eq_getElem (by omega)
  have e2 : w[3 * i + 2]? = some w[3 * i + 2] := List.getElem?_eq_getElem (by omega)
  simp only [chunkE, limbsAt, List.getElem?_take, List.getElem?_drop, List.getElem?_map,
    Nat.mul_comm i 3, Nat.add_zero, e0, e1, e2, Option.map_some, Option.getD_some]
  simp

/-- **`ext_row`**: the statement's `extRow`. -/
theorem ext_row_spec (words : Slice field.K) :
    ∃ v, whir.ext_row words = ok v ∧ v.val.map toE = extRow (words.val.map toK) := by
  obtain ⟨s, rest, hch, hs⟩ := as_chunks_three words
  have hmax := s.property
  obtain ⟨r, hr, hall⟩ := Library.collect_map
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Std.Array field.K 3#usize))
    whir.ext_row.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayK3E () Library.sliceRep
    (fun a x ↦ x = a) (fun it h ↦ ⟨it, Library.sliceRep_nil it h⟩)
    (fun it a rest h ↦ by
      obtain ⟨it', hnext, hrep⟩ := Library.sliceRep_cons it a rest h
      exact ⟨a, it', hnext, rfl, hrep⟩)
    (fun (a : Std.Array field.K 3#usize) y ↦ toE y = chunkE a.val) s.val s rfl
    (fun a _ x hx ↦ by subst hx; exact ext_row_closure x) hmax
  refine ⟨r, ?_, ?_⟩
  · unfold whir.ext_row
    exact (bind_of_eq hch _).trans ((bind_of_eq (Library.slice_iter s) _).trans
      ((bind_of_eq (v := ({ iter := s, f := () } : core.iter.adapters.map.Map _ _)) rfl _).trans hr))
  · have hmap : s.val.map (fun a ↦ chunkE a.val) = (s.val.map (·.val)).map chunkE := by
      rw [List.map_map]
      rfl
    rw [Library.forall₂_map (fun (a : Std.Array field.K 3#usize) ↦ chunkE a.val) toE _ _ hall,
      extRow_eq, List.length_map, hmap, hs, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun i _ ↦ chunkE_take_drop words.val i.val i.isLt

/-! ## `lanes_of` -/

/-- The loop of `lanes_of`: the row's words from the last, each lifted. -/
theorem lanes_of_loop_spec (row : Slice field.K) (lanes : alloc.vec.Vec field.E)
    (hl : lanes.val = []) :
    ∃ v, whir.lanes_of_loop { start := 0#usize, «end» := Slice.len row } row lanes = ok v ∧
      v.val.map toE = (row.val.map toK).reverse.map ofK := by
  have hmax := row.property
  have hlen : (Slice.len row).val = row.val.length := by simp
  unfold whir.lanes_of_loop
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ (Slice.len row)
    (fun i (o : alloc.vec.Vec field.E) ↦ o.val.length = i ∧
      o.val.map toE = ((row.val.map toK).reverse.take i).map ofK) _ ?_ ?_ 0#usize lanes
    (by simp) ⟨by simp [hl], by simp [hl]⟩
  · rintro i o hi ⟨-, h1⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [h1, hi, hlen, List.take_of_length_le (by simp)]
  · rintro i o hi ⟨hol, h1⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_sub (Slice.len row) 1#usize (by
      show 1 ≤ (Slice.len row).val; omega)
    obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_sub i2 i (by
      rw [hi2v]; show i.val ≤ (Slice.len row).val - 1; omega)
    have hi3v' : i3.val = row.val.length - 1 - i.val := by rw [hi3v, hi2v, hlen]; rfl
    obtain ⟨k, hk, hkv⟩ := Library.slice_index row i3 (by
      show i3.val < row.val.length; omega)
    obtain ⟨e, he, hev⟩ := E.from_spec k
    obtain ⟨o', ho', ho'v⟩ := Loops.vec_push o e (by show o.val.length < Usize.max; omega)
    refine ⟨i', o', hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.slice_len row) _).trans
        ((bind_of_eq hi2 _).trans ((bind_of_eq hi3 _).trans ((bind_of_eq hk _).trans
        ((bind_of_eq he _).trans ((bind_of_eq ho' _).trans rfl))))))
    · rw [ho'v, List.length_append, hol, hi']; rfl
    · have hget : (row.val.map toK).reverse[i.val]? = some (toK k) := by
        rw [List.getElem?_reverse (by simp; omega), List.length_map, List.getElem?_map,
          ← hi3v', hkv]
        rfl
      rw [ho'v, List.map_append, h1, hi', List.take_add_one, hget, List.map_append]
      simp [hev]

/-- **`lanes_of`**: the statement's `lanesOf` of `whirLevels`. -/
theorem lanes_of_spec (level : Std.Usize) (row : Slice field.K) :
    ∃ v, whir.lanes_of level row = ok v ∧ v.val.map toE = lanesOf level.val (row.val.map toK) := by
  unfold whir.lanes_of lanesOf
  by_cases h : level = 0#usize
  · have h0 : level.val = 0 := by rw [h]; rfl
    rw [ite_eq_left h, ite_eq_left h0]
    obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new field.E
    obtain ⟨v, hv, hvv⟩ := lanes_of_loop_spec row v0 hv0v
    exact ⟨v, (bind_of_eq (Library.slice_len row) _).trans ((bind_of_eq hv0 _).trans hv), hvv⟩
  · have h0 : ¬ level.val = 0 := fun h' ↦ h (by scalar_tac)
    rw [ite_eq_right h, ite_eq_right h0]
    exact ext_row_spec row

/-! ## `fold_row` -/

/-- A round of `foldRow` halves the row, rounding down. -/
theorem foldLanes_length (alpha : E) (C : List E) :
    (foldLanes alpha C).length = C.length / 2 := by
  fun_induction foldLanes alpha C with
  | case1 a b rest ih => simp [ih]; omega
  | case2 l h =>
    match l, h with
    | [], _ => rfl
    | [_], _ => simp
    | a :: b :: rest, h => exact absurd rfl (h a b rest)

/-- A round of `foldRow` at lane `i`: the fold of the values at `2i` and `2i + 1`. -/
theorem foldLanes_getElem? (alpha : E) (C : List E) (i : ℕ) (a b : E) (ha : C[2 * i]? = some a)
    (hb : C[2 * i + 1]? = some b) : (foldLanes alpha C)[i]? = some (a + alpha * (a + b)) := by
  fun_induction foldLanes alpha C generalizing i with
  | case1 x y rest ih =>
    cases i with
    | zero => simp_all
    | succ i =>
      rw [List.getElem?_cons_succ]
      exact ih i (by simpa [Nat.mul_succ] using ha) (by simpa [Nat.mul_succ] using hb)
  | case2 l h =>
    match l, h with
    | [], _ => simp at ha
    | [_], _ => simp at hb
    | a :: b :: rest, h => exact absurd rfl (h a b rest)

/-- The rounds of `foldRow` each halve the row, rounding down. -/
theorem foldl_foldLanes_length (alphas values : List E) :
    (alphas.foldl (fun values alpha ↦ foldLanes alpha values) values).length =
      values.length / 2 ^ alphas.length := by
  induction alphas generalizing values with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, foldLanes_length, List.length_cons, Nat.div_div_eq_div_mul,
      pow_succ']

/-- The inner loop of `fold_row`: the first half of the row becomes the fold of its adjacent
pairs; an odd last value is not read. -/
theorem fold_row_inner (half : Std.Usize) (alpha : field.E) (cur : Slice field.E)
    (hlen : half.val = cur.val.length / 2) :
    ∃ cur' : Slice field.E,
      whir.fold_row_loop0_loop0 { start := 0#usize, «end» := half }
        (cur : alloc.vec.Vec field.E) alpha = ok (cur' : alloc.vec.Vec field.E) ∧
      (cur'.val.take half.val).map toE = foldLanes (toE alpha) (cur.val.map toE) := by
  have hmax := cur.property
  unfold whir.fold_row_loop0_loop0
  generalize hC : cur.val.map toE = C
  have hCl : C.length = cur.val.length := by rw [← hC, List.length_map]
  have hFl : (foldLanes (toE alpha) C).length = half.val := by rw [foldLanes_length, hCl, hlen]
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ half
    (fun i (o : Slice field.E) ↦ o.val.length = cur.val.length ∧
      o.val.map toE = (foldLanes (toE alpha) C).take i ++ C.drop i) _ ?_ ?_ 0#usize cur (by simp)
    ⟨rfl, by simp [hC]⟩
  · rintro i o hi ⟨hl, h1⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i half hi.ge) _).trans rfl, ?_⟩
    rw [List.map_take, h1, hi, List.take_append_of_le_length (by simp [hFl]), List.take_take,
      Nat.min_self, List.take_of_length_le hFl.le]
  · rintro i o hi ⟨hl, h1⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i half hi
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_mul 2#usize i (by
      show 2 * i.val ≤ Usize.max; omega)
    have hi1v' : i1.val = 2 * i.val := hi1v
    obtain ⟨e, he, hev⟩ := Library.vec_index o i1 (by show i1.val < o.val.length; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_add i1 1#usize (by
      show i1.val + 1 ≤ Usize.max; omega)
    have hi2v' : i2.val = 2 * i.val + 1 := by rw [hi2v, hi1v']; rfl
    obtain ⟨e2, he2, he2v⟩ := Library.vec_index o i2 (by show i2.val < o.val.length; omega)
    have hread : ∀ (j : ℕ) (x : field.E), i.val ≤ j → o.val[j]? = some x →
        C[j]? = some (toE x) := by
      intro j x hj hx
      have := congrArg (fun l ↦ l[j]?) h1
      simp only [List.getElem?_map, hx, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by omega) hj]
    have hCa := hread _ _ (by omega) (hi1v' ▸ hev)
    have hCb := hread _ _ (by omega) (hi2v' ▸ he2v)
    obtain ⟨e3, he3, he3v⟩ := E.add_spec e e2
    obtain ⟨e4, he4, he4v⟩ := E.mul_spec alpha e3
    obtain ⟨e5, he5, he5v⟩ := E.add_spec e e4
    obtain ⟨x, back, hback, -, hbackv⟩ := Library.vec_index_mut o i (by
      show i.val < o.val.length; omega)
    refine ⟨i', back e5, hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hi1 _).trans ((bind_of_eq he _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq he2 _).trans
        ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans ((bind_of_eq he5 _).trans
        ((bind_of_eq hback _).trans rfl)))))))))
    · show (back e5 : Slice field.E).val.length = _
      rw [hbackv]; simpa using hl
    · show (back e5 : Slice field.E).val.map toE = _
      rw [hbackv, List.map_set, h1, hi']
      refine Library.set_take_drop _ _ _ _ ?_ (by omega)
      rw [foldLanes_getElem? (toE alpha) C i.val _ _ hCa hCb, he5v, he4v, he3v]

/-- The outer loop of `fold_row`: a fold of the row's pairs for each `alpha`. -/
theorem fold_row_outer (alphas : List field.E) (it values : Slice field.E)
    (hit : it.val = alphas) :
    ∃ cur' : Slice field.E,
      whir.fold_row_loop0 (it : core.slice.iter.Iter field.E) (values : alloc.vec.Vec field.E) =
        ok (cur' : alloc.vec.Vec field.E) ∧
      cur'.val.map toE = (alphas.map toE).foldl (fun values alpha ↦ foldLanes alpha values)
        (values.val.map toE) := by
  unfold whir.fold_row_loop0
  refine Loops.list_loop (β := alloc.vec.Vec field.E) _ Library.sliceRep
    (fun l (c : Slice field.E) ↦
      (l.map toE).foldl (fun values alpha ↦ foldLanes alpha values) (c.val.map toE) =
        (alphas.map toE).foldl (fun values alpha ↦ foldLanes alpha values) (values.val.map toE))
    _ ?_ ?_ alphas it values hit rfl
  · rintro it c hrep hinv
    exact ⟨c, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, by simpa using hinv⟩
  · rintro it r rest (c : Slice field.E) hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it _ _ hrep
    obtain ⟨half, hhalf, hhalfv⟩ := Multilinear.usize_div_two (Slice.len c)
    have hlc : (Slice.len c).val = c.val.length := by simp
    obtain ⟨c1, hc1, hc1v⟩ := fold_row_inner half r c (by rw [hhalfv, hlc])
    obtain ⟨c2, hc2, hc2v⟩ := Library.vec_truncate c1 half
    refine ⟨it', c2, ?_, hrep', ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len c) _).trans
        ((bind_of_eq hhalf _).trans ((bind_of_eq hc1 _).trans ((bind_of_eq hc2 _).trans rfl))))
    · show List.foldl _ ((c2 : Slice field.E).val.map toE) _ = _
      rw [hc2v, hc1v, ← hinv]
      rfl

/-- **`fold_row`**: the statement's `foldRow`. The Rust asserts exactly one value is left after
the rounds, each halving the row (rounding down). -/
theorem fold_row_spec (values : alloc.vec.Vec field.E) (alphas : Slice field.E)
    (h : values.length / 2 ^ alphas.length = 1) :
    ∃ e, whir.fold_row values alphas = ok e ∧
      toE e = foldRow (values.val.map toE) (alphas.val.map toE) := by
  obtain ⟨v1, hv1, hv1v⟩ := fold_row_outer alphas.val alphas values rfl
  have hlen : v1.val.length = 1 := by
    have := congrArg List.length hv1v
    rw [foldl_foldLanes_length, List.length_map, List.length_map, List.length_map] at this
    rw [this]
    exact h
  have hone : Slice.len v1 = 1#usize := by scalar_tac
  obtain ⟨e, he, hev⟩ := Library.vec_index v1 0#usize (by show 0 < v1.val.length; omega)
  refine ⟨e, ?_, ?_⟩
  · unfold whir.fold_row
    refine (bind_of_eq (Library.slice_into_iter alphas) _).trans ((bind_of_eq hv1 _).trans
      ((bind_of_eq (Library.vec_len v1) _).trans ?_))
    rw [ite_eq_left hone]
    exact he
  · have hv : v1.val = [e] := by
      match hv : v1.val, hlen, hev with
      | [x], _, hx => simp at hx; rw [hx]
    unfold foldRow
    rw [← hv1v, hv]
    rfl

/-! ## `batched_rows` -/

/-- A row the loops reach is one of the rows the hypotheses range over. -/
theorem mem_take_of_getElem? {α : Type} (l : List α) (n i : ℕ) (x : α) (hi : i < n)
    (hx : l[i]? = some x) : x ∈ l.take n :=
  List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take, ite_eq_left hi, hx]⟩

/-- One row of `batched_rows` and `final_queries_hold`: its lanes, folded. -/
theorem row_folded (level : Std.Usize) (row : alloc.vec.Vec field.K) (level_folds : Slice field.E)
    (h : (lanesOf level.val (toRow row)).length / 2 ^ level_folds.length = 1) :
    ∃ v1 e, whir.lanes_of level row = ok v1 ∧ whir.fold_row v1 level_folds = ok e ∧
      toE e = foldRow (lanesOf level.val (toRow row)) (level_folds.val.map toE) := by
  obtain ⟨v1, hv1, hv1v⟩ := lanes_of_spec level row
  obtain ⟨e, he, hev⟩ := fold_row_spec v1 level_folds (by
    have : v1.length = (lanesOf level.val (toRow row)).length := by
      rw [toRow, ← hv1v, List.length_map]
    rw [this]; exact h)
  exact ⟨v1, e, hv1, he, by rw [hev, hv1v]; rfl⟩

/-- `sumE` with one more term at the end. -/
theorem sumE_append_singleton (l : List E) (x : E) : sumE (l ++ [x]) = sumE l + x := by
  simp [sumE]

/-- **`batched_rows`**: the statement's batched sum of `whirLevels`. Each row batched must fold
to one value (`fold_row`). -/
theorem batched_rows_spec (level : Std.Usize) (words : Slice (alloc.vec.Vec field.K))
    (query_weights level_folds : Slice field.E)
    (h : ∀ row ∈ words.val.take query_weights.length,
      (lanesOf level.val (toRow row)).length / 2 ^ level_folds.length = 1) :
    ∃ e, whir.batched_rows level words query_weights level_folds = ok e ∧
      toE e = sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf level.val row) (level_folds.val.map toE))
        (words.val.map toRow) (query_weights.val.map toE)) := by
  generalize hZ : List.zipWith (fun row queryWeight ↦
    queryWeight * foldRow (lanesOf level.val row) (level_folds.val.map toE))
    (words.val.map toRow) (query_weights.val.map toE) = Z
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨n, hn, hnv⟩ : ∃ n : Std.Usize,
      core.Usize.Insts.CoreCmpOrd.min (Slice.len words) (Slice.len query_weights) = ok n ∧
      n.val = min words.val.length query_weights.val.length := by
    refine ⟨_, Keccak256Proofs.Hasher.usize_min _ _, ?_⟩
    split <;> rename_i hle <;> simp only [Slice.len_val, Slice.length] at hle ⊢ <;> omega
  have hZl : Z.length = n.val := by rw [← hZ, hnv]; simp
  unfold whir.batched_rows
  rust_steps [hzero, Library.slice_len words, Library.slice_len query_weights, hn]
  unfold whir.batched_rows_loop
  refine Loops.range_loop (β := field.E) _ n (fun i acc ↦ toE acc = sumE (Z.take i))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [sumE] using hzerov)
  · rintro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i n hi.ge) _).trans rfl, ?_⟩
    rw [hinv, hi, List.take_of_length_le hZl.le]
  · rintro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i n hi
    obtain ⟨w, hw, hwv⟩ := Library.slice_index query_weights i (by
      show i.val < query_weights.val.length; omega)
    obtain ⟨row, hrow, hrowv⟩ := Library.slice_index words i (by
      show i.val < words.val.length; omega)
    obtain ⟨v1, e1, hv1, he1, he1v⟩ := row_folded level row level_folds
      (h row (mem_take_of_getElem? _ _ _ _ (by show i.val < query_weights.val.length; omega) hrowv))
    obtain ⟨e2, he2, he2v⟩ := E.mul_spec w e1
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e2
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hw _).trans ((bind_of_eq hrow _).trans
        ((bind_of_eq (Library.vec_deref row) _).trans ((bind_of_eq hv1 _).trans
        ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq hacc' _).trans rfl)))))))
    · have hget : Z[i.val]? = some (toE w * toE e1) := by
        rw [← hZ, List.getElem?_zipWith, List.getElem?_map, List.getElem?_map, hrowv, hwv, he1v]
        rfl
      rw [hacc'v, hinv, he2v, hi', List.take_add_one, hget, Option.toList_some,
        sumE_append_singleton]

/-! ## `final_queries_hold` -/

/-- The loop of `subspaceRoots` pops a root from each of its `n` layers. -/
theorem subspaceRootsAux_length (n : ℕ) (last : K) (layer : List K) (h : layer.length = n) :
    (subspaceRootsAux n last layer).length = n := by
  induction n generalizing last layer with
  | zero => rfl
  | succ n ih =>
    match layer, h with
    | x :: rest, h =>
      simp only [subspaceRootsAux, List.map_cons, List.length_cons]
      rw [ih _ _ (by simpa using h)]

/-- The loop of `subspaceAt` gives a value for each root. -/
theorem subspaceAtAux_length (roots : List (K × K)) (basis : K) :
    (subspaceAtAux roots basis).length = roots.length := by
  induction roots generalizing basis with
  | nil => rfl
  | cons r rest ih => obtain ⟨root, inverse⟩ := r; simp [subspaceAtAux, ih]

/-- The statement's `subspaceAt mu` gives `mu + 1` values. -/
theorem subspaceAt_length (mu : ℕ) (x : K) : (subspaceAt mu x).length = mu + 1 := by
  rw [subspaceAt, subspaceAtAux_length, List.length_map, subspaceRoots, List.length_cons,
    subspaceRootsAux_length _ _ _ (by simp)]

/-- **`final_queries_hold`**: the condition `whirLevels` requires of the final level's rows. The
Rust builds the subspace of `mu` (`mu < 64`), folds each row checked (`fold_row`) and evaluates
the residual in the novel basis of the subspace's `mu + 1` values (`novel_basis`). -/
theorem final_queries_hold_spec (level mu : Std.Usize) (queries : Slice Std.U64)
    (words : Slice (alloc.vec.Vec field.K)) (level_folds residual : Slice field.E)
    (hmu : mu.val < 64)
    (hrows : ∀ row ∈ words.val.take queries.length,
      (lanesOf level.val (toRow row)).length / 2 ^ level_folds.length = 1)
    (hres : ∃ k, k ≤ mu.val + 1 ∧ residual.length ≤ 2 ^ k ∧ 2 ^ k ≤ Usize.max) :
    ∃ b, whir.final_queries_hold level mu queries words level_folds residual = ok b ∧
      b = (List.zip (toQueries queries.val) (words.val.map toRow)).all fun (query, row) ↦
        decide (foldRow (lanesOf level.val row) (level_folds.val.map toE) =
          novelEval (residual.val.map toE) (subspaceAt mu.val (K.ofBits query))) := by
  generalize hp : (fun (qr : ℕ × List K) ↦
    decide (foldRow (lanesOf level.val qr.2) (level_folds.val.map toE) =
      novelEval (residual.val.map toE) (subspaceAt mu.val (K.ofBits qr.1)))) = p
  generalize hZ : List.zip (toQueries queries.val) (words.val.map toRow) = Z
  obtain ⟨subspace, hsub, hrep⟩ := Subspace.new_spec mu hmu
  obtain ⟨n, hn, hnv⟩ : ∃ n : Std.Usize,
      core.Usize.Insts.CoreCmpOrd.min (Slice.len queries) (Slice.len words) = ok n ∧
      n.val = min queries.val.length words.val.length := by
    refine ⟨_, Keccak256Proofs.Hasher.usize_min _ _, ?_⟩
    split <;> rename_i hle <;> simp only [Slice.len_val, Slice.length] at hle ⊢ <;> omega
  have hZl : Z.length = n.val := by rw [← hZ, hnv]; simp [toQueries]
  unfold whir.final_queries_hold
  rust_steps [hsub, Library.slice_len queries, Library.slice_len words, hn]
  unfold whir.final_queries_hold_loop
  refine Loops.range_loop (β := Bool) _ n (fun i hold ↦ hold = (Z.take i).all p)
    _ ?_ ?_ 0#usize true (by simp) (by simp)
  · rintro i hold hi hinv
    refine ⟨hold, (bind_of_eq (Keccak256Proofs.range_next_ge i n hi.ge) _).trans rfl, ?_⟩
    rw [hinv, hi, List.take_of_length_le hZl.le]
  · rintro i hold hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i n hi
    obtain ⟨row, hrow, hrowv⟩ := Library.slice_index words i (by
      show i.val < words.val.length; omega)
    obtain ⟨v1, e, hv1, he, hev⟩ := row_folded level row level_folds
      (hrows row (mem_take_of_getElem? _ _ _ _ (by show i.val < queries.val.length; omega) hrowv))
    obtain ⟨q, hq, hqv⟩ := Library.slice_index queries i (by
      show i.val < queries.val.length; omega)
    obtain ⟨what, hwhat, hwhatv⟩ := Subspace.at_spec subspace mu.val q hrep
    have hwl : what.length = mu.val + 1 := by
      have := congrArg List.length hwhatv
      rw [List.length_map, subspaceAt_length] at this
      exact this
    obtain ⟨e1, he1, he1v⟩ := novel_eval_spec residual what (by rw [hwl]; exact hres)
    have hne : core.cmp.PartialEq.ne.default field.E.Insts.CoreCmpPartialEqE e e1 =
        ok (decide (decide (toE e = toE e1) = false)) :=
      (bind_of_eq (E.eq_spec e e1) _).trans rfl
    have hget : Z[i.val]? = some (q.val, toRow row) := by
      rw [← hZ, List.getElem?_zip_eq_some]
      simp [toQueries, hqv, hrowv]
    have hpq : p (q.val, toRow row) = decide (toE e = toE e1) := by
      rw [← hp, hev, he1v, hwhatv, toK_ofBits]
    refine ⟨i', hold && decide (toE e = toE e1), hi', ?_, ?_⟩
    · refine (bind_of_eq hnext _).trans ((bind_of_eq hrow _).trans
        ((bind_of_eq (Library.vec_deref row) _).trans ((bind_of_eq hv1 _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hq _).trans ((bind_of_eq hwhat _).trans
        ((bind_of_eq (Library.vec_deref what) _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hne _).trans ?_)))))))))
      by_cases heq : toE e = toE e1 <;> simp [heq]
    · rw [hi', List.take_add_one, hget, Option.toList_some, List.all_append, ← hinv]
      simp [hpq]

end VerifierProofs.Whir
