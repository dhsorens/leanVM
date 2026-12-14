import VerifierProofs.Field
import VerifierProofs.Multilinear.Library
import VerifierProofs.Multilinear.Ring
import Statement.Verifier.Layout

/-!
# Multilinear and stacking helpers: `crates/verifier/src/multilinear.rs`

One theorem per extracted function of `multilinear.rs`: the call returns, and what it returns
stands for the statement's function (`formal/Statement/Verifier/Multilinear.lean`, and
`Placement` and `stackOffsets` of `formal/Statement/Verifier/Layout.lean`) on what its arguments
stand for. A Rust slice or vector of `E` stands for the list of what its entries stand for,
`s.val.map toE`; a `usize` or `u64` for its value; a `Placement` for `toPlacement` of it.

A hypothesis is there only where the Rust panics without it: a length the Rust asserts, a shift
by 64 or more, a vector longer than `usize::MAX`. Each theorem's docstring says which.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)

namespace VerifierProofs.Multilinear
open verifier

/-! ## `Scaler` -/

/-- A Rust `Scaler` multiplies by `r`: `Scaler::mul` returns, and its value stands for the product
of `r` and its argument. -/
def Scaler.Multiplies (s : multilinear.Scaler) (r : E) : Prop :=
  ∀ a : field.E, ∃ c, multilinear.Scaler.mul s a = ok c ∧ toE c = r * toE a

/-- `Scaler::new r uses` multiplies by `r`, whatever `uses`. -/
theorem Scaler.new_spec (r : field.E) (uses : Std.Usize) :
    ∃ s, multilinear.Scaler.new r uses = ok s ∧ Scaler.Multiplies s (toE r) := by
  unfold multilinear.Scaler.new
  split
  · obtain ⟨s, hs, hm⟩ := Scaled.new_spec r
    exact ⟨.Table s, (bind_of_eq hs _).trans rfl, fun a ↦ hm a⟩
  · refine ⟨.Plain r, rfl, fun a ↦ ?_⟩
    obtain ⟨c, hc, hcv⟩ := E.mul_spec a r
    exact ⟨c, hc, by let := E.commRing; rw [hcv, mul_comm]⟩

/-- `Scaler::mul`: the product by the `r` the scaler was built from. -/
theorem Scaler.mul_spec (s : multilinear.Scaler) (r : E) (h : Scaler.Multiplies s r)
    (a : field.E) : ∃ c, multilinear.Scaler.mul s a = ok c ∧ toE c = r * toE a := h a

/-! ## Loops over two slices -/

theorem zip_map_foldl {α β γ δ : Type} (f : α → β → γ) (g : δ → γ → δ) (a : List α) (b : List β)
    (init : δ) : ((a.zip b).map fun p ↦ f p.1 p.2).foldl g init =
      (List.zipWith f a b).foldl g init := by
  rw [List.zip_eq_zipWith, List.map_zipWith]

/-- `dot`: the statement's `dot`. The Rust asserts the lengths equal. -/
theorem dot_spec (left right : Slice field.E) (h : left.length = right.length) :
    ∃ e, multilinear.dot left right = ok e ∧
      toE e = dot (left.val.map toE) (right.val.map toE) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold multilinear.dot multilinear.dot_loop
  rust_steps [Library.slice_len left, Library.slice_len right, Library.massert_len left right h,
    hzero, Library.slice_iter left, Library.zip_slices left right]
  refine Loops.list_loop _ Library.zipRep
    (fun l acc ↦ (l.map fun p ↦ toE p.1 * toE p.2).foldl (· + ·) (toE acc) =
      dot (left.val.map toE) (right.val.map toE)) _ ?_ ?_ _ _ zero
    (Library.zipRep_init left right h) ?_
  · intro it acc hrep hinv
    exact ⟨acc, (bind_of_eq (Library.zipRep_nil it hrep) _).trans rfl, hinv⟩
  · rintro it ⟨x, y⟩ xs acc hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.zipRep_cons it _ _ hrep
    obtain ⟨e, he, hev⟩ := E.mul_spec x y
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e
    refine ⟨it', acc', ?_, hrep', by simpa [hacc'v, hev] using hinv⟩
    exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hacc' _).trans rfl))
  · rw [zip_map_foldl (fun x y ↦ toE x * toE y), hzerov, dot, List.zipWith_map]

/-- `eq_eval`: the statement's `eqEval`. The Rust asserts the lengths equal. -/
theorem eq_eval_spec (left right : Slice field.E) (h : left.length = right.length) :
    ∃ e, multilinear.eq_eval left right = ok e ∧
      toE e = eqEval (left.val.map toE) (right.val.map toE) := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  unfold multilinear.eq_eval multilinear.eq_eval_loop
  rust_steps [Library.slice_len left, Library.slice_len right, Library.massert_len left right h,
    hone, Library.slice_iter left, Library.zip_slices left right]
  refine Loops.list_loop _ Library.zipRep
    (fun l acc ↦ (l.map fun p ↦ 1 + toE p.1 + toE p.2).foldl (· * ·) (toE acc) =
      eqEval (left.val.map toE) (right.val.map toE)) _ ?_ ?_ _ _ one
    (Library.zipRep_init left right h) ?_
  · intro it acc hrep hinv
    exact ⟨acc, (bind_of_eq (Library.zipRep_nil it hrep) _).trans rfl, hinv⟩
  · rintro it ⟨x, y⟩ xs acc hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.zipRep_cons it _ _ hrep
    obtain ⟨e, he, hev⟩ := E.add_spec one x
    obtain ⟨e1, he1, he1v⟩ := E.add_spec e y
    obtain ⟨acc', hacc', hacc'v⟩ := E.mul_assign_spec acc e1
    refine ⟨it', acc', ?_, hrep', by simpa [hacc'v, he1v, hev, honev] using hinv⟩
    exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq he1 _).trans
      ((bind_of_eq hacc' _).trans rfl)))
  · rw [zip_map_foldl (fun x y ↦ 1 + toE x + toE y), honev, eqEval, List.zipWith_map]

/-! ## Loops and folds over one slice -/

theorem indexMleFrom_cons (g r : E) (rs : List E) (acc : E) :
    indexMleFrom g (r :: rs) acc = indexMleFrom (g * g) rs (acc * (1 + r * (1 + g))) := by
  rw [indexMleFrom]
  exact congrArg (fun p ↦ indexMleFrom p rs _) (E.pow_two g)

/-- `index_mle`: the statement's `indexMle`. -/
theorem index_mle_spec (point : Slice field.E) :
    ∃ e, multilinear.index_mle point = ok e ∧ toE e = indexMle (point.val.map toE) := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨gen, hgen, hgenv⟩ := E.GEN_spec
  unfold multilinear.index_mle multilinear.index_mle_loop
  rust_steps [hone, hgen, Library.slice_into_iter point]
  refine Loops.list_loop (β := field.E × field.E) _ Library.sliceRep
    (fun l acc ↦ indexMleFrom (toE acc.2) (l.map toE) (toE acc.1) =
      indexMle (point.val.map toE)) _ ?_ ?_ point.val point (one, gen) rfl ?_
  · rintro it ⟨acc, g⟩ hrep hinv
    exact ⟨acc, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, by
      simpa [indexMleFrom] using hinv⟩
  · rintro it x xs ⟨acc, g⟩ hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it _ _ hrep
    obtain ⟨e, he, hev⟩ := E.add_spec one g
    obtain ⟨e1, he1, he1v⟩ := E.mul_spec x e
    obtain ⟨e2, he2, he2v⟩ := E.add_spec one e1
    obtain ⟨acc', hacc', hacc'v⟩ := E.mul_assign_spec acc e2
    obtain ⟨g', hg', hg'v⟩ := E.square_spec g
    refine ⟨it', (acc', g'), ?_, hrep', ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq he2 _).trans ((bind_of_eq hacc' _).trans ((bind_of_eq hg' _).trans rfl)))))
    · rw [← hinv, List.map_cons, indexMleFrom_cons, hg'v, hacc'v, he2v, he1v, hev, honev]
  · simp only [honev, hgenv, indexMle]

/-- `poly_eval`: the statement's `polyEval`. -/
theorem poly_eval_spec (coefficients : Slice field.E) (point : field.E) :
    ∃ e, multilinear.poly_eval coefficients point = ok e ∧
      toE e = polyEval (coefficients.val.map toE) (toE point) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold multilinear.poly_eval
  rust_steps [Library.slice_iter coefficients,
    (rfl : core.iter.traits.iterator.Iterator.rev.default _ _ (coefficients : core.slice.iter.Iter field.E) =
      ok { iter := coefficients }), hzero]
  refine Library.fold_list _ _ point Library.revRep Eq
    (fun it h ↦ ⟨it, Library.revRep_nil it h⟩) ?_
    (fun l acc ↦ (l.map toE).foldl (fun acc c ↦ acc * toE point + c) (toE acc) =
      polyEval (coefficients.val.map toE) (toE point)) ?_ coefficients.val.reverse _ zero rfl ?_
  · intro it x xs hrep
    obtain ⟨it', hnext, hrep'⟩ := Library.revRep_cons it x xs hrep
    exact ⟨x, it', hnext, rfl, hrep'⟩
  · rintro a x xs acc rfl hinv
    obtain ⟨e, he, hev⟩ := E.mul_spec acc point
    obtain ⟨e1, he1, he1v⟩ := E.add_spec e a
    refine ⟨e1, (bind_of_eq he _).trans ((bind_of_eq he1 _).trans rfl), ?_⟩
    simpa [he1v, hev] using hinv
  · rw [hzerov, polyEval, List.map_reverse, List.foldl_reverse]

/-! ## Bits of a selector -/

theorem toE_bit (i : Std.U64) (m : ℕ) (c : field.E) (hi : i.val = m)
    (hc : toE c = ⟨⟨lane (i &&& 1#u64)⟩, ⟨lane 0#u64⟩, ⟨lane 0#u64⟩⟩) : toE c = eOfNat (m % 2) := by
  rw [hc, eOfNat, ofK, K.ofBits]
  have : lane (i &&& 1#u64) = UInt64.ofNat (m % 2) := by
    apply UInt64.toNat_inj.mp
    subst hi
    simp only [lane, UScalar.bv_and, UInt64.toNat_ofBitVec, BitVec.toNat_and, UInt64.toNat_ofNat']
    rw [show (1#u64).bv.toNat = 1 from rfl, Nat.and_one_is_mod]
    show i.val % 2 = _
    omega
  rw [this]
  rfl

/-- Bit `k` of `n` as an element of `E`: the closure of `padding_weight`. -/
theorem bit_spec (n : Std.U64) (k : Std.Usize) (hk : k.val < 64) :
    ∃ e, multilinear.padding_weight.closure.Insts.CoreOpsFunctionFnTupleUsizeE.call n k = ok e ∧
      toE e = eOfNat ((n.val >>> k.val) % 2) := by
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.U64, n >>> k = ok i ∧ i.val = n.val >>> k.val := by
    have : n >>> k ⦃ i => i.val = n.val >>> k.val ⦄ := by step*
    exact WP.spec_imp_exists this
  obtain ⟨c, hc, hcv⟩ := E.new_spec (i &&& 1#u64) 0#u64 0#u64
  exact ⟨c, (bind_of_eq hi _).trans ((bind_of_eq (v := i &&& 1#u64) rfl _).trans hc),
    toE_bit i _ c hiv hcv⟩

/-- The same bit, from the closure of `selector_point`. -/
theorem selector_bit_spec (n : Std.U64) (k : Std.Usize) (hk : k.val < 64) :
    ∃ e, multilinear.selector_point.closure.Insts.CoreOpsFunctionFnMutTupleUsizeE.call_mut n k =
        ok (e, n) ∧ toE e = eOfNat ((n.val >>> k.val) % 2) := by
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.U64, n >>> k = ok i ∧ i.val = n.val >>> k.val := by
    have : n >>> k ⦃ i => i.val = n.val >>> k.val ⦄ := by step*
    exact WP.spec_imp_exists this
  obtain ⟨c, hc, hcv⟩ := E.new_spec (i &&& 1#u64) 0#u64 0#u64
  exact ⟨c, (bind_of_eq hi _).trans ((bind_of_eq (v := i &&& 1#u64) rfl _).trans
    ((bind_of_eq hc _).trans rfl)), toE_bit i _ c hiv hcv⟩

/-- `padding_weight`: the statement's `paddingWeight`. The Rust shifts `n` by every `k` up to
`point.len()`, so the point must have fewer than 64 coordinates. -/
theorem padding_weight_spec (point : Slice field.E) (n : Std.U64) (h : point.length < 64) :
    ∃ e, multilinear.padding_weight point n = ok e ∧
      toE e = paddingWeight (point.val.map toE) n.val := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  have hlen : point.val.length < 64 := h
  obtain ⟨low, hlow, hlowv⟩ := Library.fold_list
    (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT field.E))
    multilinear.padding_weight.closure_1.Insts.CoreOpsFunctionFnMutPairEPairUsizeShared2EE n
    Library.enumRep (fun a x ↦ x.2 = a.1 ∧ x.1.val = a.2)
    (fun it h ↦ ⟨it, Library.enumRep_nil it h⟩) Library.enumRep_cons
    (fun l acc ↦ (∀ p ∈ l, p.2 < point.val.length) ∧
      (l.map fun p ↦ (toE p.1, p.2)).foldl (fun pad (p : E × ℕ) ↦
        (1 + eOfNat ((n.val >>> p.2) % 2)) * p.1 + (1 + eOfNat ((n.val >>> p.2) % 2) + p.1) * pad)
        (toE acc) = ((point.val.map toE).zipIdx).foldl (fun pad (p : E × ℕ) ↦
        (1 + eOfNat ((n.val >>> p.2) % 2)) * p.1 + (1 + eOfNat ((n.val >>> p.2) % 2) + p.1) * pad) 1)
    (by
      rintro ⟨r, k⟩ ⟨xk, xr⟩ rest acc ⟨rfl, hk⟩ ⟨hmem, hinv⟩
      have hk' : xk.val < 64 := by
        have := hmem (xr, k) (by simp)
        simp only at hk this
        omega
      obtain ⟨b, hb, hbv⟩ := bit_spec n xk hk'
      obtain ⟨e2, he2, he2v⟩ := E.add_spec one b
      obtain ⟨e3, he3, he3v⟩ := E.mul_spec e2 xr
      obtain ⟨e5, he5, he5v⟩ := E.add_spec e2 xr
      obtain ⟨e6, he6, he6v⟩ := E.mul_spec e5 acc
      obtain ⟨e7, he7, he7v⟩ := E.add_spec e3 e6
      refine ⟨e7, ?_, fun p hp ↦ hmem p (by simp [hp]), ?_⟩
      · exact (bind_of_eq hb _).trans ((bind_of_eq hone _).trans ((bind_of_eq he2 _).trans
          ((bind_of_eq he3 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq he5 _).trans
          ((bind_of_eq he6 _).trans ((bind_of_eq he7 _).trans rfl)))))))
      · simp only at hk
        rw [← hinv, List.map_cons, List.foldl_cons, he7v, he3v, he6v, he5v, he2v, hbv, honev, hk])
    point.val.zipIdx { iter := point, count := 0#usize } one
    ⟨rfl, by have := point.property; simp⟩
    ⟨fun p hp ↦ by
        have := List.mem_zipIdx hp
        omega, by rw [honev, List.zipIdx_map]; rfl⟩
  obtain ⟨b, hb, hbv⟩ := bit_spec n point.len (by simpa using hlen)
  obtain ⟨e3, he3, he3v⟩ := E.add_spec one b
  obtain ⟨e, he, hev⟩ := E.mul_spec e3 low
  refine ⟨e, ?_, ?_⟩
  · unfold multilinear.padding_weight
    exact (bind_of_eq (Library.slice_iter point) _).trans
      ((bind_of_eq (v := ({ iter := point, count := 0#usize } :
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter field.E))) rfl _).trans
      ((bind_of_eq hone _).trans ((bind_of_eq hlow _).trans
      ((bind_of_eq (Library.slice_len point) _).trans ((bind_of_eq hb _).trans
      ((bind_of_eq he3 _).trans he))))))
  · have hl := hlowv.2
    simp only [List.map_nil, List.foldl_nil] at hl
    rw [hev, he3v, hbv, honev, hl, paddingWeight, List.length_map]
    rfl

/-- `selector_point`: the statement's `selectorPoint`. The Rust shifts `selector` by every
`bit < length`, so `length` is at most 64. -/
theorem selector_point_spec (selector : Std.U64) (length : Std.Usize) (h : length.val ≤ 64) :
    ∃ v, multilinear.selector_point selector length = ok v ∧
      v.val.map toE = selectorPoint selector.val length.val := by
  obtain ⟨r, hr, hall⟩ := Library.collect_map
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
    multilinear.selector_point.closure.Insts.CoreOpsFunctionFnMutTupleUsizeE selector
    Library.rangeRep (fun a x ↦ x.val = a) (fun it h ↦ ⟨it, Library.rangeRep_nil it h⟩)
    Library.rangeRep_cons (fun a y ↦ toE y = eOfNat ((selector.val >>> a) % 2))
    (List.range' 0 length.val) { start := 0#usize, «end» := length } (by simp [Library.rangeRep])
    (fun a ha x hx ↦ by
      have : a < length.val := by simpa using ha
      subst hx
      exact selector_bit_spec selector x (by omega))
    (by have := length.hBounds; simp only [List.length_range']; scalar_tac)
  refine ⟨r, ?_, ?_⟩
  · unfold multilinear.selector_point
    exact (bind_of_eq (v := ({ iter := { start := 0#usize, «end» := length }, f := selector } :
      core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) Std.U64)) rfl _).trans hr
  · rw [Library.forall₂_map _ _ _ _ hall, selectorPoint, List.range_eq_range']

/-! ## Placements -/

/-- The statement's `Placement` a Rust `Placement` stands for. -/
def toPlacement (p : multilinear.Placement) : Placement :=
  { variableCount := p.variables.val, index := p.index.val }

theorem Placement.clone_spec (p : multilinear.Placement) :
    multilinear.Placement.Insts.CoreCloneClone.clone p = ok p := rfl

theorem u64_shr (x : Std.U64) (k : Std.Usize) (hk : k.val < 64) :
    ∃ i : Std.U64, x >>> k = ok i ∧ i.val = x.val >>> k.val := by
  have : x >>> k ⦃ i => i.val = x.val >>> k.val ⦄ := by step*
  exact WP.spec_imp_exists this

theorem usize_sub (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ c : Std.Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  have : a - b ⦃ c => c.val = a.val - b.val ⦄ := by step*
  exact WP.spec_imp_exists this

theorem E.clone_eq (x : field.E) : field.E.Insts.CoreCloneClone.clone x = ok x := rfl

/-- `Placement::stack_point`: the statement's `Placement.stackPoint`. The Rust shifts `index` by
`variables` (below 64), subtracts `variables` from `stack_log` (so `variables ≤ stack_log`, where
the statement's subtraction would stop at zero), takes that many selector bits (at most 64) and
appends them to the point (the result must fit a `usize`). -/
theorem Placement.stack_point_spec (p : multilinear.Placement) (point : Slice field.E)
    (stack_log : Std.Usize) (hv : p.variables.val < 64) (hle : p.variables.val ≤ stack_log.val)
    (hw : stack_log.val - p.variables.val ≤ 64)
    (hlen : point.length + (stack_log.val - p.variables.val) ≤ Usize.max) :
    ∃ v, multilinear.Placement.stack_point p point stack_log = ok v ∧
      v.val.map toE = (toPlacement p).stackPoint (point.val.map toE) stack_log.val := by
  obtain ⟨i, hi, hiv⟩ := u64_shr p.index p.variables hv
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub stack_log p.variables hle
  obtain ⟨above, habove, habovev⟩ := selector_point_spec i i1 (by omega)
  obtain ⟨stacked, hstacked, hstackedv⟩ := Library.to_vec field.E.Insts.CoreCloneClone E.clone_eq point
  have hal : (above : Slice field.E).val.length = stack_log.val - p.variables.val := by
    have := congrArg List.length habovev
    simpa [selectorPoint, hi1v] using this
  obtain ⟨r, hr, hrv⟩ := Library.extend_from_slice field.E.Insts.CoreCloneClone E.clone_eq stacked
    above (by simp only [Slice.length, hstackedv, hal]; exact hlen)
  refine ⟨r, ?_, ?_⟩
  · unfold multilinear.Placement.stack_point
    exact (bind_of_eq hi _).trans ((bind_of_eq hi1 _).trans ((bind_of_eq habove _).trans
      ((bind_of_eq hstacked _).trans ((bind_of_eq (Library.vec_deref above) _).trans hr))))
  · show (r : Slice field.E).val.map toE = _
    rw [hrv, List.map_append, hstackedv, habovev, hiv, hi1v]
    rfl

/-- `Placement::eq_above`: the statement's `Placement.eqAbove`. The Rust shifts `index` by
`variables` (below 64), subtracts `variables` from `point.len()` and slices the point from
`variables` (so `variables ≤ point.len()`), and takes that many selector bits (at most 64). -/
theorem Placement.eq_above_spec (p : multilinear.Placement) (point : Slice field.E)
    (hv : p.variables.val < 64) (hle : p.variables.val ≤ point.length)
    (hw : point.length - p.variables.val ≤ 64) :
    ∃ e, multilinear.Placement.eq_above p point = ok e ∧
      toE e = (toPlacement p).eqAbove (point.val.map toE) := by
  obtain ⟨i, hi, hiv⟩ := u64_shr p.index p.variables hv
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub point.len p.variables (by simpa using hle)
  obtain ⟨bits, hbits, hbitsv⟩ := selector_point_spec i i2 (by
    rw [hi2v]; simpa using hw)
  obtain ⟨s1, hs1, hs1v⟩ := Library.slice_index_from point p.variables hle
  have hbl : (bits : Slice field.E).val.length = point.val.length - p.variables.val := by
    have := congrArg List.length hbitsv
    simpa [selectorPoint, hi2v] using this
  obtain ⟨e, he, hev⟩ := eq_eval_spec bits s1 (by simp [Slice.length, hbl, hs1v])
  refine ⟨e, ?_, ?_⟩
  · unfold multilinear.Placement.eq_above
    exact (bind_of_eq hi _).trans ((bind_of_eq (Library.slice_len point) _).trans
      ((bind_of_eq hi2 _).trans ((bind_of_eq hbits _).trans
      ((bind_of_eq (Library.vec_deref bits) _).trans ((bind_of_eq hs1 _).trans he)))))
  · rw [hev, hs1v, List.map_drop]
    show eqEval ((bits : Slice field.E).val.map toE) _ = _
    rw [hbitsv, hiv, hi2v]
    simp [Placement.eqAbove, toPlacement]

theorem saturating_sub_one (value : Std.U64) :
    (UScalar.saturating_sub value 1#u64).val = value.val - 1 := by
  have := value.hBounds
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  simp only [Nat.zero_le, sup_of_le_right]
  apply Nat.mod_eq_of_lt
  scalar_tac

theorem bitLength_le (n : ℕ) (h : n < 2 ^ 64) : bitLength n ≤ 64 := by
  unfold bitLength
  split_ifs with h0
  · omega
  · have := Nat.log_lt_of_lt_pow h0 h
    rw [Nat.log2_eq_log_two]
    omega

theorem leading_zeros_val (x : Std.U64) :
    (Std.core.num.U64.leading_zeros x).val = 64 - bitLength x.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hb := bitLength_le x.val hx
  have h1 : BitVec.leadingZeros x.bv = 64 - bitLength x.val := by
    unfold BitVec.leadingZeros bitLength
    by_cases h0 : x.val = 0
    · have : x.bv = 0 := by
        apply BitVec.eq_of_toNat_eq
        simpa using h0
      simp [this, h0]
    · have : x.bv ≠ 0 := by
        intro h
        apply h0
        show x.bv.toNat = 0
        rw [h]; rfl
      simp only [this, h0, ↓reduceIte, Nat.log2_eq_log_two]
      show 64 - Nat.log 2 x.val - 1 = _
      omega
  simp only [Std.core.num.U64.leading_zeros, h1]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

/-- `log2_ceil`: the statement's `log2Ceil`. -/
theorem log2_ceil_spec (value : Std.U64) :
    ∃ r, multilinear.log2_ceil value = ok r ∧ r.val = log2Ceil value.val := by
  unfold multilinear.log2_ceil
  simp only [core.num.U64.saturating_sub, rust_primitives.arithmetic.saturating_sub_u64,
    core.num.U64.leading_zeros, rust_primitives.arithmetic.leading_zeros_u64, Aeneas.Std.bind_ok]
  have hlz := leading_zeros_val (UScalar.saturating_sub value 1#u64)
  rw [saturating_sub_one] at hlz
  have hbl : bitLength (value.val - 1) ≤ 64 := bitLength_le _ (by scalar_tac)
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2 : Std.U32,
      64#u32 - Std.core.num.U64.leading_zeros (UScalar.saturating_sub value 1#u64) = ok i2 ∧
        i2.val = bitLength (value.val - 1) := by
    have : 64#u32 - Std.core.num.U64.leading_zeros (UScalar.saturating_sub value 1#u64)
        ⦃ i2 => i2.val = bitLength (value.val - 1) ⦄ := by
      step*
    exact WP.spec_imp_exists this
  refine ⟨UScalar.cast .Usize i2, (bind_of_eq hi2 _).trans rfl, ?_⟩
  rw [log2Ceil, ← hi2v]
  exact U32.cast_Usize_val_eq i2

/-- A positive number that shares no bit with its predecessor is a power of two. -/
theorem eq_two_pow_of_and_pred (n : ℕ) (h0 : 0 < n) (h : n &&& (n - 1) = 0) :
    n = 2 ^ Nat.log2 n := by
  by_contra hne
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have bit : ∀ m, 2 ^ Nat.log2 n ≤ m → m < 2 ^ (Nat.log2 n + 1) → m.testBit (Nat.log2 n) = true := by
    intro m h1 h2
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (k := 1) (by simpa using h1)
      (by rw [pow_succ] at h2; omega)]
    rfl
  have := congrArg (fun x ↦ x.testBit (Nat.log2 n)) h
  simp only [Nat.testBit_and, bit n hle hlt, bit (n - 1) (by omega) (by omega), Bool.and_self,
    Nat.zero_testBit] at this
  exact Bool.noConfusion this

theorem find_range (n k : ℕ) (h : k < n) :
    (List.range n).find? (fun i ↦ (2 ^ k).testBit i) = some k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases hk : k < n
    · rw [ih hk]; rfl
    · obtain rfl : k = n := by omega
      have : (List.range k).find? (fun i ↦ (2 ^ k).testBit i) = none := by
        rw [List.find?_eq_none]
        intro i hi
        have : i < k := by simpa using hi
        simp [Nat.testBit_two_pow]
        omega
      rw [this]
      simp [Nat.testBit_two_pow]

theorem is_power_of_two_eq (v : Std.U64) :
    core.num.U64.is_power_of_two v = ok (decide (0 < v.val ∧ v.val &&& (v.val - 1) = 0)) := by
  unfold core.num.U64.is_power_of_two
  by_cases h0 : v = 0#u64
  · subst h0
    simp
  · have hv : 0 < v.val := by
      by_contra hc
      exact h0 (UScalar.eq_of_val_eq (by simp; omega))
    obtain ⟨i, hi, hiv⟩ : ∃ i : Std.U64, v - 1#u64 = ok i ∧ i.val = v.val - 1 := by
      have : v - 1#u64 ⦃ i => i.val = v.val - 1 ⦄ := by step*
      exact WP.spec_imp_exists this
    have hne : (v != 0#u64) = true := by simpa using h0
    rw [ite_eq_left hne]
    refine (bind_of_eq hi _).trans ((bind_of_eq (v := v &&& i) rfl _).trans ?_)
    congr 1
    have : (v &&& i = 0#u64) ↔ v.val &&& (v.val - 1) = 0 := by
      rw [← hiv, ← UScalar.val_and, UScalar.eq_equiv]
      rfl
    simp [this, hv]

theorem require_true (b : Bool) (err : VerifierError) (h : b = true) :
    require b err = ok (.Ok ()) := by
  simp [require, h]

theorem require_false (b : Bool) (err : VerifierError) (h : b = false) :
    require b err = ok (.Err err) := by
  simp [require, h]

theorem branch_ok {α ε : Type} (v : α) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Ok v : core.result.Result α ε) =
      ok (.Continue v) := rfl

theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Err e : core.result.Result α ε) =
      ok (.Break (.Err e)) := rfl

/-- `?` on an `Err`: the function returns it. -/
theorem from_residual_err (α : Type) (e : VerifierError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual α
      (core.convert.From.Blanket VerifierError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

/-- `log2_strict`: `Ok` of the exponent where the statement's `log2Strict` gives one, and
`Err(NotPowerOfTwo)` where it gives none. -/
theorem log2_strict_spec (value : Std.U64) :
    ∃ r, multilinear.log2_strict value = ok r ∧
      match log2Strict value.val with
      | some k => ∃ i : Std.Usize, r = .Ok i ∧ i.val = k
      | none => r = .Err .NotPowerOfTwo := by
  unfold multilinear.log2_strict
  refine Library.bind_exists (is_power_of_two_eq value) ?_
  have hlt : value.val < 2 ^ 64 := by scalar_tac
  by_cases h : 0 < value.val ∧ value.val &&& (value.val - 1) = 0
  · have hpow := eq_two_pow_of_and_pred value.val h.1 h.2
    have hlog : Nat.log2 value.val < 64 := (Nat.log2_lt (by omega)).mpr hlt
    have hfind : ∀ n k, n = 2 ^ k → k < 64 →
        (List.range 64).find? (fun i ↦ n.testBit i) = some k := by
      rintro _ k rfl hk
      exact find_range 64 k hk
    have htz : core.num.U64.trailing_zeros value =
        ok ⟨BitVec.ofNat 32 (Nat.log2 value.val)⟩ := by
      unfold core.num.U64.trailing_zeros
      rw [hfind value.val _ hpow hlog]
      rfl
    rust_steps [require_true _ _ (decide_eq_true h), branch_ok (), htz]
    refine ⟨.Ok (UScalar.cast .Usize (⟨BitVec.ofNat 32 (Nat.log2 value.val)⟩ : Std.U32)),
      Aeneas.Std.bind_ok _ _, ?_⟩
    simp only [log2Strict, h, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hb : bitLength value.val - 1 = Nat.log2 value.val := by
      unfold bitLength
      rw [ite_eq_right (by omega)]
      omega
    rw [hb, U32.cast_Usize_val_eq]
    show (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  · rust_steps [require_false _ _ (decide_eq_false h), branch_err _]
    refine ⟨_, from_residual_err _ _, ?_⟩
    simp only [log2Strict, h, ↓reduceIte]

theorem usize_add (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Std.Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  have : a + b ⦃ c => c.val = a.val + b.val ⦄ := by step*
  exact WP.spec_imp_exists this

/-! ## `eq_kernel` -/

/-- The inner loop of `eq_kernel`: the first `half` entries `v` become `v · (1 + r)`, and the next
`half` become `v · r`. -/
theorem eq_kernel_inner (half : Std.Usize) (scale : multilinear.Scaler) (r : E)
    (hm : Scaler.Multiplies scale r) (out : Slice field.E) (hlen : 2 * half.val ≤ out.length) :
    ∃ out' : Slice field.E,
      multilinear.eq_kernel_loop0_loop0 { start := 0#usize, «end» := half }
        (out : alloc.vec.Vec field.E) half scale = ok (out' : alloc.vec.Vec field.E) ∧
      out'.length = out.length ∧
      (out'.val.take half.val).map toE = ((out.val.take half.val).map toE).map (· * (1 + r)) ∧
      ((out'.val.drop half.val).take half.val).map toE =
        ((out.val.take half.val).map toE).map (· * r) := by
  have hlen' : 2 * half.val ≤ out.val.length := hlen
  have hmax := out.property
  unfold multilinear.eq_kernel_loop0_loop0
  generalize hH : (out.val.take half.val).map toE = H
  generalize hX : (out.val.drop half.val).map toE = X
  have hHl : H.length = half.val := by rw [← hH]; simp; omega
  have hXl : half.val ≤ X.length := by rw [← hX]; simp; omega
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ half
    (fun i (o : Slice field.E) ↦ o.val.length = out.val.length ∧
      (o.val.take half.val).map toE = (H.map (· * (1 + r))).take i ++ H.drop i ∧
      (o.val.drop half.val).map toE = (H.map (· * r)).take i ++ X.drop i) _ ?_ ?_ 0#usize out
    (by simp) ⟨rfl, by simp [hH], by simp [hX]⟩
  · rintro i o hi ⟨hl, h1, h2⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i half hi.ge) _).trans rfl, hl, ?_, ?_⟩
    · rw [h1, hi, List.drop_of_length_le hHl.le, List.take_of_length_le (by simp [hHl])]
      simp
    · rw [List.map_take, h2, hi, List.take_append_of_le_length (by simp [hHl]),
        List.take_take, Nat.min_self, List.take_of_length_le (by simp [hHl])]
  · rintro i o hi ⟨hl, h1, h2⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i half hi
    obtain ⟨e, he, hev⟩ := Library.vec_index o i (by show i.val < o.val.length; omega)
    have hHa : H[i.val]? = some (toE e) := by
      have := congrArg (fun l ↦ l[i.val]?) h1
      simp only [List.getElem?_map, List.getElem?_take, hi, ↓reduceIte, hev, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by simp [hHl]; omega) le_rfl]
    obtain ⟨h, hh, hhv⟩ := hm e
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i half (by omega)
    obtain ⟨x1, back, hback, -, hbackv⟩ := Library.vec_index_mut o i1 (by
      show i1.val < o.val.length; omega)
    obtain ⟨e1, back1, hback1, he1, hback1v⟩ := Library.vec_index_mut (back h) i (by
      show i.val < (back h : Slice field.E).val.length; rw [hbackv]; simp; omega)
    have he1e : e1 = e := by
      rw [hbackv, List.getElem?_set, ite_eq_right (by omega), hev] at he1
      exact (Option.some.inj he1).symm
    subst he1e
    obtain ⟨e2, he2, he2v⟩ := E.add_assign_spec e1 h
    refine ⟨i', back1 e2, hi', ?_, ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hh _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq hback _).trans ((bind_of_eq hback1 _).trans
        ((bind_of_eq he2 _).trans rfl))))))
    · show (back1 e2 : Slice field.E).val.length = _
      rw [hback1v, hbackv]; simpa using hl
    · show ((back1 e2 : Slice field.E).val.take half.val).map toE = _
      rw [hback1v, hbackv, List.take_set, List.take_set,
        List.set_eq_of_length_le (l := List.take _ _) (by simp; omega), List.map_set, h1, hi']
      refine Library.set_take_drop _ _ _ _ ?_ (by omega)
      rw [List.getElem?_map, hHa, he2v, hhv]
      simp only [Option.map_some, Option.some.injEq]
      let := E.commRing
      ring
    · show ((back1 e2 : Slice field.E).val.drop half.val).map toE = _
      rw [hback1v, hbackv, List.drop_set, ite_eq_left hi, List.drop_set, ite_eq_right (by omega),
        List.map_set, h2, hi', show i1.val - half.val = i.val by omega]
      refine Library.set_take_drop _ _ _ _ ?_ (by omega)
      rw [List.getElem?_map, hHa, hhv]
      simp only [Option.map_some, Option.some.injEq]
      let := E.commRing
      ring

theorem eqKernel_snoc (l : List E) (r : E) :
    eqKernel (l ++ [r]) = (eqKernel l).map (· * (1 + r)) ++ (eqKernel l).map (· * r) := by
  simp [eqKernel]

/-- `eq_kernel`: the statement's `eqKernel`. The Rust allocates `1 << point.len()` entries, so
the table must fit a `usize`. -/
theorem eq_kernel_spec (point : Slice field.E) (h : 2 ^ point.length ≤ Usize.max) :
    ∃ v, multilinear.eq_kernel point = ok v ∧ v.val.map toE = eqKernel (point.val.map toE) := by
  have h' : 2 ^ point.val.length ≤ Usize.max := h
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨n, hn, hnv⟩ := Library.usize_shl_one point.len (by simpa using h')
  obtain ⟨out, hout, houtv⟩ := Library.from_elem field.E.Insts.CoreCloneClone (fun _ ↦ rfl) zero n
  have hnv' : n.val = 2 ^ point.val.length := by simpa using hnv
  have hpos : 0 < 2 ^ point.val.length := Nat.pos_of_ne_zero (by simp)
  obtain ⟨x0, back, hback, -, hbackv⟩ := Library.vec_index_mut out 0#usize (by
    show 0 < out.val.length
    rw [houtv, List.length_replicate, hnv']; exact hpos)
  unfold multilinear.eq_kernel multilinear.eq_kernel_loop0
  rust_steps [Library.slice_len point, hn, hzero, hout, hback, hone]
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ point.len
    (fun k (o : Slice field.E) ↦ o.val.length = 2 ^ point.val.length ∧
      (o.val.take (2 ^ k)).map toE = eqKernel ((point.val.take k).map toE)) _ ?_ ?_ 0#usize
    (back one) (by simp) ⟨?_, ?_⟩
  · rintro k o hk ⟨hl, hinv⟩
    have hk' : k.val = point.val.length := by simpa using hk
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge k point.len hk.ge) _).trans rfl, ?_⟩
    show (o : Slice field.E).val.map toE = _
    rw [hk', List.take_of_length_le hl.le, List.take_of_length_le le_rfl] at hinv
    exact hinv
  · rintro k o hk ⟨hl, hinv⟩
    have hk0 : k.val < point.val.length := by simpa using hk
    have hpow : 2 * 2 ^ k.val ≤ 2 ^ point.val.length := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hk0
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k point.len hk
    obtain ⟨half, hhalf, hhalfv⟩ := Library.usize_shl_one k (by omega)
    obtain ⟨e, he, hev⟩ := Library.slice_index point k hk0
    obtain ⟨scale, hscale, hm⟩ := Scaler.new_spec e half
    obtain ⟨o', ho', hl', h1, h2⟩ := eq_kernel_inner half scale (toE e) hm o (by
      show 2 * half.val ≤ o.val.length; omega)
    refine ⟨k', o', hk', ?_, hl'.trans hl, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hhalf _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hscale _).trans ((bind_of_eq ho' _).trans rfl))))
    · rw [hk', pow_succ, Nat.mul_two, List.take_add, List.map_append, List.take_add_one, hev,
        List.map_append, ← hhalfv, h1, h2, hhalfv, hinv]
      exact (eqKernel_snoc _ _).symm
  · show (back one : Slice field.E).val.length = _
    rw [hbackv, List.length_set, houtv, List.length_replicate, hnv']
  · show ((back one : Slice field.E).val.take (2 ^ 0)).map toE = _
    rw [hbackv, houtv, pow_zero]
    obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
    rw [hm, List.replicate_succ]
    simp [eqKernel, honev]

theorem usize_mul (a b : Std.Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Std.Usize, a * b = ok c ∧ c.val = a.val * b.val := by
  have : a * b ⦃ c => c.val = a.val * b.val ⦄ := by step*
  exact WP.spec_imp_exists this

theorem usize_div_two (a : Std.Usize) : ∃ c : Std.Usize, a / 2#usize = ok c ∧ c.val = a.val / 2 := by
  have : a / 2#usize ⦃ c => c.val = a.val / 2 ⦄ := by step*
  exact WP.spec_imp_exists this

/-! ## `multilinear_eval` -/

theorem foldPairs_length (r : E) (C : List E) : (foldPairs r C).length = C.length / 2 := by
  fun_induction foldPairs r C with
  | case1 a b rest ih => simp [ih]; omega
  | case2 l h =>
    match l, h with
    | [], _ => rfl
    | [_], _ => simp
    | a :: b :: rest, h => exact absurd rfl (h a b rest)

theorem foldPairs_getElem? (r : E) (C : List E) (i : ℕ) (a b : E) (ha : C[2 * i]? = some a)
    (hb : C[2 * i + 1]? = some b) : (foldPairs r C)[i]? = some (a * (1 + r) + b * r) := by
  fun_induction foldPairs r C generalizing i with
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

/-- The inner loop of `multilinear_eval`: the first half of the table becomes the fold of its
adjacent pairs. -/
theorem multilinear_eval_inner (half : Std.Usize) (scale : multilinear.Scaler) (r : E)
    (hm : Scaler.Multiplies scale r) (cur : Slice field.E) (hlen : cur.val.length = 2 * half.val) :
    ∃ cur' : Slice field.E,
      multilinear.multilinear_eval_loop0_loop0 { start := 0#usize, «end» := half }
        (cur : alloc.vec.Vec field.E) scale = ok (cur' : alloc.vec.Vec field.E) ∧
      cur'.val.length = cur.val.length ∧
      (cur'.val.take half.val).map toE = foldPairs r (cur.val.map toE) := by
  have hmax := cur.property
  unfold multilinear.multilinear_eval_loop0_loop0
  generalize hC : cur.val.map toE = C
  have hCl : C.length = 2 * half.val := by rw [← hC, List.length_map, hlen]
  have hFl : (foldPairs r C).length = half.val := by rw [foldPairs_length, hCl]; omega
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ half
    (fun i (o : Slice field.E) ↦ o.val.length = cur.val.length ∧
      o.val.map toE = (foldPairs r C).take i ++ C.drop i) _ ?_ ?_ 0#usize cur (by simp)
    ⟨rfl, by simp [hC]⟩
  · rintro i o hi ⟨hl, h1⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i half hi.ge) _).trans rfl, hl, ?_⟩
    rw [List.map_take, h1, hi, List.take_append_of_le_length (by simp [hFl]), List.take_take,
      Nat.min_self, List.take_of_length_le hFl.le]
  · rintro i o hi ⟨hl, h1⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i half hi
    obtain ⟨i1, hi1, hi1v⟩ := usize_mul 2#usize i (by
      show 2 * i.val ≤ Usize.max; omega)
    have hi1v' : i1.val = 2 * i.val := hi1v
    obtain ⟨e, he, hev⟩ := Library.vec_index o i1 (by show i1.val < o.val.length; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i1 1#usize (by
      show i1.val + 1 ≤ Usize.max; omega)
    have hi2v' : i2.val = 2 * i.val + 1 := by rw [hi2v, hi1v']; rfl
    obtain ⟨e2, he2, he2v⟩ := Library.vec_index o i2 (by show i2.val < o.val.length; omega)
    have hread : ∀ (j : ℕ) (x : field.E), i.val ≤ j → o.val[j]? = some x → C[j]? = some (toE x) := by
      intro j x hj hx
      have := congrArg (fun l ↦ l[j]?) h1
      simp only [List.getElem?_map, hx, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by omega) hj]
    have hCa := hread _ _ (by omega) (hi1v' ▸ hev)
    have hCb := hread _ _ (by omega) (hi2v' ▸ he2v)
    obtain ⟨e3, he3, he3v⟩ := E.add_spec e e2
    obtain ⟨e4, he4, he4v⟩ := hm e3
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
      rw [foldPairs_getElem? r C i.val _ _ hCa hCb, he5v, he4v, he3v]
      simp only [Option.some.injEq]
      let := E.commRing
      ring

/-- The outer loop of `multilinear_eval`: a fold of the table's pairs for each coordinate. -/
theorem multilinear_eval_outer (point : List field.E) :
    ∀ (it : Slice field.E) (cur : Slice field.E), it.val = point →
      cur.val.length = 2 ^ point.length →
      ∃ cur' : Slice field.E,
        multilinear.multilinear_eval_loop0 (it : core.slice.iter.Iter field.E)
          (cur : alloc.vec.Vec field.E) = ok (cur' : alloc.vec.Vec field.E) ∧
        cur'.val.length = 1 ∧
        cur'.val.map toE =
          (point.map toE).foldl (fun c r ↦ foldPairs r c) (cur.val.map toE) := by
  intro it cur hit hcur
  unfold multilinear.multilinear_eval_loop0
  refine Loops.list_loop (β := alloc.vec.Vec field.E) _ Library.sliceRep
    (fun l (c : Slice field.E) ↦ c.val.length = 2 ^ l.length ∧
      (l.map toE).foldl (fun c r ↦ foldPairs r c) (c.val.map toE) =
        (point.map toE).foldl (fun c r ↦ foldPairs r c) (cur.val.map toE)) _ ?_ ?_ point it cur
    hit ⟨hcur, rfl⟩
  · rintro it c hrep ⟨hl, hinv⟩
    exact ⟨c, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, by simpa using hl,
      by simpa using hinv⟩
  · rintro it r rest (c : Slice field.E) hrep ⟨hl, hinv⟩
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it _ _ hrep
    obtain ⟨half, hhalf, hhalfv⟩ := usize_div_two (Slice.len c)
    have hlc : (Slice.len c).val = c.val.length := by simp
    have hhalfv' : half.val = 2 ^ rest.length := by
      rw [hhalfv, hlc, hl, List.length_cons, pow_succ]; omega
    have hl2 : c.val.length = 2 * half.val := by
      rw [hl, hhalfv', List.length_cons, pow_succ]; omega
    obtain ⟨scale, hscale, hm⟩ := Scaler.new_spec r half
    obtain ⟨c1, hc1, hc1l, hc1v⟩ := multilinear_eval_inner half scale (toE r) hm c hl2
    obtain ⟨half', hhalf', hhalf'v⟩ := usize_div_two (Slice.len c1)
    have hlc1 : (Slice.len c1).val = c1.val.length := by simp
    have hh' : half'.val = half.val := by rw [hhalf'v, hlc1, hc1l, hl2]; omega
    obtain ⟨c2, hc2, hc2v⟩ := Library.vec_truncate c1 half'
    refine ⟨it', c2, ?_, hrep', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len c) _).trans
        ((bind_of_eq hhalf _).trans ((bind_of_eq hscale _).trans ((bind_of_eq hhalf _).trans
        ((bind_of_eq hc1 _).trans ((bind_of_eq (Library.vec_len c1) _).trans
        ((bind_of_eq hhalf' _).trans ((bind_of_eq hc2 _).trans rfl))))))))
    · show (c2 : Slice field.E).val.length = _
      rw [hc2v, List.length_take, hh', hc1l, hl2, hhalfv']; omega
    · show List.foldl _ ((c2 : Slice field.E).val.map toE) _ = _
      rw [hc2v, hh', hc1v, ← hinv]
      rfl

/-- The size check of `multilinear_eval`. -/
theorem multilinear_size_check {T : Type} (mle : Slice T) (point : Slice field.E)
    (h : point.length < 64 → 2 ^ point.length ≤ Usize.max) :
    (if Slice.len point < 64#usize then do
        let i1 ← core.slice.Slice.len mle
        let i2 ← 1#usize <<< Slice.len point
        ok (decide (i1 = i2))
      else ok false) =
      ok (decide (point.length < 64 ∧ mle.length = 2 ^ point.length)) := by
  by_cases hlt : point.val.length < 64
  · have hlt' : Slice.len point < 64#usize := by scalar_tac
    obtain ⟨z, hz, hzv⟩ := Library.usize_shl_one (Slice.len point) (by simpa using h hlt)
    rw [ite_eq_left hlt']
    refine (bind_of_eq (Library.slice_len mle) _).trans ((bind_of_eq hz _).trans ?_)
    congr 1
    have : (Slice.len mle = z) ↔ mle.val.length = 2 ^ point.val.length := by
      rw [UScalar.eq_equiv, hzv]; simp
    simp [Slice.length, this, hlt]
  · have hlt' : ¬ Slice.len point < 64#usize := by scalar_tac
    rw [ite_eq_right hlt']
    simp [Slice.length, hlt]

/-- `multilinear_eval`: `Ok` of the statement's `multilinearEval` when the point has fewer than
64 coordinates and the table `2^|point|` entries, and `Err(MultilinearSize)` otherwise. The entries
are converted by `into`, which returns `conv` of its argument. The Rust computes
`1 << point.len()` when `point.len() < 64`, which must then fit a `usize`. -/
theorem multilinear_eval_spec {T : Type} (copy : core.marker.Copy T)
    (into : core.convert.Into T field.E) (conv : T → field.E)
    (hinto : ∀ x, into.into x = ok (conv x)) (mle : Slice T) (point : Slice field.E)
    (h : point.length < 64 → 2 ^ point.length ≤ Usize.max) :
    ∃ r, multilinear.multilinear_eval copy into mle point = ok r ∧
      if point.length < 64 ∧ mle.length = 2 ^ point.length then
        ∃ e, r = .Ok e ∧
          toE e = multilinearEval (mle.val.map fun x ↦ toE (conv x)) (point.val.map toE)
      else r = .Err .MultilinearSize := by
  unfold multilinear.multilinear_eval
  rust_steps [Library.slice_len point, multilinear_size_check mle point h]
  by_cases hsize : point.length < 64 ∧ mle.length = 2 ^ point.length
  · obtain ⟨cur, hcur, hall⟩ := Library.collect_map
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (multilinear.multilinear_eval.closure.Insts.CoreOpsFunctionFnMutTupleShared0TE copy into) ()
      Library.sliceRep Eq (fun it h ↦ ⟨it, Library.sliceRep_nil it h⟩)
      (fun it x xs h ↦ by
        obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs h
        exact ⟨x, it', hnext, rfl, hrep'⟩)
      (fun a y ↦ toE y = toE (conv a)) mle.val mle rfl
      (fun a _ x hx ↦ by
        subst hx
        exact ⟨conv a, (bind_of_eq (hinto a) _).trans rfl, rfl⟩)
      mle.property
    have hcurl : cur.val.length = 2 ^ point.val.length := by
      rw [← hall.length_eq]; exact hsize.2
    obtain ⟨cur1, hcur1, hcur1l, hcur1v⟩ := multilinear_eval_outer point.val point cur rfl hcurl
    obtain ⟨e, he, hev⟩ := Library.vec_index cur1 0#usize (by
      show 0 < cur1.val.length; omega)
    rust_steps [require_true _ _ (decide_eq_true hsize), branch_ok ()]
    refine ⟨.Ok e, ?_, ?_⟩
    · exact (bind_of_eq (Library.slice_iter mle) _).trans
        ((bind_of_eq (v := ({ iter := mle, f := () } : core.iter.adapters.map.Map
          (core.slice.iter.Iter T) (multilinear.multilinear_eval.closure T))) rfl _).trans
        ((bind_of_eq hcur _).trans ((bind_of_eq (Library.slice_into_iter point) _).trans
        ((bind_of_eq hcur1 _).trans ((bind_of_eq he _).trans rfl)))))
    · simp only [hsize, and_self, ↓reduceIte]
      refine ⟨e, rfl, ?_⟩
      rw [multilinearEval, ← Library.forall₂_map _ _ _ _ hall, ← hcur1v]
      obtain ⟨x, hx⟩ : ∃ x, cur1.val = [x] := by
        match hc : cur1.val, hcur1l with
        | [x], _ => exact ⟨x, rfl⟩
      rw [hx] at hev ⊢
      simp at hev
      simp [hev]
  · rust_steps [require_false _ _ (decide_eq_false hsize), branch_err _]
    refine ⟨_, from_residual_err _ _, ?_⟩
    simp only [hsize, ↓reduceIte]

/-! ## `stack_offsets` -/

/-- The order `stack_offsets` sorts the blocks by: larger first, ties by index. -/
def blockBefore (size : ℕ → ℕ) (i j : ℕ) : Bool :=
  decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))

theorem blockBefore_iff (size : ℕ → ℕ) (i j : ℕ) :
    blockBefore size i j = true ↔ size j < size i ∨ (size i = size j ∧ i ≤ j) := by
  simp [blockBefore]

/-- Inserting block `k`, later than every block of a sorted list, after the last block that is not
smaller keeps the list sorted. -/
theorem pairwise_insert (size : ℕ → ℕ) (L : List ℕ) (k r : ℕ) (hr : r ≤ L.length)
    (hlt : ∀ x ∈ L, x < k) (hs : L.Pairwise fun a b ↦ blockBefore size a b = true)
    (h1 : ∀ j x, r ≤ j → L[j]? = some x → size x < size k)
    (h2 : ∀ x, r ≠ 0 → L[r - 1]? = some x → ¬ size x < size k) :
    (L.take r ++ k :: L.drop r).Pairwise fun a b ↦ blockBefore size a b = true := by
  have hs' := hs
  rw [← List.take_append_drop r L, List.pairwise_append] at hs'
  obtain ⟨ht, hd, htd⟩ := hs'
  have hk : ∀ a ∈ L.take r, blockBefore size a k = true := by
    intro a ha
    have ha' : a < k := hlt a (List.mem_of_mem_take ha)
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := by
      cases r with
      | zero => simp at ha
      | succ m => exact ⟨m, rfl⟩
    rw [blockBefore_iff]
    rw [List.take_add_one] at ha ht
    cases hz : L[m]? with
    | none =>
      have hm : L.length ≤ m := by simpa using hz
      omega
    | some z =>
      have hzk : ¬ size z < size k := h2 z (by omega) (by simpa using hz)
      rw [hz] at ha ht
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ha
      have haz : size z ≤ size a := by
        rcases ha with ha | rfl
        · have := (List.pairwise_append.mp ht).2.2 a ha z (by simp)
          rw [blockBefore_iff] at this
          omega
        · exact le_rfl
      omega
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨ht, ⟨?_, hd⟩, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    rw [List.getElem?_drop] at hj
    rw [blockBefore_iff]
    exact Or.inl (h1 _ y (by omega) hj)
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hk a ha
    · exact htd a ha b hb

/-- Two lists of the same blocks, both sorted, are the same list. -/
theorem eq_mergeSort (size : ℕ → ℕ) (L R : List ℕ) (hp : L.Perm R)
    (hs : L.Pairwise fun a b ↦ blockBefore size a b = true) :
    L = R.mergeSort (blockBefore size) := by
  refine List.Perm.eq_of_pairwise (le := fun a b ↦ blockBefore size a b = true) ?_ hs
    (List.pairwise_mergeSort ?_ ?_ R) (hp.trans (List.mergeSort_perm R _).symm)
  · intro a b _ _ hab hba
    rw [blockBefore_iff] at hab hba
    omega
  · intro a b c hab hbc
    rw [blockBefore_iff] at hab hbc ⊢
    omega
  · intro a b
    rw [Bool.or_eq_true, blockBefore_iff, blockBefore_iff]
    omega

/-- The size of block `i`, as the statement reads it. -/
def blockSize (sizes : List Std.Usize) (i : ℕ) : ℕ := (sizes.map (·.val)).getD i 0

theorem blockSize_eq (sizes : List Std.Usize) (i : ℕ) (s : Std.Usize) (h : sizes[i]? = some s) :
    blockSize sizes i = s.val := by
  simp [blockSize, List.getD, h]

theorem u64_add (a b : Std.U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c : Std.U64, a + b = ok c ∧ c.val = a.val + b.val := by
  have h' : a.val + b.val ≤ U64.max := by scalar_tac
  have : a + b ⦃ c => c.val = a.val + b.val ⦄ := by step*
  exact WP.spec_imp_exists this

theorem u64_shl_one (i : Std.Usize) (h : i.val < 64) :
    ∃ z : Std.U64, 1#u64 <<< i = ok z ∧ z.val = 2 ^ i.val := by
  have hp : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
  have : 1#u64 <<< i ⦃ z => z.val = 2 ^ i.val ⦄ := by
    step*
  exact WP.spec_imp_exists this

/-- `insert` on a `Vec` with room. -/
theorem vec_insert {T : Type} (v : Slice T) (i : Std.Usize) (x : T)
    (hi : i.val ≤ v.length) (h : v.length + 1 ≤ Usize.max) :
    ∃ r : Slice T, alloc.vec.Vec.insert (v : alloc.vec.Vec T) i x = ok (r : alloc.vec.Vec T) ∧
      r.val = v.val.take i.val ++ x :: v.val.drop i.val := by
  have hi' : i.val ≤ v.val.length := hi
  have hv : v.val.length = v.length := rfl
  have hcond : i.val ≤ (Slice.len v).val ∧ (Slice.len v).val ≤ Slice.length v :=
    ⟨by simpa using hi', by simp⟩
  obtain ⟨right, s, hdrain, hright, hs⟩ : ∃ right s,
      rust_primitives.sequence.seq_drain v i (Slice.len v) = ok (right, s) ∧
        right.val = v.val.drop i.val ∧ s.val = v.val.take i.val := by
    simp only [rust_primitives.sequence.seq_drain, hcond, and_self, ↓reduceDIte]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [Keccak256Proofs.slice_from_val]
      simp
    · rw [Keccak256Proofs.slice_from_val]
      simp
  have hslen : s.val.length = i.val := by rw [hs]; simp; omega
  obtain ⟨s1, hpush, hs1⟩ : ∃ s1, rust_primitives.sequence.seq_push s x = ok s1 ∧
      s1.val = s.val ++ [x] := by
    have := Loops.vec_push s x (by show s.val.length < _; omega)
    simpa [alloc.vec.Vec.push] using this
  have hlen : (s1.val ++ right.val).length ≤ Usize.max := by
    rw [hs1, hright, hs]
    simp
    omega
  refine ⟨Slice.from (s1.val ++ right.val) hlen, ?_, ?_⟩
  · unfold alloc.vec.Vec.insert
    refine (bind_of_eq (v := Slice.len v) rfl _).trans ?_
    refine (bind_of_eq hdrain _).trans ?_
    refine (bind_of_eq hpush _).trans ?_
    simp only [rust_primitives.sequence.seq_concat, hlen, ↓reduceDIte]
    exact Aeneas.Std.bind_ok _ _
  · rw [Keccak256Proofs.slice_from_val, hs1, hright, hs]
    simp

/-- One turn of the search for a block's place, at the front: stop. -/
theorem stack_search_zero (sizes order : Slice Std.Usize) (index position : Std.Usize)
    (hp : position.val = 0) :
    multilinear.stack_offsets_loop0_loop0.body sizes (order : alloc.vec.Vec Std.Usize) index
      position = ok (.done position) := by
  have h : ¬ position > 0#usize := by scalar_tac
  unfold multilinear.stack_offsets_loop0_loop0.body
  rw [ite_eq_right h]

/-- One turn of the search for a block's place: back past a smaller block, or stop. -/
theorem stack_search_pos (sizes order : Slice Std.Usize) (index position : Std.Usize)
    (hi : index.val < sizes.length) (ho : ∀ x ∈ order.val, x.val < sizes.length)
    (hp : 0 < position.val) (hpl : position.val ≤ order.length) :
    ∃ (i x : Std.Usize), i.val = position.val - 1 ∧ order.val[i.val]? = some x ∧
      multilinear.stack_offsets_loop0_loop0.body sizes (order : alloc.vec.Vec Std.Usize) index
        position = ok (if blockSize sizes.val x.val < blockSize sizes.val index.val then .cont i
          else .done position) := by
  have h : position > 0#usize := by scalar_tac
  have hpl' : position.val ≤ order.val.length := hpl
  obtain ⟨i, hi', hiv⟩ := usize_sub position 1#usize (by scalar_tac)
  have hiv' : i.val = position.val - 1 := by simpa using hiv
  obtain ⟨x, hx, hxv⟩ := Library.vec_index order i (by show i.val < order.val.length; omega)
  have hxs : x.val < sizes.length := ho x (List.mem_of_getElem? hxv)
  obtain ⟨a, ha, hav⟩ := Library.slice_index sizes x hxs
  obtain ⟨b, hb, hbv⟩ := Library.slice_index sizes index hi
  refine ⟨i, x, hiv', hxv, ?_⟩
  unfold multilinear.stack_offsets_loop0_loop0.body
  rw [ite_eq_left h]
  refine (bind_of_eq hi' _).trans ((bind_of_eq hx _).trans ((bind_of_eq ha _).trans
    ((bind_of_eq hb _).trans ?_)))
  rw [blockSize_eq _ _ _ hav, blockSize_eq _ _ _ hbv]
  by_cases hab : a.val < b.val
  · have hab' : a < b := by scalar_tac
    rw [ite_eq_left hab', ite_eq_left hab]
  · have hab' : ¬ a < b := by scalar_tac
    rw [ite_eq_right hab', ite_eq_right hab]

/-- The search for a block's place: from `position` back to the last block that is not smaller. -/
theorem stack_search (sizes order : Slice Std.Usize) (index : Std.Usize)
    (hi : index.val < sizes.length) (ho : ∀ x ∈ order.val, x.val < sizes.length) :
    ∀ (n : ℕ) (position : Std.Usize), position.val = n → position.val ≤ order.length →
      ∃ r : Std.Usize, multilinear.stack_offsets_loop0_loop0 sizes
          (order : alloc.vec.Vec Std.Usize) index position = ok r ∧ r.val ≤ position.val ∧
        (∀ j x, r.val ≤ j → j < position.val → order.val[j]? = some x →
          blockSize sizes.val x.val < blockSize sizes.val index.val) ∧
        (∀ x, r.val ≠ 0 → order.val[r.val - 1]? = some x →
          ¬ blockSize sizes.val x.val < blockSize sizes.val index.val) := by
  intro n
  induction n with
  | zero =>
    intro position hp _
    refine ⟨position, ?_, le_rfl, fun j x h1 h2 ↦ by omega, fun x h ↦ by omega⟩
    unfold multilinear.stack_offsets_loop0_loop0
    rw [loop.eq_def, stack_search_zero sizes order index position hp, Aeneas.Std.bind_ok]
  | succ n ih =>
    intro position hp hpl
    obtain ⟨i, x, hiv, hx, hbody⟩ := stack_search_pos sizes order index position hi ho (by omega) hpl
    by_cases hlt : blockSize sizes.val x.val < blockSize sizes.val index.val
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨r, hr, hle, h1, h2⟩ := ih i (by omega) (by omega)
      refine ⟨r, ?_, by omega, fun j y hj1 hj2 hy ↦ ?_, h2⟩
      · unfold multilinear.stack_offsets_loop0_loop0 at hr ⊢
        rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
        exact hr
      · by_cases hji : j < i.val
        · exact h1 j y hj1 hji hy
        · have : j = i.val := by omega
          subst this
          rw [hx] at hy
          cases hy
          exact hlt
    · rw [ite_eq_right hlt] at hbody
      refine ⟨position, ?_, le_rfl, fun j y h1 h2 ↦ by omega, fun y _ hy ↦ ?_⟩
      · unfold multilinear.stack_offsets_loop0_loop0
        rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
      · rw [← hiv, hx] at hy
        cases hy
        exact hlt

/-- The first loop of `stack_offsets`: the blocks in the order they are laid. -/
theorem stack_order (sizes : Slice Std.Usize) (order0 : Slice Std.Usize) (h0 : order0.val = []) :
    ∃ order : Slice Std.Usize,
      multilinear.stack_offsets_loop0 { start := 0#usize, «end» := Slice.len sizes } sizes
        (order0 : alloc.vec.Vec Std.Usize) = ok (order : alloc.vec.Vec Std.Usize) ∧
      order.val.map (·.val) =
        (List.range sizes.length).mergeSort (blockBefore (blockSize sizes.val)) := by
  have hmax := sizes.property
  have hn : (Slice.len sizes).val = sizes.val.length := by simp
  unfold multilinear.stack_offsets_loop0
  refine Loops.range_loop (β := alloc.vec.Vec Std.Usize) _ (Slice.len sizes)
    (fun i (o : Slice Std.Usize) ↦ (o.val.map (·.val)).Perm (List.range i) ∧
      (o.val.map (·.val)).Pairwise fun a b ↦ blockBefore (blockSize sizes.val) a b = true)
    (fun (o : Slice Std.Usize) ↦ o.val.map (·.val) =
        (List.range sizes.length).mergeSort (blockBefore (blockSize sizes.val)))
    ?_ ?_ 0#usize order0 (by simp) (by simp [h0])
  · rintro i (o : Slice Std.Usize) hi ⟨hperm, hsorted⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    refine eq_mergeSort _ _ _ ?_ hsorted
    rw [hi, hn] at hperm
    exact hperm
  · rintro i (o : Slice Std.Usize) hi ⟨hperm, hsorted⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hol : o.val.length = i.val := by
      have := hperm.length_eq
      simpa using this
    have hmem : ∀ x ∈ o.val, x.val < i.val := by
      intro x hx
      have : x.val ∈ List.range i.val := hperm.subset (List.mem_map_of_mem hx)
      simpa using this
    obtain ⟨r, hr, hrle, h1, h2⟩ := stack_search sizes o i (by show i.val < sizes.val.length; omega)
      (fun x hx ↦ by have := hmem x hx; show x.val < sizes.val.length; omega) _ (Slice.len o) rfl
      (by simp [Slice.length])
    have hrle' : r.val ≤ o.val.length := by simpa using hrle
    obtain ⟨o', ho', ho'v⟩ := vec_insert o r i hrle' (by show o.val.length + 1 ≤ _; omega)
    refine ⟨i', o', hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len o) _).trans
        ((bind_of_eq hr _).trans ((bind_of_eq ho' _).trans rfl)))
    · rw [ho'v, hi', List.range_succ, List.map_append, List.map_cons]
      refine List.perm_middle.trans ((List.Perm.cons _ ?_).trans
        (List.perm_append_singleton _ _).symm)
      rw [← List.map_append, List.take_append_drop]
      exact hperm
    · rw [ho'v, List.map_append, List.map_cons, List.map_take, List.map_drop]
      refine pairwise_insert _ _ _ _ (by simpa using hrle') ?_ hsorted ?_ ?_
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmem y hy
      · intro j x hj hx
        rw [List.getElem?_map] at hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        have hjl : j < o.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hy
          cases hy
        exact h1 j y hj (by simpa using hjl) hy
      · intro x hr0 hx
        rw [List.getElem?_map] at hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact h2 y hr0 hy

/-- The second loop of `stack_offsets`: each block, in order, takes the running total as its
offset. -/
theorem stack_place (sizes : Slice Std.Usize) (hs : ∀ s ∈ sizes.val, s.val < 64)
    (final : List ℕ × ℕ) (l : List Std.Usize) (it : Slice Std.Usize) (offsets : Slice Std.U64)
    (total : Std.U64) (hit : it.val = l) (hl : ∀ x ∈ l, x.val < sizes.length)
    (hlen : offsets.length = sizes.length)
    (hsum : total.val + (l.map fun x ↦ 2 ^ blockSize sizes.val x.val).sum < 2 ^ 64)
    (hfinal : (l.map (·.val)).foldl (fun (acc : List ℕ × ℕ) i ↦
        (acc.1.set i acc.2, acc.2 + 2 ^ blockSize sizes.val i))
      (offsets.val.map (·.val), total.val) = final) :
    ∃ (offsets' : Slice Std.U64) (total' : Std.U64),
      multilinear.stack_offsets_loop1 (it : alloc.vec.into_iter.IntoIter Std.Usize) sizes
        (offsets : alloc.vec.Vec Std.U64) total = ok ((offsets' : alloc.vec.Vec Std.U64), total') ∧
      (offsets'.val.map (·.val), total'.val) = final := by
  unfold multilinear.stack_offsets_loop1
  refine Exists.elim (Loops.list_loop
    (I := alloc.vec.into_iter.IntoIter Std.Usize) (T := Std.Usize)
    (β := alloc.vec.Vec Std.U64 × Std.U64) (γ := alloc.vec.Vec Std.U64 × Std.U64)
    (fun (iter1, offsets1, total1) ↦ multilinear.stack_offsets_loop1.body sizes iter1 offsets1
      total1)
    (fun it l ↦ (it : Slice Std.Usize).val = l)
    (fun l acc ↦ (∀ x ∈ l, x.val < sizes.length) ∧ (acc.1 : Slice Std.U64).length = sizes.length ∧
      acc.2.val + (l.map fun x ↦ 2 ^ blockSize sizes.val x.val).sum < 2 ^ 64 ∧
      (l.map (·.val)).foldl (fun (acc : List ℕ × ℕ) i ↦
          (acc.1.set i acc.2, acc.2 + 2 ^ blockSize sizes.val i))
        ((acc.1 : Slice Std.U64).val.map (·.val), acc.2.val) = final)
    (fun r ↦ ((r.1 : Slice Std.U64).val.map (·.val), r.2.val) = final)
    ?_ ?_ l it (offsets, total) hit ⟨hl, hlen, hsum, hfinal⟩) ?_
  · rintro (it : Slice Std.Usize) ⟨(o : Slice Std.U64), t⟩ hrep ⟨-, -, -, hf⟩
    exact ⟨(o, t), (bind_of_eq (Library.vec_next_nil it hrep) _).trans rfl, hf⟩
  · rintro (it : Slice Std.Usize) x xs ⟨(o : Slice Std.U64), t⟩ hrep ⟨hl, hlen, hsum, hf⟩
    obtain ⟨it', hnext, hit'⟩ := Library.vec_next_cons it x xs hrep
    have hx : x.val < sizes.length := hl x (by simp)
    obtain ⟨old, back, hback, -, hbackv⟩ := Library.vec_index_mut o x (by rw [hlen]; exact hx)
    obtain ⟨sz, hsz, hszv⟩ := Library.slice_index sizes x hx
    have hsz64 : sz.val < 64 := hs sz (List.mem_of_getElem? hszv)
    obtain ⟨b, hb, hbv⟩ := u64_shl_one sz hsz64
    have hbs : blockSize sizes.val x.val = sz.val := blockSize_eq _ _ _ hszv
    simp only [List.map_cons, List.sum_cons, hbs] at hsum
    obtain ⟨t1, ht1, ht1v⟩ := u64_add t b (by rw [hbv]; omega)
    refine ⟨it', (back t, t1), ?_, hit', fun y hy ↦ hl y (by simp [hy]), ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hback _).trans ((bind_of_eq hsz _).trans
        ((bind_of_eq hb _).trans ((bind_of_eq ht1 _).trans rfl))))
    · show (back t : Slice Std.U64).val.length = _
      rw [hbackv, List.length_set]
      exact hlen
    · show t1.val + _ < _
      rw [ht1v, hbv]
      omega
    · show List.foldl _ ((back t : Slice Std.U64).val.map (·.val), t1.val) _ = final
      rw [← hf, List.map_cons, List.foldl_cons, hbackv, List.map_set, ht1v, hbv, hbs]

  · rintro ⟨o', t'⟩ ⟨hr, hpost⟩
    exact ⟨o', t', hr, hpost⟩

theorem sum_blocks (sizes : List Std.Usize) (L : List ℕ) (h : L.Perm (List.range sizes.length)) :
    (L.map fun x ↦ 2 ^ blockSize sizes x).sum = (sizes.map fun s ↦ 2 ^ s.val).sum := by
  rw [(h.map _).sum_eq]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < sizes.length := by simpa using h2
  simp [blockSize, hi]

/-- `stack_offsets`: the statement's `stackOffsets`. The Rust shifts `1u64` by each size (below
64) and adds the blocks up in a `u64` (the total is below `2^64`). -/
theorem stack_offsets_spec (sizes : Slice Std.Usize) (hs : ∀ s ∈ sizes.val, s.val < 64)
    (hsum : (sizes.val.map fun s ↦ 2 ^ s.val).sum < 2 ^ 64) :
    ∃ offsets total_log, multilinear.stack_offsets sizes = ok (offsets, total_log) ∧
      (offsets.val.map (·.val), total_log.val) = stackOffsets (sizes.val.map (·.val)) := by
  obtain ⟨order0, horder0, horder0v⟩ := Loops.vec_new Std.Usize
  obtain ⟨order, horder, horderv⟩ := stack_order sizes order0 horder0v
  obtain ⟨offsets0, hoffsets0, hoffsets0v⟩ := Library.from_elem core.U64.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u64 (Slice.len sizes)
  have hperm : (order.val.map (·.val)).Perm (List.range sizes.length) := by
    rw [horderv]
    exact List.mergeSort_perm _ _
  obtain ⟨offsets, total, hplace, hfinal⟩ := stack_place sizes hs _ order.val order offsets0 0#u64
    rfl (fun x hx ↦ by
      have : x.val ∈ List.range sizes.length := hperm.subset (List.mem_map_of_mem hx)
      simpa using this)
    (by show offsets0.val.length = _; rw [hoffsets0v]; simp [Slice.length])
    (by
      have := sum_blocks sizes.val _ hperm
      rw [List.map_map] at this
      simp only [Function.comp_def] at this
      rw [this]
      simpa using hsum) rfl
  obtain ⟨lg, hlg, hlgv⟩ := log2_ceil_spec total
  refine ⟨offsets, lg, ?_, ?_⟩
  · unfold multilinear.stack_offsets
    exact (bind_of_eq horder0 _).trans ((bind_of_eq (Library.slice_len sizes) _).trans
      ((bind_of_eq horder _).trans ((bind_of_eq (Library.slice_len sizes) _).trans
      ((bind_of_eq hoffsets0 _).trans ((bind_of_eq (Library.vec_into_iter order) _).trans
      ((bind_of_eq hplace _).trans ((bind_of_eq hlg _).trans rfl)))))))
  · rw [hlgv]
    have h1 := congrArg Prod.fst hfinal
    have h2 := congrArg Prod.snd hfinal
    simp only at h1 h2
    have hrep : (List.replicate (Slice.len sizes).val 0#u64).map (·.val) =
        List.replicate (sizes.val.map (·.val)).length 0 := by simp
    have hlen : sizes.length = (sizes.val.map (·.val)).length := by simp [Slice.length]
    rw [h1, h2, horderv, hoffsets0v, hrep, hlen]
    rfl

end VerifierProofs.Multilinear
