import VerifierProofs.FieldExtra.Loops
import Keccak256Proofs.Library
import Keccak256Proofs.Bind

/-!
# The Rust library models the verifier's helpers go through

Slices and vectors by index, their iterators, `zip`, `enumerate`, `rev`, `fold`, and
`map(..).collect()`, each as the equation or the invariant rule its callers use. A slice, a
vector and a slice iterator are all a list (`.val`); an iterator holds the items still to come.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace VerifierProofs.Library

/-- A computation that starts with a call that returns `v` returns what the rest returns at `v`. -/
theorem bind_exists {α β : Type} {x : RustM α} {v : α} (h : x = ok v) {k : α → RustM β}
    {P : β → Prop} (hk : ∃ e, k v = ok e ∧ P e) : ∃ e, (do let y ← x; k y) = ok e ∧ P e := by
  obtain ⟨e, he, hP⟩ := hk
  exact ⟨e, (Keccak256Proofs.bind_of_eq h k).trans he, hP⟩

/-- `rust_steps [h₁, …, hₙ]`: on a goal `∃ e, (do let x₁ ← m₁; …; let xₙ ← mₙ; k) = ok e ∧ P e`,
with `hᵢ : mᵢ = ok vᵢ`, leaves `∃ e, k = ok e ∧ P e` at the values `vᵢ`. -/
syntax "rust_steps" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rust_steps []) => `(tactic| skip)
  | `(tactic| rust_steps [$h]) => `(tactic| refine VerifierProofs.Library.bind_exists $h ?_)
  | `(tactic| rust_steps [$h, $hs,*]) =>
    `(tactic| (refine VerifierProofs.Library.bind_exists $h ?_; rust_steps [$hs,*]))

/-- `assert_eq!` on the lengths of two slices as long as each other. -/
theorem massert_len {T U : Type} (a : Slice T) (b : Slice U) (h : a.length = b.length) :
    massert (Slice.len a = Slice.len b) = ok () := by
  have : Slice.len a = Slice.len b := by scalar_tac
  simp [massert, this]

/-! ## Lengths, indices -/

theorem slice_len {T : Type} (s : Slice T) : core.slice.Slice.len s = ok s.len := rfl

theorem vec_len {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.len v = ok (Slice.len v) := rfl

theorem vec_deref {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl

theorem slice_iter {T : Type} (s : Slice T) :
    core.slice.Slice.iter s = ok (s : core.slice.iter.Iter T) := by
  exact Aeneas.Std.bind_ok _ _

theorem slice_into_iter {T : Type} (s : Slice T) :
    core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s =
      ok (s : core.slice.iter.Iter T) := by
  exact (Keccak256Proofs.bind_of_eq (slice_iter s) _).trans rfl

theorem vec_into_iter {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter v = ok v := rfl

/-- `s[i]` within the slice. -/
theorem slice_index {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ s.val[i.val]? = some x := by
  have hs : Slice.index_usize s i ⦃ x => s.val[i.val]? = some x ⦄ := by
    step*
    simp [x_post1]
  exact WP.spec_imp_exists hs

/-- `v[i]` within the vector. -/
theorem vec_index {T : Type} (v : Slice T) (i : Std.Usize) (h : i.val < v.length) :
    ∃ x, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) (v : alloc.vec.Vec T) i = ok x ∧
      v.val[i.val]? = some x := by
  obtain ⟨x, hx, hxv⟩ := slice_index v i h
  refine ⟨x, ?_, hxv⟩
  have hd : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref (v : alloc.vec.Vec T) = ok v := rfl
  have hlt : i.val < v.val.length := h
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index, hd, Aeneas.Std.bind_ok,
    core.Slice.Insts.CoreOpsIndexIndex.index, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index]
  simp [hlt, hx]

/-- `&mut v[i]` within the vector: the entry, and the vector with it replaced. -/
theorem vec_index_mut {T : Type} (v : Slice T) (i : Std.Usize) (h : i.val < v.length) :
    ∃ x back, alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) (v : alloc.vec.Vec T) i =
          ok (x, back) ∧
      v.val[i.val]? = some x ∧ ∀ y, (back y : Slice T).val = v.val.set i.val y := by
  have hs : Slice.index_mut_usize v i ⦃ r => v.val[i.val]? = some r.1 ∧ r.2 = v.set i ⦄ := by
    step*
    simp_all
  obtain ⟨⟨x, back⟩, hx, hxv, hback⟩ := WP.spec_imp_exists hs
  refine ⟨x, back, ?_, hxv, fun y ↦ by simp at hback; simp [hback]⟩
  exact (Keccak256Proofs.bind_of_eq (v := (v, fun s' : Slice T ↦ s')) rfl _).trans
    ((Keccak256Proofs.bind_of_eq hx _).trans rfl)

/-- `&s[b..]` within the slice. -/
theorem slice_index_from {T : Type} (s : Slice T) (b : Std.Usize) (h : b.val ≤ s.length) :
    ∃ r : Slice T, core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { start := b } = ok r ∧ r.val = s.val.drop b.val := by
  have hb : b.val ≤ s.val.length := h
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]
  simp only [Aeneas.Std.bind_ok, UScalar.le_equiv, Slice.len_val, Slice.length, hb, ↓reduceIte,
    le_refl, and_self]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-! ## Iterators -/

/-- A slice's iterator gives its next item. -/
theorem iter_next_cons {T : Type} (s : Slice T) (x : T) (xs : List T) (hs : s.val = x :: xs) :
    ∃ s' : Slice T, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (s : core.slice.iter.Iter T) = ok (some x, s') ∧ s'.val = xs := by
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    simp [hs] at this
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hs]
  exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

/-- A slice's iterator, once every item is taken, gives none. -/
theorem iter_next_nil {T : Type} (s : Slice T) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      (s : core.slice.iter.Iter T) = ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, h0]
  rfl

/-- A vector's iterator gives its next item. -/
theorem vec_next_cons {T : Type} (s : Slice T) (x : T) (xs : List T) (hs : s.val = x :: xs) :
    ∃ s' : Slice T, alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        (s : alloc.vec.into_iter.IntoIter T) = ok (some x, s') ∧ s'.val = xs :=
  iter_next_cons s x xs hs

/-- A vector's iterator, once every item is taken, gives none. -/
theorem vec_next_nil {T : Type} (s : Slice T) (hs : s.val = []) :
    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (s : alloc.vec.into_iter.IntoIter T) = ok (none, s) :=
  iter_next_nil s hs

/-- A slice's iterator gives its last item from the back. -/
theorem iter_next_back_snoc {T : Type} (s : Slice T) (xs : List T) (x : T)
    (hs : s.val = xs ++ [x]) :
    ∃ s' : Slice T,
      core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
        (s : core.slice.iter.Iter T) = ok (some x, s') ∧ s'.val = xs := by
  have hlen : (Slice.len s).val = xs.length + 1 := by simp [hs]
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    rw [h] at hlen
    simp at hlen
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.Usize, Slice.len s - 1#usize = ok i ∧ i.val = xs.length := by
    have : Slice.len s - 1#usize ⦃ i => i.val = xs.length ⦄ := by
      step*
    obtain ⟨i, hi, hiv⟩ := WP.spec_imp_exists this
    exact ⟨i, hi, hiv⟩
  have hlt : i.val < s.val.length := by rw [hiv, hs]; simp
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back,
    rust_primitives.sequence.seq_len, Aeneas.Std.bind_ok, hne, ↓reduceIte, hi,
    rust_primitives.sequence.seq_remove, hlt, ↓reduceDIte]
  have hx : s.val.get ⟨i.val, hlt⟩ = x := by simp [hs, hiv]
  refine ⟨Slice.from (List.take i.val s.val ++ List.drop (i.val + 1) s.val)
    (by have := s.property; simp only [List.length_append, List.length_take, List.length_drop]
        omega), ?_, ?_⟩
  · rw [← hx]
    rfl
  · rw [Keccak256Proofs.slice_from_val, hs, hiv]
    simp

/-- A slice's iterator with nothing left gives none from the back. -/
theorem iter_next_back_nil {T : Type} (s : Slice T) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      (s : core.slice.iter.Iter T) = ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back,
    rust_primitives.sequence.seq_len, h0]
  rfl

/-- Two slices' iterators zipped give the next pair. -/
theorem zip_next_cons {T U : Type} (a : Slice T) (b : Slice U) (x : T) (xs : List T) (y : U)
    (ys : List U) (ha : a.val = x :: xs) (hb : b.val = y :: ys) :
    ∃ (a' : Slice T) (b' : Slice U),
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U)
        { it1 := a, it2 := b } = ok (some (x, y), { it1 := a', it2 := b' }) ∧
      a'.val = xs ∧ b'.val = ys := by
  obtain ⟨a', ha', ha'v⟩ := iter_next_cons a x xs ha
  obtain ⟨b', hb', hb'v⟩ := iter_next_cons b y ys hb
  refine ⟨a', b', ?_, ha'v, hb'v⟩
  exact (Keccak256Proofs.bind_of_eq ha' _).trans ((Keccak256Proofs.bind_of_eq hb' _).trans rfl)

/-- Two slices' iterators zipped give none once the first is spent. -/
theorem zip_next_nil {T U : Type} (a : Slice T) (b : Slice U) (ha : a.val = []) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U)
      { it1 := a, it2 := b } = ok (none, { it1 := a, it2 := b }) :=
  (Keccak256Proofs.bind_of_eq (iter_next_nil a ha) _).trans rfl

/-- `a.iter().zip(b)` of two slices. -/
theorem zip_slices {T U : Type} (a : Slice T) (b : Slice U) :
    core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U)
      (a : core.slice.iter.Iter T) b = ok { it1 := a, it2 := b } :=
  (Keccak256Proofs.bind_of_eq (slice_into_iter b) _).trans rfl

/-- The loop rule for two zipped slices of one length: `rep` of `Loops.list_loop`. -/
def zipRep {T U : Type}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter U))
    (l : List (T × U)) : Prop :=
  (it.it1 : Slice T).val = l.map Prod.fst ∧ (it.it2 : Slice U).val = l.map Prod.snd

theorem zipRep_init {T U : Type} (a : Slice T) (b : Slice U) (h : a.length = b.length) :
    zipRep { it1 := a, it2 := b } (a.val.zip b.val) := by
  have h' : a.val.length = b.val.length := h
  exact ⟨by rw [List.map_fst_zip (by omega)], by rw [List.map_snd_zip (by omega)]⟩

theorem zipRep_nil {T U : Type}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter U))
    (h : zipRep it []) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U) it = ok (none, it) :=
  zip_next_nil it.it1 it.it2 h.1

theorem zipRep_cons {T U : Type}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.slice.iter.Iter U))
    (x : T × U) (xs : List (T × U)) (h : zipRep it (x :: xs)) :
    ∃ it', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U) it =
          ok (some x, it') ∧ zipRep it' xs := by
  obtain ⟨a', b', hnext, ha, hb⟩ := zip_next_cons it.it1 it.it2 x.1 (xs.map Prod.fst) x.2
    (xs.map Prod.snd) h.1 h.2
  exact ⟨_, hnext, ha, hb⟩

/-! ## Folds and `collect` -/

/-- A fold over an iterator that holds the items the list `l` describes (`rep it l`, an item `x`
described by `a` when `R a x`), by a closure that keeps `inv` and itself: it returns a value
satisfying `inv []`. -/
theorem fold_list {I T A B F : Type} (inst : core.iter.traits.iterator.Iterator I T)
    (finst : core.ops.function.FnMut F (B × T) B) (f : F) (rep : I → List A → Prop)
    (R : A → T → Prop)
    (hnil : ∀ it, rep it [] → ∃ it', inst.next it = ok (none, it'))
    (hcons : ∀ it a rest, rep it (a :: rest) →
      ∃ x it', inst.next it = ok (some x, it') ∧ R a x ∧ rep it' rest)
    (inv : List A → B → Prop)
    (hstep : ∀ a x rest acc, R a x → inv (a :: rest) acc →
      ∃ acc', finst.call_mut f (acc, x) = ok (acc', f) ∧ inv rest acc')
    (l : List A) (it : I) (init : B) (hrep : rep it l) (hinv : inv l init) :
    ∃ r, core.iter.traits.iterator.Iterator.fold.default inst finst it init f = ok r ∧
      inv [] r := by
  unfold core.iter.traits.iterator.Iterator.fold.default core.iter.traits.iterator.iter_fold
    core.iter.traits.iterator.iter_fold_loop
  refine Loops.list_loop (β := F × B) _ rep (fun l acc ↦ acc.1 = f ∧ inv l acc.2) _ ?_ ?_ l it
    (f, init) hrep ⟨rfl, hinv⟩
  · rintro it ⟨f', acc⟩ hrep ⟨rfl, hinv⟩
    obtain ⟨it', hnext⟩ := hnil it hrep
    exact ⟨acc, (Keccak256Proofs.bind_of_eq hnext _).trans rfl, hinv⟩
  · rintro it a rest ⟨f', acc⟩ hrep ⟨rfl, hinv⟩
    obtain ⟨x, it', hnext, hR, hrep'⟩ := hcons it a rest hrep
    obtain ⟨acc', hcall, hinv'⟩ := hstep a x rest acc hR hinv
    exact ⟨it', (f', acc'), (Keccak256Proofs.bind_of_eq hnext _).trans
      ((Keccak256Proofs.bind_of_eq hcall _).trans rfl), hrep', rfl, hinv'⟩

/-- `iter.map(f).collect::<Vec<_>>()` over an iterator that holds the items `l` describes, by a
closure that keeps itself and relates each item to its image by `P`: a vector of images, item by
item. -/
theorem collect_map {I T A O F : Type} (inst : core.iter.traits.iterator.Iterator I T)
    (finst : core.ops.function.FnMut F T O) (f : F) (rep : I → List A → Prop)
    (R : A → T → Prop)
    (hnil : ∀ it, rep it [] → ∃ it', inst.next it = ok (none, it'))
    (hcons : ∀ it a rest, rep it (a :: rest) →
      ∃ x it', inst.next it = ok (some x, it') ∧ R a x ∧ rep it' rest)
    (P : A → O → Prop) (l : List A) (it : I) (hrep : rep it l)
    (hf : ∀ a ∈ l, ∀ x, R a x → ∃ y, finst.call_mut f x = ok (y, f) ∧ P a y)
    (hlen : l.length ≤ Usize.max) :
    ∃ r : Slice O, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator inst finst)
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator O)
        { iter := it, f := f } = ok (r : alloc.vec.Vec O) ∧ List.Forall₂ P l r.val := by
  have loop : ∀ (l : List A) (it : I) (acc : Slice O), rep it l →
      (∀ a ∈ l, ∀ x, R a x → ∃ y, finst.call_mut f x = ok (y, f) ∧ P a y) →
      acc.length + l.length ≤ Usize.max →
      ∃ r : Slice O, alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator inst finst)
          { iter := it, f := f } (acc : alloc.vec.Vec O) = ok (r : alloc.vec.Vec O) ∧
        ∃ ys, r.val = acc.val ++ ys ∧ List.Forall₂ P l ys := by
    intro l
    induction l with
    | nil =>
      intro it acc hrep _ _
      obtain ⟨it', hnext⟩ := hnil it hrep
      refine ⟨acc, ?_, [], by simp, .nil⟩
      refine (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_def
        _ _ _).trans ?_
      exact (Keccak256Proofs.bind_of_eq (v := (none, { iter := it', f := f }))
        ((Keccak256Proofs.bind_of_eq hnext _).trans rfl) _).trans rfl
    | cons a rest ih =>
      intro it acc hrep hf hlen
      obtain ⟨x, it', hnext, hR, hrep'⟩ := hcons it a rest hrep
      obtain ⟨y, hcall, hy⟩ := hf a (by simp) x hR
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc y (by
        simp only [List.length_cons] at hlen; omega)
      obtain ⟨r, hr, ys, hys, hall⟩ := ih it' acc' hrep' (fun z hz ↦ hf z (by simp [hz])) (by
        have : acc'.length = acc.length + 1 := by simp [Slice.length, hacc']
        simp only [List.length_cons] at hlen; omega)
      refine ⟨r, ?_, y :: ys, by rw [hys, hacc']; simp, .cons hy hall⟩
      refine (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_def
        _ _ _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (v := (some y, { iter := it', f := f }))
        ((Keccak256Proofs.bind_of_eq hnext _).trans
          ((Keccak256Proofs.bind_of_eq hcall _).trans rfl)) _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hpush _).trans hr
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new O
  obtain ⟨r, hr, ys, hys, hall⟩ := loop l it v0 hrep hf (by simp [Slice.length, hv0v, hlen])
  refine ⟨r, ?_, by simpa [hys, hv0v] using hall⟩
  exact (Keccak256Proofs.bind_of_eq hv0 _).trans
    ((Keccak256Proofs.bind_of_eq (v := ({ iter := it, f := f } :
      core.iter.adapters.map.Map I F)) rfl _).trans hr)

/-- Images related item by item to a function of the items are its `map`. -/
theorem forall₂_map {A O B : Type} (g : A → B) (h : O → B) :
    ∀ (l : List A) (ys : List O), List.Forall₂ (fun a y ↦ h y = g a) l ys → ys.map h = l.map g
  | [], _, .nil => rfl
  | _ :: _, _, .cons hy hall => by rw [List.map_cons, List.map_cons, hy, forall₂_map g h _ _ hall]

/-! ## What an iterator holds -/

/-- A slice's iterator holds its items. -/
def sliceRep {T : Type} (it : core.slice.iter.Iter T) (l : List T) : Prop := (it : Slice T).val = l

theorem sliceRep_nil {T : Type} (it : core.slice.iter.Iter T) (h : sliceRep it []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it = ok (none, it) :=
  iter_next_nil it h

theorem sliceRep_cons {T : Type} (it : core.slice.iter.Iter T) (x : T) (xs : List T)
    (h : sliceRep it (x :: xs)) :
    ∃ it', core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
        ok (some x, it') ∧ sliceRep it' xs :=
  iter_next_cons it x xs h

/-- A slice's iterator, reversed, holds its items from the last. -/
def revRep {T : Type} (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter T)) (l : List T) :
    Prop := (it.iter : Slice T).val.reverse = l

theorem revRep_nil {T : Type} (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter T))
    (h : revRep it []) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T) it =
        ok (none, it) :=
  (Keccak256Proofs.bind_of_eq (iter_next_back_nil it.iter (by simpa [revRep] using h)) _).trans rfl

theorem revRep_cons {T : Type} (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter T)) (x : T)
    (xs : List T) (h : revRep it (x :: xs)) :
    ∃ it', core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T) it =
          ok (some x, it') ∧ revRep it' xs := by
  obtain ⟨s', hnext, hs'⟩ := iter_next_back_snoc it.iter xs.reverse x (by
    have : (it.iter : Slice T).val.reverse = x :: xs := h
    rw [← List.reverse_reverse (it.iter : Slice T).val, this, List.reverse_cons])
  exact ⟨{ iter := s' }, (Keccak256Proofs.bind_of_eq hnext _).trans rfl, by simp [revRep, hs']⟩

/-- A slice's iterator, enumerated, holds its items with their indices, which fit a `usize`. -/
def enumRep {T : Type} (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T))
    (l : List (T × ℕ)) : Prop :=
  (it.iter : Slice T).val.zipIdx it.count.val = l ∧
    it.count.val + (it.iter : Slice T).val.length ≤ Usize.max

theorem enumRep_nil {T : Type}
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) (h : enumRep it []) :
    (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)).next it =
        ok (none, it) :=
  (Keccak256Proofs.bind_of_eq (iter_next_nil it.iter (by simpa [enumRep] using h.1)) _).trans rfl

theorem enumRep_cons {T : Type}
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) (a : T × ℕ)
    (rest : List (T × ℕ)) (h : enumRep it (a :: rest)) :
    ∃ x it', (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)).next it =
          ok (some x, it') ∧ (x.2 = a.1 ∧ x.1.val = a.2) ∧ enumRep it' rest := by
  obtain ⟨hzip, hbound⟩ := h
  obtain ⟨y, tl, hval⟩ : ∃ y tl, (it.iter : Slice T).val = y :: tl := by
    cases hv : (it.iter : Slice T).val with
    | nil => rw [hv] at hzip; simp at hzip
    | cons y tl => exact ⟨y, tl, rfl⟩
  rw [hval, List.zipIdx_cons, List.cons.injEq] at hzip
  obtain ⟨rfl, hrest⟩ := hzip
  obtain ⟨s', hnext, hs'⟩ := iter_next_cons it.iter y tl hval
  rw [hval, List.length_cons] at hbound
  obtain ⟨c', hc', hc'v⟩ : ∃ c' : Std.Usize, it.count + 1#usize = ok c' ∧
      c'.val = it.count.val + 1 := by
    have : it.count + 1#usize ⦃ c' => c'.val = it.count.val + 1 ⦄ := by
      step*
    exact WP.spec_imp_exists this
  refine ⟨(it.count, y), { iter := s', count := c' }, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hc' _).trans rfl)
  · show (s' : Slice T).val.zipIdx c'.val = rest
    rw [hs', hc'v, hrest]
  · show c'.val + (s' : Slice T).val.length ≤ Usize.max
    rw [hs', hc'v]
    omega

/-- A range holds the indices from its start to its end. -/
def rangeRep (it : core.ops.range.Range Std.Usize) (l : List ℕ) : Prop :=
  List.range' it.start.val (it.«end».val - it.start.val) = l

theorem rangeRep_nil (it : core.ops.range.Range Std.Usize) (h : rangeRep it []) :
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator
      core.Usize.Insts.CoreIterRangeStep).next it = ok (none, it) := by
  have : it.«end».val ≤ it.start.val := by
    have h' : List.range' it.start.val (it.«end».val - it.start.val) = [] := h
    simp only [List.range'_eq_nil_iff] at h'
    omega
  exact Keccak256Proofs.range_next_ge it.start it.«end» this

theorem rangeRep_cons (it : core.ops.range.Range Std.Usize) (a : ℕ) (rest : List ℕ)
    (h : rangeRep it (a :: rest)) :
    ∃ x it', (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator
        core.Usize.Insts.CoreIterRangeStep).next it = ok (some x, it') ∧ x.val = a ∧
      rangeRep it' rest := by
  have h' : List.range' it.start.val (it.«end».val - it.start.val) = a :: rest := h
  have hlt : it.start.val < it.«end».val := by
    by_contra hge
    rw [show it.«end».val - it.start.val = 0 by omega] at h'
    simp at h'
  rw [show it.«end».val - it.start.val = (it.«end».val - (it.start.val + 1)) + 1 by omega,
    List.range'_succ, List.cons.injEq] at h'
  obtain ⟨s, hs, hnext⟩ := Keccak256Proofs.range_next_lt it.start it.«end» hlt
  exact ⟨it.start, { start := s, «end» := it.«end» }, hnext, h'.1, by
    show List.range' s.val (it.«end».val - s.val) = rest
    rw [hs]; exact h'.2⟩

/-! ## Vectors made by cloning -/

theorem mapM_clone {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (l : List T) : List.mapM inst.clone l = ok l :=
  Keccak256Proofs.mapM_ok_id _ hc l

theorem seq_extend {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (v s : Slice T) (h : v.length + s.length ≤ Usize.max) :
    ∃ r : Slice T, rust_primitives.sequence.seq_extend inst v s = ok r ∧
      r.val = v.val ++ s.val := by
  have hl : (v.val ++ s.val).length ≤ Usize.max := by simpa using h
  have h' : v.val.length + s.val.length ≤ Usize.max := h
  refine ⟨Slice.from (v.val ++ s.val) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [rust_primitives.sequence.seq_extend]
  split
  · rename_i cloned heq
    rw [mapM_clone inst hc, RustM.match.ok] at heq
    cases heq
    simp only [List.length_append, h', ↓reduceDIte]
    rfl
  · rename_i heq; rw [mapM_clone inst hc, RustM.match.ok] at heq; cases heq
  · rename_i heq; rw [mapM_clone inst hc, RustM.match.ok] at heq; cases heq

/-- `v.extend_from_slice(s)`, for a `Clone` that returns its argument. -/
theorem extend_from_slice {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (v s : Slice T) (h : v.length + s.length ≤ Usize.max) :
    ∃ r : Slice T, alloc.vec.Vec.extend_from_slice inst (v : alloc.vec.Vec T) s =
        ok (r : alloc.vec.Vec T) ∧ r.val = v.val ++ s.val := by
  obtain ⟨r, hr, hrv⟩ := seq_extend inst hc v s h
  exact ⟨r, (Keccak256Proofs.bind_of_eq hr _).trans rfl, hrv⟩

/-- `s.to_vec()`, for a `Clone` that returns its argument. -/
theorem to_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (s : Slice T) :
    ∃ r : Slice T, alloc.slice.Slice.to_vec inst s = ok (r : alloc.vec.Vec T) ∧ r.val = s.val := by
  obtain ⟨r, hr, hrv⟩ := seq_extend inst hc (Slice.new T) s (by
    have := s.property
    simp [Slice.length] at this ⊢)
  refine ⟨r, ?_, by simpa using hrv⟩
  exact (Keccak256Proofs.bind_of_eq (v := Slice.new T) rfl _).trans
    ((Keccak256Proofs.bind_of_eq hr _).trans rfl)

/-- `vec![x; n]`, for a `Clone` that returns its argument. -/
theorem from_elem {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (x : T) (n : Std.Usize) :
    ∃ r : Slice T, alloc.vec.from_elem inst x n = ok (r : alloc.vec.Vec T) ∧
      r.val = List.replicate n.val x := by
  have hl : (List.replicate n.val x).length ≤ Usize.max := by
    have := n.hBounds
    simp only [List.length_replicate]
    scalar_tac
  refine ⟨Slice.from (List.replicate n.val x) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create]
  by_cases h0 : n.val = 0
  · simp only [h0, ↓reduceIte]
    exact (Aeneas.Std.bind_ok _ _).trans (congrArg ok (Slice.ext _ _ (by simp)))
  · simp only [h0, ↓reduceIte]
    split
    · rename_i cloned heq
      rw [mapM_clone inst hc, RustM.match.ok] at heq
      cases heq
      have h1 : (List.replicate (n.val - 1) x ++ [x]) = List.replicate n.val x := by
        rw [← List.replicate_succ', show n.val - 1 + 1 = n.val by omega]
      have h2 : (List.replicate (n.val - 1) x ++ [x]).length ≤ Usize.max := h1 ▸ hl
      simp only [h2, ↓reduceDIte]
      exact (Aeneas.Std.bind_ok _ _).trans (congrArg ok (Slice.ext _ _ (by simp [h1])))
    · rename_i heq; rw [mapM_clone inst hc, RustM.match.ok] at heq; cases heq
    · rename_i heq; rw [mapM_clone inst hc, RustM.match.ok] at heq; cases heq

/-- `v.truncate(n)`: the first `n` entries. -/
theorem vec_truncate {T : Type} (v : Slice T) (n : Std.Usize) :
    ∃ r : Slice T, alloc.vec.Vec.truncate (v : alloc.vec.Vec T) n = ok (r : alloc.vec.Vec T) ∧
      r.val = v.val.take n.val := by
  unfold alloc.vec.Vec.truncate
  simp only [rust_primitives.sequence.seq_len, Aeneas.Std.bind_ok]
  by_cases h : n < Slice.len v
  · have hn : n.val < v.val.length := by simpa using h
    have hd : n.val ≤ (Slice.len v).val ∧ (Slice.len v).val ≤ v.length := by
      simp [Slice.length]; omega
    simp only [h, ↓reduceIte, rust_primitives.sequence.seq_drain, hd, and_self, ↓reduceDIte,
      Aeneas.Std.bind_ok]
    exact ⟨_, rfl, by simp⟩
  · have hn : v.val.length ≤ n.val := by simpa using h
    simp only [h, ↓reduceIte]
    exact ⟨v, rfl, (List.take_of_length_le hn).symm⟩

/-! ## A list rewritten in place, entry by entry

`for i in 0..n { v[i] = … }` leaves, after `i` turns, the first `i` entries of the result `A`
and the entries of the original `O` from `i` on. -/

theorem set_take_drop {α : Type} (A O : List α) (i : ℕ) (a : α) (ha : A[i]? = some a)
    (hi : i < O.length) : (A.take i ++ O.drop i).set i a = A.take (i + 1) ++ O.drop (i + 1) := by
  have hA : i < A.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at ha
    cases ha
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_take, Nat.min_eq_left hA.le, Nat.sub_self]
  rw [List.drop_eq_getElem_cons hi, List.set_cons_zero, List.take_add_one, ha]
  simp

theorem getElem?_take_drop {α : Type} (A O : List α) (i j : ℕ) (hA : i ≤ A.length)
    (hij : i ≤ j) : (A.take i ++ O.drop i)[j]? = O[j]? := by
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
  simp only [List.length_take, Nat.min_eq_left hA]
  congr 1
  omega

/-- `1usize << i`, when `2^i` fits a `usize`. -/
theorem usize_shl_one (i : Std.Usize) (h : 2 ^ i.val ≤ Usize.max) :
    ∃ z : Std.Usize, 1#usize <<< i = ok z ∧ z.val = 2 ^ i.val := by
  have hi : i.val < UScalarTy.Usize.numBits := by
    by_contra hge
    have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) (by omega)
    scalar_tac
  have : 1#usize <<< i ⦃ z => z.val = 2 ^ i.val ⦄ := by
    step*
    rw [z_post, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    scalar_tac
  exact WP.spec_imp_exists this

end VerifierProofs.Library
