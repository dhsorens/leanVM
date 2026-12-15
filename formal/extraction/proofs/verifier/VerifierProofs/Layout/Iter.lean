import VerifierProofs.Layout.Flush

/-!
# Iterators over arrays, chained and mapped

The flushes build some tuples with iterators: an array's `into_iter`, `chain`, `map`, `collect`
and `Form::sum`. `Yields inst it l` says the iterator `it` gives the items `l` in order and then
ends, which each adapter carries along.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep)
open VerifierProofs.Library

/-- **The iterator gives the items of the list, in order, and then ends.** -/
inductive Yields {I T : Type} (inst : core.iter.traits.iterator.Iterator I T) : I → List T → Prop
  | nil {it it' : I} : inst.next it = ok (none, it') → Yields inst it []
  | cons {it it' : I} {x : T} {rest : List T} :
    inst.next it = ok (some x, it') → Yields inst it' rest → Yields inst it (x :: rest)

/-- An array's `into_iter`, from the items left. -/
theorem yields_seq {T : Type} (N : Std.Usize) : ∀ (l : List T) (s : core.array.iter.IntoIter T N),
    (s : Slice T).val = l →
      Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) s l
  | [], s, hs => by
    refine .nil (it' := s) ?_
    have hlen : Slice.len (s : Slice T) = 0#usize := by
      refine (UScalar.eq_equiv _ _).2 ?_
      simp [hs]
    show core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s = _
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    refine (bind_of_eq (v := Slice.len (s : Slice T)) rfl _).trans ?_
    simp only [hlen, ↓reduceIte]
  | x :: rest, s, hs => by
    have hne : Slice.len (s : Slice T) ≠ 0#usize := by
      intro h
      have := congrArg UScalar.val h
      simp [hs] at this
    have hpos : (0#usize : Std.Usize).val < (s : Slice T).val.length := by simp [hs]
    have hbound : ((s : Slice T).val.take (0#usize : Std.Usize).val ++
        (s : Slice T).val.drop ((0#usize : Std.Usize).val + 1)).length ≤ Usize.max := by
      have := (s : Slice T).property
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    refine .cons (it' := Slice.from _ hbound) ?_ (yields_seq N rest _ (by
      rw [Keccak256Proofs.slice_from_val]
      simp [hs]))
    show core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s = _
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    refine (bind_of_eq (v := Slice.len (s : Slice T)) rfl _).trans ?_
    simp only [hne, ↓reduceIte]
    have hrem : rust_primitives.sequence.seq_remove s 0#usize =
        ok ((s : Slice T).val.get ⟨(0#usize : Std.Usize).val, hpos⟩, Slice.from _ hbound) := by
      simp only [rust_primitives.sequence.seq_remove, hpos, ↓reduceDIte]
      rfl
    refine (bind_of_eq hrem _).trans ?_
    have hx : (s : Slice T).val.get ⟨(0#usize : Std.Usize).val, hpos⟩ = x := by simp [hs]
    rw [hx]
    rfl

/-- **An array's `into_iter`** gives the array's items. -/
theorem yields_array {T : Type} {N : Std.Usize} (a : Array T N) :
    ∃ it, core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = ok it ∧
      Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) it a.val :=
  ⟨a.to_slice, (bind_of_eq (v := a.to_slice) rfl _).trans rfl, yields_seq N _ _ (by simp)⟩

/-- A chain whose first iterator has ended gives the second's items. -/
theorem yields_chain_none {A B T : Type} (instA : core.iter.traits.iterator.Iterator A T)
    (instB : core.iter.traits.iterator.Iterator B T) {b : B} {lb : List T}
    (hb : Yields instB b lb) :
    Yields (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator instA instB)
      { a := none, b := b } lb := by
  induction hb with
  | nil hnext => exact .nil ((bind_of_eq hnext _).trans rfl)
  | cons hnext _ ih => exact .cons ((bind_of_eq hnext _).trans rfl) ih

/-- **A chain** gives the first iterator's items, then the second's. -/
theorem yields_chain {A B T : Type} (instA : core.iter.traits.iterator.Iterator A T)
    (instB : core.iter.traits.iterator.Iterator B T) {a : A} {la : List T} {b : B} {lb : List T}
    (ha : Yields instA a la) (hb : Yields instB b lb) :
    Yields (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator instA instB)
      { a := some a, b := b } (la ++ lb) := by
  induction ha with
  | nil hnext =>
    cases hb with
    | nil hnextb => exact .nil ((bind_of_eq hnext _).trans ((bind_of_eq hnextb _).trans rfl))
    | cons hnextb hrest =>
      exact .cons ((bind_of_eq hnext _).trans ((bind_of_eq hnextb _).trans rfl))
        (yields_chain_none instA instB hrest)
  | cons hnext _ ih => exact .cons ((bind_of_eq hnext _).trans rfl) ih

/-- **`a.chain(other)`**: the items of `a`, then those of `other`. -/
theorem chain_spec {A U B T : Type} (instA : core.iter.traits.iterator.Iterator A T)
    (into : core.iter.traits.collect.IntoIterator U T B) {a : A} {la : List T} {other : U}
    {b : B} {lb : List T} (ha : Yields instA a la) (hinto : into.into_iter other = ok b)
    (hb : Yields into.iteratorIteratorInst b lb) :
    ∃ c, core.iter.traits.iterator.Iterator.chain.default instA into a other = ok c ∧
      Yields (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator instA
        into.iteratorIteratorInst) c (la ++ lb) :=
  ⟨{ a := some a, b := b }, (bind_of_eq hinto _).trans rfl, yields_chain _ _ ha hb⟩

/-- **`it.map(f)`**, for a closure that keeps itself: the images of the items. -/
theorem yields_map {I T O F : Type} (inst : core.iter.traits.iterator.Iterator I T)
    (finst : core.ops.function.FnMut F T O) (f : F) (P : T → O → Prop) {it : I} {l : List T}
    (h : Yields inst it l) (hf : ∀ x ∈ l, ∃ y, finst.call_mut f x = ok (y, f) ∧ P x y) :
    ∃ ys, Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator inst finst)
        { iter := it, f := f } ys ∧ List.Forall₂ P l ys := by
  induction h with
  | nil hnext => exact ⟨[], .nil ((bind_of_eq hnext _).trans rfl), .nil⟩
  | @cons it it' x rest hnext _ ih =>
    obtain ⟨y, hy, hP⟩ := hf x List.mem_cons_self
    obtain ⟨ys, hys, hall⟩ := ih fun z hz ↦ hf z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons ((bind_of_eq hnext _).trans ((bind_of_eq hy _).trans rfl)) hys,
      .cons hP hall⟩

/-- **`it.collect::<Vec<_>>()`**: the items. -/
theorem collect_spec {I T : Type} (inst : core.iter.traits.iterator.Iterator I T) {it : I}
    {l : List T} (h : Yields inst it l) (hlen : l.length ≤ Usize.max) :
    ∃ v : alloc.vec.Vec T, core.iter.traits.iterator.Iterator.collect.default inst
        (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator T) it = ok v ∧ v.val = l := by
  have loop : ∀ (acc : alloc.vec.Vec T), acc.val.length + l.length ≤ Usize.max →
      ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop
        inst it acc = ok r ∧ r.val = acc.val ++ l := by
    induction h with
    | nil hnext =>
      intro acc _
      refine ⟨acc, ?_, by simp⟩
      refine (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_def
        _ _ _).trans ?_
      exact (bind_of_eq hnext _).trans rfl
    | @cons it it' x rest hnext _ ih =>
      intro acc hacc
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc x (by
        show acc.val.length < _
        simp only [List.length_cons] at hacc
        omega)
      obtain ⟨r, hr, hrv⟩ := ih (by simp only [List.length_cons] at hlen; omega) acc' (by
        rw [hacc']
        simp only [List.length_append, List.length_cons, List.length_nil] at hacc ⊢
        omega)
      refine ⟨r, ?_, by rw [hrv, hacc']; simp⟩
      refine (alloc.vec.Vec.Insts.CoreIterTraitsCollectFromIterator.from_iter_loop.eq_def
        _ _ _).trans ?_
      exact (bind_of_eq hnext _).trans ((bind_of_eq hpush _).trans hr)
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new T
  obtain ⟨r, hr, hrv⟩ := loop v0 (by rw [hv0v]; simpa using hlen)
  exact ⟨r, (bind_of_eq hv0 _).trans ((bind_of_eq (v := it) rfl _).trans hr),
    by rw [hrv, hv0v]; rfl⟩

/-- **`Form::sum`** of an iterator's forms: the statement's `Form.sum`. -/
theorem form_sum_spec {width : ℕ} {T0 I : Type}
    (into : core.iter.traits.collect.IntoIterator T0 layout.Form I) (forms : T0) {it : I}
    {l : List layout.Form} {L : List Form} (hinto : into.into_iter forms = ok it)
    (hy : Yields into.iteratorIteratorInst it l) (hrep : List.Forall₂ (FormRep width) l L) :
    ∃ f, layout.Form.sum into forms = ok f ∧ FormRep width f (Form.sum L) := by
  obtain ⟨z, hz, hzr⟩ := default_rep width
  have loop : ∀ (acc : layout.Form) (Acc : Form), FormRep width acc Acc →
      ∃ r, core.iter.traits.iterator.Iterator.fold.default into.iteratorIteratorInst
          (layout.Form.sum.closure.Insts.CoreOpsFunctionFnMutPairFormFormForm into) it acc () =
            ok r ∧ FormRep width r (L.foldl Form.add Acc) := by
    clear hinto
    unfold core.iter.traits.iterator.Iterator.fold.default core.iter.traits.iterator.iter_fold
      core.iter.traits.iterator.iter_fold_loop
    induction hy generalizing L with
    | nil hnext =>
      intro acc Acc hacc
      cases hrep
      exact ⟨acc, Keccak256Proofs.Permutation.loop_done _ _ _
        ((bind_of_eq hnext _).trans rfl), hacc⟩
    | @cons it it' x rest hnext _ ih =>
      intro acc Acc hacc
      cases hrep with
      | cons hx hrest =>
        obtain ⟨acc', hadd, haccr'⟩ := add_rep hacc hx
        obtain ⟨r, hr, hrr⟩ := ih hrest acc' _ haccr'
        refine ⟨r, ?_, hrr⟩
        refine (Keccak256Proofs.Permutation.loop_cont _ _ (it', (), acc') ?_).trans hr
        exact (bind_of_eq hnext _).trans ((bind_of_eq (v := (acc', ()))
          ((bind_of_eq hadd _).trans rfl) _).trans rfl)
  obtain ⟨r, hr, hrr⟩ := loop z {} hzr
  exact ⟨r, (bind_of_eq hinto _).trans ((bind_of_eq hz _).trans hr), hrr⟩

end VerifierProofs.Layout
