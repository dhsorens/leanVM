import PcsProofs.Run
import VerifierProofs.Transcript

/-!
# The library models the prover's transcript calls

`Vec::extend` over an array and over a shared array, the loops of the iterators the transcript
walks, and a loop's unfolding as an equation of Rust programs.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open Keccak256Proofs (bytes)

namespace PcsProofs.Transcript.Library

/-- The loop of `Vec::extend` over a slice's iterator pushes the slice's elements. -/
theorem extend_loop_iter {T : Type} : ∀ (l : List T) (it : core.slice.iter.Iter T)
    (v : alloc.vec.Vec T), it.val = l → v.val.length + l.length ≤ Usize.max →
    ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it v = ok r ∧
      r.val = v.val ++ l := by
  intro l
  induction l with
  | nil =>
    intro it v hl _
    refine ⟨v, ?_, by simp⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop,
      VerifierProofs.Transcript.Duplex.iter_next_nil it hl]
    exact Aeneas.Std.bind_ok _ _
  | cons x l ih =>
    intro it v hl hfit
    simp only [List.length_cons] at hfit
    obtain ⟨it', hnext, hl'⟩ := VerifierProofs.Transcript.Duplex.iter_next_cons it x l hl
    obtain ⟨v1, hpush, hv1⟩ := VerifierProofs.Transcript.Reads.vec_push_eq v x (by omega)
    obtain ⟨r, hr, hrv⟩ := ih it' v1 hl' (by rw [hv1]; simp; omega)
    refine ⟨r, ?_, by rw [hrv, hv1]; simp⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop, hnext]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    show (do
      let self1 ← alloc.vec.Vec.push v x
      alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop _ it' self1) = _
    rw [hpush]
    exact (Aeneas.Std.bind_ok _ _).trans hr

/-- The loop of `Vec::extend` over an array's iterator pushes the array's elements. -/
theorem extend_loop_into_iter {T : Type} {N : Std.Usize} : ∀ (l : List T)
    (it : core.array.iter.IntoIter T N) (v : alloc.vec.Vec T), it.val = l →
    v.val.length + l.length ≤ Usize.max →
    ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) it v = ok r ∧
      r.val = v.val ++ l := by
  intro l
  induction l with
  | nil =>
    intro it v hl _
    refine ⟨v, ?_, by simp⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop]
    show (do
      let (o, it1) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) it
      _) = _
    rw [VerifierProofs.Hash.Permutation.into_iter_next_nil it hl]
    exact Aeneas.Std.bind_ok _ _
  | cons x l ih =>
    intro it v hl hfit
    simp only [List.length_cons] at hfit
    obtain ⟨it', hnext, hl'⟩ := VerifierProofs.Hash.Permutation.into_iter_next_cons (N := N) it x l hl
    obtain ⟨v1, hpush, hv1⟩ := VerifierProofs.Transcript.Reads.vec_push_eq v x (by omega)
    obtain ⟨r, hr, hrv⟩ := ih it' v1 hl' (by rw [hv1]; simp; omega)
    refine ⟨r, ?_, by rw [hrv, hv1]; simp⟩
    rw [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop]
    show (do
      let (o, it1) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) it
      _) = _
    rw [hnext]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    show (do
      let self1 ← alloc.vec.Vec.push v x
      alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop _ it' self1) = _
    rw [hpush]
    exact (Aeneas.Std.bind_ok _ _).trans hr

/-- An array's iterator is the array as a sequence. -/
theorem array_into_iter {T : Type} {N : Std.Usize} (a : Array T N) :
    core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = ok a.to_slice :=
  Keccak256Proofs.bind_of_eq (v := a.to_slice) rfl _

/-- **`Vec::extend` of an array** appends its elements, where they fit. -/
theorem extend_array {T : Type} {N : Std.Usize} (v : alloc.vec.Vec T) (a : Array T N)
    (h : v.val.length + N.val ≤ Usize.max) :
    ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
        (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter T N) v a = ok r ∧
      r.val = v.val ++ a.val := by
  obtain ⟨r, hr, hrv⟩ := extend_loop_into_iter (N := N) a.val a.to_slice v (by simp)
    (by rw [a.property]; exact h)
  refine ⟨r, ?_, hrv⟩
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  exact (Keccak256Proofs.bind_of_eq (array_into_iter a) _).trans hr

/-- **`Vec::extend` of a shared array** appends its elements, where they fit. -/
theorem extend_shared_array {T : Type} {N : Std.Usize} (inst : core.marker.Copy T)
    (v : alloc.vec.Vec T) (a : Array T N) (h : v.val.length + N.val ≤ Usize.max) :
    ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend inst
        (core.SharedAArray.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter T N) v a = ok r ∧
      r.val = v.val ++ a.val := by
  obtain ⟨r, hr, hrv⟩ := extend_loop_iter a.val a.to_slice v (by simp)
    (by rw [a.property]; exact h)
  have hit : core.SharedAArray.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter a =
      ok a.to_slice :=
    (Keccak256Proofs.bind_of_eq (v := a.to_slice) rfl _).trans
      (VerifierProofs.Transcript.Reads.slice_iter_eq _)
  refine ⟨r, ?_, hrv⟩
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  exact (Keccak256Proofs.bind_of_eq hit _).trans hr

/-- A loop whose body runs a program and continues, as that program and then the loop. -/
theorem loop_bind {α β γ : Type} (body : α → RustM (ControlFlow α β)) (x : α) (m : RustM γ)
    (f : γ → α) (h : body x = (do let c ← m; ok (.cont (f c)))) :
    loop body x = (do let c ← m; loop body (f c)) := by
  rw [loop.eq_def, h]
  exact (Aeneas.Std.bind_assoc m _ _).trans
    (congrArg (Aeneas.Std.bind m) (funext fun c ↦ Aeneas.Std.bind_ok _ _))

/-- `enumerate` over a slice's iterator gives the count and the next element. -/
theorem enum_next_cons {T : Type}
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) (x : T) (xs : List T)
    (hs : it.iter.val = x :: xs) (hc : it.count.val < Usize.max) :
    ∃ it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T),
      core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it =
        ok (some (it.count, x), it') ∧ it'.iter.val = xs ∧ it'.count.val = it.count.val + 1 := by
  obtain ⟨s', hnext, hs'⟩ := VerifierProofs.Transcript.Duplex.iter_next_cons it.iter x xs hs
  have : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it
      ⦃ r => ∃ it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T),
        r = (some (it.count, x), it') ∧ it'.iter.val = xs ∧
        it'.count.val = it.count.val + 1 ⦄ := by
    unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
    rw [hnext]
    simp only [Aeneas.Std.bind_ok]
    step*
  obtain ⟨r, hr, it', rfl, h1, h2⟩ := Keccak256Proofs.Permutation.exists_of_spec this
  exact ⟨it', hr, h1, h2⟩

end PcsProofs.Transcript.Library
