import PcsProofs.Basis.FeedRings
import PcsProofs.Basis.Fill
import VerifierProofs.Bus.Balance

/-!
# `Projection::feed`

A `Projection` over the blocks `b..e` of a lane, with the blocks before `h'` fed, holds in `q`
the dot of every pattern with every fed block it is active on, and in its sums, with the run of
equal blocks ended, every ring's weights over the fed blocks against the folds of the blocks.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **A `Projection` over the blocks `b..e`, the blocks `Wd` before `h'` fed.** -/
structure ProjInv (terms : stack_open.basis.Terms) (b e : ℕ) (Wd : ℕ → Array F64 64#usize)
    (h' : ℕ) (P : stack_open.basis.Projection) : Prop where
  /-- The first block. -/
  start : P.blocks.start.val = b
  /-- The end of the blocks. -/
  stop : P.blocks.«end».val = e
  /-- A dot per pattern. -/
  dots : P.dots.val.length = terms.patterns.val.length
  /-- A fold per ring. -/
  folds : P.folds.val.length = terms.rings.val.length
  /-- A mass per ring. -/
  masses : P.masses.val.length = terms.rings.val.length
  /-- Sums per ring. -/
  sigmas : P.sigmas.val.length = terms.rings.val.length
  /-- A row of `q` per pattern. -/
  q : P.q.val.length = terms.patterns.val.length * (e - b)
  /-- `q` holds a pattern's dot with every fed block it is active on. -/
  qv : ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ), terms.patterns.val[p]? = some pat →
    b ≤ k → k < h' → pat.active.val[k]? = some true →
    (es P.q.val).getD (p * (e - b) + (k - b)) 0 = dotP pat.pi (Wd k)
  /-- A kept dot is the pattern's with the run's block. -/
  dot : ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192) (W : Array F64 64#usize),
    terms.patterns.val[p]? = some pat → P.dots.val[p]? = some (some d) → P.last = some W →
    toE d = dotP pat.pi W
  /-- A kept fold is the ring's of the run's block. -/
  fold : ∀ (r : ℕ) (ring : stack_open.basis.Ring)
    (F : Array stable_primitives.field.lanes.portable.F192x8 8#usize) (W : Array F64 64#usize),
    terms.rings.val[r]? = some ring → P.folds.val[r]? = some (some F) → P.last = some W →
    ∀ i < 64, (lanesE F).getD i 0 = foldR (es ring.e_lo.val) W i
  /-- No mass without a fold. -/
  mass : ∀ (r : ℕ) (x : F192), P.folds.val[r]? = some none → P.masses.val[r]? = some x →
    toE x = 0
  /-- The sums, with the run ended, are the weights over the fed blocks against the folds. -/
  sum : ∀ (r : ℕ) (ring : stack_open.basis.Ring), terms.rings.val[r]? = some ring → ∀ i < 64,
    pend P.folds.val P.masses.val P.sigmas.val r i = ∑ k ∈ Finset.Ico b h',
      (es ring.e_hi.val).getD k 0 * foldR (es ring.e_lo.val) (Wd k) i

/-- `!=` of the run's block and a block is false only on the run's block. -/
theorem last_ne (last : Option (Array F64 64#usize)) (words : Array F64 64#usize) :
    ∃ r, core.cmp.PartialEq.ne.default (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.Array.Insts.CoreCmpPartialEqArray 64#usize
          stable_primitives.field.gf2_64.F64.Insts.CoreCmpPartialEqF64)) last (some words) =
        ok r ∧ (r = false → last = some words) := by
  cases last with
  | none =>
    refine ⟨true, ?_, by simp⟩
    simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some a =>
    obtain ⟨r, hr, hrv⟩ := array_eq_imp
      stable_primitives.field.gf2_64.F64.Insts.CoreCmpPartialEqF64
      (fun x y ↦ ⟨decide (x = y), rfl, by simp⟩) a words
    refine ⟨decide (r = false), ?_, fun h ↦ ?_⟩
    · exact (Keccak256Proofs.bind_of_eq (hr : core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (core.Array.Insts.CoreCmpPartialEqArray 64#usize
          stable_primitives.field.gf2_64.F64.Insts.CoreCmpPartialEqF64) (some a) (some words) =
          ok r) _).trans rfl
    · cases r with
      | false => simp at h
      | true => rw [hrv rfl]

/-- **`feed` feeds a block**: the projection's invariant, one block further. -/
theorem feed_spec (terms : stack_open.basis.Terms) (b e n : ℕ) (Wd : ℕ → Array F64 64#usize)
    (P : stack_open.basis.Projection) (h : Std.Usize) (words : Array F64 64#usize)
    (hP : ProjInv terms b e Wd h.val P) (hb : b ≤ h.val) (he : h.val < e) (hen : e ≤ n)
    (hact : ∀ pat ∈ terms.patterns.val, pat.active.val.length = n)
    (hbf : ∀ ring ∈ terms.rings.val, BitFoldIs ring.fold (es ring.e_lo.val) ∧
      (es ring.e_lo.val).length = 64 ∧ ring.e_hi.val.length = n)
    (hfit : (terms.patterns.val.length + 1) * n ≤ Usize.max) (hW : Wd h.val = words) :
    ∃ P', stack_open.basis.Projection.feed P terms h words = ok P' ∧
      ProjInv terms b e Wd (h.val + 1) P' := by
  -- The run: ended unless the block is the run's.
  obtain ⟨D, F, M, S, bb, hne, hrun, hDl, hFl, hMl, hSl, hdot, hfold, hmass, hsum⟩ :
      ∃ (D : alloc.vec.Vec (Option F192))
        (F : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8 8#usize)))
        (M : alloc.vec.Vec F192)
        (S : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize))
        (bb : Bool),
      core.cmp.PartialEq.ne.default (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.Array.Insts.CoreCmpPartialEqArray 64#usize
          stable_primitives.field.gf2_64.F64.Insts.CoreCmpPartialEqF64)) P.last (some words) =
        ok bb ∧
      (if bb
        then
          do
          let self1 ← stack_open.basis.Projection.end_run P
          let (s, deref_mut_back) ←
            alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut self1.dots
          let s1 ←
            core.slice.Slice.fill (core.option.Option.Insts.CoreCloneClone
              stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone) s
              core.option.Option.None
          let v5 := deref_mut_back s1
          ok (self1.blocks, core.option.Option.Some words, v5, self1.folds,
            self1.q, self1.masses, self1.sigmas)
        else
          ok (P.blocks, P.last, P.dots, P.folds, P.q, P.masses, P.sigmas)) =
        ok (P.blocks, some words, D, F, P.q, M, S) ∧
      D.val.length = terms.patterns.val.length ∧ F.val.length = terms.rings.val.length ∧
      M.val.length = terms.rings.val.length ∧ S.val.length = terms.rings.val.length ∧
      (∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192), terms.patterns.val[p]? = some pat →
        D.val[p]? = some (some d) → toE d = dotP pat.pi words) ∧
      (∀ (r : ℕ) (ring : stack_open.basis.Ring)
        (G : Array stable_primitives.field.lanes.portable.F192x8 8#usize),
        terms.rings.val[r]? = some ring → F.val[r]? = some (some G) → ∀ i < 64,
          (lanesE G).getD i 0 = foldR (es ring.e_lo.val) words i) ∧
      (∀ (r : ℕ) (x : F192), F.val[r]? = some none → M.val[r]? = some x → toE x = 0) ∧
      ∀ r < terms.rings.val.length, ∀ i < 64, pend F.val M.val S.val r i =
        pend P.folds.val P.masses.val P.sigmas.val r i := by
    obtain ⟨r, hr, hrv⟩ := last_ne P.last words
    cases r with
    | true =>
      obtain ⟨P1, hP1, hbl, -, hdots, hq, hfolds, hml, hmz, hsl, hsig⟩ :=
        end_run_spec P terms.rings.val.length hP.folds hP.masses hP.sigmas
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill (core.option.Option.Insts.CoreCloneClone
        stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone) (P1.dots : Slice _) none rfl
      refine ⟨s1, P1.folds, P1.masses, P1.sigmas, true, hr, ?_, ?_, ?_, hml, hsl,
        fun p pat d _ hd ↦ ?_, fun r ring G _ hG ↦ ?_, fun r x _ hx ↦ hmz r x hx,
        fun r hr i hi ↦ ?_⟩
      · rw [← hbl, ← hq]
        simp only [↓reduceIte]
        rust_run [hP1, VerifierProofs.Bus.vec_deref_mut P1.dots, hs1]
      · rw [hs1v, List.length_replicate]
        show P1.dots.val.length = _
        rw [hdots, hP.dots]
      · rw [hfolds, List.length_replicate]
      · rw [hs1v] at hd
        have := List.mem_of_getElem? hd
        rw [List.mem_replicate] at this
        cases this.2
      · rw [hfolds] at hG
        have := List.mem_of_getElem? hG
        rw [List.mem_replicate] at this
        cases this.2
      · rw [← hsig r hr i hi]
        simp only [pend, hfolds, List.getElem?_replicate, ite_eq_left hr, Option.elim, add_zero]
    | false =>
      have hlast := hrv rfl
      refine ⟨P.dots, P.folds, P.masses, P.sigmas, false, hr, ?_, hP.dots, hP.folds, hP.masses, hP.sigmas,
        fun p pat d hp hd ↦ hP.dot p pat d words hp hd hlast,
        fun r ring G hr hG ↦ hP.fold r ring G words hr hG hlast, hP.mass, fun _ _ _ _ ↦ rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hlast]
  -- The patterns.
  obtain ⟨D', Q', hpat, hD'l, hQ'l, hdot', hqv'⟩ := feed_patterns (terms.patterns : Slice _)
    P.blocks D P.q h words Wd n hact (by rw [hP.start]; exact hb) (by rw [hP.stop]; exact he)
    (by rw [hP.stop]; exact hen) hDl (by rw [hP.start, hP.stop]; exact hP.q) hfit hW hdot
    (by rw [hP.start, hP.stop]; exact hP.qv)
  rw [hP.start, hP.stop] at hqv'
  -- The rings.
  obtain ⟨F', M', hring, hF'l, hM'l, hfold', hmass', hsum'⟩ := feed_rings
    (terms.rings : Slice _) F M h words
    (fun ring hmem ↦ by
      obtain ⟨h1, h2, h3⟩ := hbf ring hmem
      exact ⟨h1, h2, by omega⟩) hFl hMl hfold hmass
  refine ⟨(⟨P.blocks, some words, D', F', Q', M', S⟩ : stack_open.basis.Projection), ?_, hP.start, hP.stop, hD'l, hF'l, hM'l, hSl,
    hQ'l.trans hP.q, hqv', fun p pat d W hp hd hW' ↦ ?_, fun r ring G W hr hG hW' ↦ ?_, hmass',
    fun r ring hr i hi ↦ ?_⟩
  · unfold stack_open.basis.Projection.feed
    refine (Keccak256Proofs.bind_of_eq hne _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hrun _).trans ?_
    rust_run [VerifierProofs.Library.vec_deref terms.patterns,
      VerifierProofs.Library.slice_iter (terms.patterns : Slice _),
      (rfl : core.iter.traits.iterator.Iterator.enumerate.default
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
          stack_open.basis.Pattern) (terms.patterns : Slice _) =
        ok { iter := (terms.patterns : Slice _), count := 0#usize }), hpat,
      VerifierProofs.Library.vec_deref terms.rings,
      VerifierProofs.Library.slice_iter (terms.rings : Slice _),
      (rfl : core.iter.traits.iterator.Iterator.enumerate.default
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
          stack_open.basis.Ring) (terms.rings : Slice _) =
        ok { iter := (terms.rings : Slice _), count := 0#usize }), hring]
  · cases Option.some.inj hW'
    exact hdot' p pat d hp hd
  · cases Option.some.inj hW'
    exact hfold' r ring G hr hG
  · have hrl : r < terms.rings.val.length := (List.getElem?_eq_some_iff.mp hr).1
    show pend F'.val M'.val S.val r i = _
    rw [hsum' r ring hr i hi S.val, hsum r hrl i hi, hP.sum r ring hr i hi,
      Finset.sum_Ico_succ_top hb, hW]

end PcsProofs.Basis
