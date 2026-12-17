import PcsProofs.Basis.FeedPatterns

/-!
# `Projection::feed`, the rings

A block fed to a `Projection` adds, for every ring whose weight at the block is not zero, the
weight to the ring's mass, and folds the block for the ring unless the run already has its fold.
With the run ended, the ring's sums grow by the weight times the fold of the block.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Entry `i` of the fold of a block's bit rows against the weights `ws`. -/
def foldR (ws : List E) (W : Array F64 64#usize) (i : ℕ) : E :=
  ∑ x ∈ Finset.range 64, if ((wordsU W)[x]!).val.testBit i then ws.getD x 0 else 0

/-- A sum up to `j` and up to `j + 1` agree off `j`. -/
theorem ite_succ_ne (r j : ℕ) (h : r ≠ j) (x : E) :
    (if r < j + 1 then x else 0) = if r < j then x else 0 := by
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **`feed`'s loop over the rings**: every ring's sums, with the run ended, grow by its weight
at the block times the fold of the block. -/
theorem feed_rings (rings : Slice stack_open.basis.Ring)
    (folds : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8 8#usize)))
    (masses : alloc.vec.Vec F192) (h : Std.Usize) (words : Array F64 64#usize)
    (hbf : ∀ ring ∈ rings.val, BitFoldIs ring.fold (es ring.e_lo.val) ∧
      (es ring.e_lo.val).length = 64 ∧ h.val < ring.e_hi.val.length)
    (hfl : folds.val.length = rings.val.length) (hml : masses.val.length = rings.val.length)
    (hD : ∀ (r : ℕ) (ring : stack_open.basis.Ring)
      (F : Array stable_primitives.field.lanes.portable.F192x8 8#usize),
      rings.val[r]? = some ring → folds.val[r]? = some (some F) → ∀ i < 64,
        (lanesE F).getD i 0 = foldR (es ring.e_lo.val) words i)
    (hE : ∀ (r : ℕ) (x : F192), folds.val[r]? = some none → masses.val[r]? = some x →
      toE x = 0) :
    ∃ (folds' : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8
        8#usize))) (masses' : alloc.vec.Vec F192),
      stack_open.basis.Projection.feed_loop1 { iter := rings, count := 0#usize } folds masses h
        words = ok (folds', masses') ∧
      folds'.val.length = rings.val.length ∧ masses'.val.length = rings.val.length ∧
      (∀ (r : ℕ) (ring : stack_open.basis.Ring)
        (F : Array stable_primitives.field.lanes.portable.F192x8 8#usize),
        rings.val[r]? = some ring → folds'.val[r]? = some (some F) → ∀ i < 64,
          (lanesE F).getD i 0 = foldR (es ring.e_lo.val) words i) ∧
      (∀ (r : ℕ) (x : F192), folds'.val[r]? = some none → masses'.val[r]? = some x →
        toE x = 0) ∧
      ∀ (r : ℕ) (ring : stack_open.basis.Ring), rings.val[r]? = some ring → ∀ i < 64, ∀ sig,
        pend folds'.val masses'.val sig r i = pend folds.val masses.val sig r i +
          (es ring.e_hi.val).getD h.val 0 * foldR (es ring.e_lo.val) words i := by
  let full := rings.val.zipIdx 0
  have hfull : full.length = rings.val.length := by simp [full]
  have hloop : ∃ r : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8
      8#usize)) × alloc.vec.Vec F192,
      stack_open.basis.Projection.feed_loop1 { iter := rings, count := 0#usize } folds masses h
        words = ok r ∧
      r.1.val.length = rings.val.length ∧ r.2.val.length = rings.val.length ∧
      (∀ (r' : ℕ) (ring : stack_open.basis.Ring)
        (F : Array stable_primitives.field.lanes.portable.F192x8 8#usize),
        rings.val[r']? = some ring → r.1.val[r']? = some (some F) → ∀ i < 64,
          (lanesE F).getD i 0 = foldR (es ring.e_lo.val) words i) ∧
      (∀ (r' : ℕ) (x : F192), r.1.val[r']? = some none → r.2.val[r']? = some x →
        toE x = 0) ∧
      ∀ (r' : ℕ) (ring : stack_open.basis.Ring), rings.val[r']? = some ring → ∀ i < 64, ∀ sig,
        pend r.1.val r.2.val sig r' i = pend folds.val masses.val sig r' i +
          (es ring.e_hi.val).getD h.val 0 * foldR (es ring.e_lo.val) words i := by
    unfold stack_open.basis.Projection.feed_loop1
    refine VerifierProofs.Loops.list_loop _ VerifierProofs.Library.enumRep
      (fun l (acc : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8
          8#usize)) × alloc.vec.Vec F192) ↦ ∃ j, l = full.drop j ∧
        acc.1.val.length = rings.val.length ∧ acc.2.val.length = rings.val.length ∧
        (∀ (r' : ℕ) (ring : stack_open.basis.Ring)
          (F : Array stable_primitives.field.lanes.portable.F192x8 8#usize),
          rings.val[r']? = some ring → acc.1.val[r']? = some (some F) → ∀ i < 64,
            (lanesE F).getD i 0 = foldR (es ring.e_lo.val) words i) ∧
        (∀ (r' : ℕ) (x : F192), acc.1.val[r']? = some none → acc.2.val[r']? = some x →
          toE x = 0) ∧
        ∀ (r' : ℕ) (ring : stack_open.basis.Ring), rings.val[r']? = some ring → ∀ i < 64,
          ∀ sig, pend acc.1.val acc.2.val sig r' i = pend folds.val masses.val sig r' i +
            if r' < j then (es ring.e_hi.val).getD h.val 0 * foldR (es ring.e_lo.val) words i
            else 0) _ ?_ ?_ full
      { iter := rings, count := 0#usize } (folds, masses)
      ⟨rfl, by
        have := rings.property
        show 0 + rings.val.length ≤ Usize.max
        scalar_tac⟩
      ⟨0, rfl, hfl, hml, hD, hE, fun r' ring _ i _ sig ↦ by simp⟩
    · rintro it ⟨F, M⟩ hrep ⟨j, hl, hFl, hMl, hDi, hEi, hPi⟩
      dsimp only at hFl hMl hDi hEi hPi
      have hj : rings.val.length ≤ j := by
        have := congrArg List.length hl
        simp only [List.length_nil, List.length_drop, hfull] at this
        omega
      refine ⟨(F, M), ?_, hFl, hMl, hDi, hEi, fun r' ring hr i hi sig ↦ ?_⟩
      · unfold stack_open.basis.Projection.feed_loop1.body
        rust_run [VerifierProofs.Library.enumRep_nil it hrep]
      · have hrl : r' < rings.val.length := (List.getElem?_eq_some_iff.mp hr).1
        rw [hPi r' ring hr i hi sig, ite_eq_left (by omega)]
    · rintro it a xs ⟨F, M⟩ hrep ⟨j, hl, hFl, hMl, hDi, hEi, hPi⟩
      dsimp only at hFl hMl hDi hEi hPi
      have hjl : j < full.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hl
        cases hl
      have hjp : j < rings.val.length := by omega
      have hdrop := List.drop_eq_getElem_cons hjl
      rw [← hl] at hdrop
      obtain ⟨ha, hxs⟩ := List.cons.inj hdrop
      have haj : a = (rings.val[j], j) := by
        rw [ha]
        simp [full]
      obtain ⟨⟨r1, ring⟩, it', hnext, ⟨hx2, hx1⟩, hrep'⟩ :=
        VerifierProofs.Library.enumRep_cons it a xs hrep
      rw [haj] at hx2 hx1
      replace hx2 : ring = rings.val[j] := hx2
      replace hx1 : r1.val = j := hx1
      have hrj : rings.val[j]? = some ring := by
        rw [List.getElem?_eq_getElem hjp, hx2]
      obtain ⟨hbfr, hlo, hhi⟩ := hbf ring (List.mem_of_getElem? hrj)
      obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index ring.e_hi h hhi
      have hfe : (es ring.e_hi.val).getD h.val 0 = toE f := by
        simp [es, List.getD_eq_getElem?_getD, hfv]
      by_cases hz : toE f = 0
      · refine ⟨it', (F, M), ?_, hrep', j + 1, hxs, hFl, hMl, hDi, hEi,
          fun r' rg hr i hi sig ↦ ?_⟩
        · unfold stack_open.basis.Projection.feed_loop1.body
          have hnz := ne_zero f
          rw [show decide (toE f ≠ 0) = false from by simpa using hz] at hnz
          rust_run [hnext, hf, Field.zero_eq, hnz]
        · rw [hPi r' rg hr i hi sig]
          by_cases hr' : r' = j
          · subst hr'
            rw [hrj] at hr
            cases Option.some.inj hr
            rw [ite_eq_right (by omega), ite_eq_left (by omega), hfe, hz, zero_mul]
          · rw [ite_succ_ne r' j hr']
      · obtain ⟨m, back, hidx, hmv, hback⟩ := VerifierProofs.Library.vec_index_mut M r1 (by
          show r1.val < M.val.length
          omega)
        rw [hx1] at hmv hback
        obtain ⟨f3, hf3, hf3v⟩ := Field.add_assign_spec m f
        obtain ⟨o1, ho1, ho1v⟩ := VerifierProofs.Library.vec_index F r1 (by
          show r1.val < F.val.length
          omega)
        rw [hx1] at ho1v
        have hne := ne_zero f
        rw [show decide (toE f ≠ 0) = true from by simpa using hz] at hne
        cases o1 with
        | none =>
          obtain ⟨a', ha', ha'v⟩ := ring_fold_spec ring (es ring.e_lo.val) hbfr hlo words
          obtain ⟨x1, back1, hidx1, -, hback1⟩ := VerifierProofs.Library.vec_index_mut F r1 (by
            show r1.val < F.val.length
            omega)
          rw [hx1] at hback1
          have hm0 : toE m = 0 := hEi j m ho1v hmv
          refine ⟨it', (back1 (some a'), back f3), ?_, hrep', j + 1, hxs, ?_, ?_,
            fun r' rg G hr hG ↦ ?_, fun r' x hG hx ↦ ?_, fun r' rg hr i hi sig ↦ ?_⟩
          · unfold stack_open.basis.Projection.feed_loop1.body
            rust_run [hnext, hf, Field.zero_eq, hne, hidx, hf3, ho1, is_none_none,
              ha', hidx1]
          · show (back1 (some a')).val.length = _
            rw [hback1, List.length_set, hFl]
          · show (back f3).val.length = _
            rw [hback, List.length_set, hMl]
          · replace hG : (back1 (some a')).val[r']? = some (some G) := hG
            rw [hback1] at hG
            by_cases hr' : r' = j
            · subst hr'
              rw [List.getElem?_set_self (by omega)] at hG
              rw [hrj] at hr
              cases Option.some.inj hr
              cases Option.some.inj (Option.some.inj hG)
              exact ha'v
            · rw [List.getElem?_set_ne (Ne.symm hr')] at hG
              exact hDi r' rg G hr hG
          · replace hG : (back1 (some a')).val[r']? = some none := hG
            replace hx : (back f3).val[r']? = some x := hx
            rw [hback1] at hG
            rw [hback] at hx
            by_cases hr' : r' = j
            · subst hr'
              rw [List.getElem?_set_self (by omega)] at hG
              cases Option.some.inj hG
            · rw [List.getElem?_set_ne (Ne.symm hr')] at hG hx
              exact hEi r' x hG hx
          · show pend (back1 (some a')).val (back f3).val sig r' i = _
            rw [hback1, hback]
            by_cases hr' : r' = j
            · subst hr'
              rw [hrj] at hr
              cases Option.some.inj hr
              have hold := hPi r' ring hrj i hi sig
              rw [ite_eq_right (by omega), add_zero] at hold
              rw [ite_eq_left (by omega), ← hold]
              simp only [pend, List.getElem?_set_self (show r' < F.val.length by omega),
                List.getElem?_set_self (show r' < M.val.length by omega), ho1v, Option.elim]
              rw [ha'v i hi, hf3v, hm0, hfe, foldR]
              ring
            · rw [ite_succ_ne r' j hr', ← hPi r' rg hr i hi sig]
              simp only [pend, List.getElem?_set_ne (Ne.symm hr')]
        | some G0 =>
          refine ⟨it', (F, back f3), ?_, hrep', j + 1, hxs, hFl, ?_, hDi,
            fun r' x hG hx ↦ ?_, fun r' rg hr i hi sig ↦ ?_⟩
          · unfold stack_open.basis.Projection.feed_loop1.body
            rust_run [hnext, hf, Field.zero_eq, hne, hidx, hf3, ho1, is_none_some G0]
          · show (back f3).val.length = _
            rw [hback, List.length_set, hMl]
          · replace hx : (back f3).val[r']? = some x := hx
            rw [hback] at hx
            by_cases hr' : r' = j
            · subst hr'
              rw [ho1v] at hG
              cases Option.some.inj hG
            · rw [List.getElem?_set_ne (Ne.symm hr')] at hx
              exact hEi r' x hG hx
          · show pend F.val (back f3).val sig r' i = _
            rw [hback]
            by_cases hr' : r' = j
            · subst hr'
              rw [hrj] at hr
              cases Option.some.inj hr
              have hold := hPi r' ring hrj i hi sig
              rw [ite_eq_right (by omega), add_zero] at hold
              rw [ite_eq_left (by omega), ← hold]
              simp only [pend, List.getElem?_set_self (show r' < M.val.length by omega), ho1v,
                hmv, Option.elim]
              rw [hDi r' ring G0 hrj ho1v i hi, hf3v, hfe]
              ring
            · rw [ite_succ_ne r' j hr', ← hPi r' rg hr i hi sig]
              simp only [pend, List.getElem?_set_ne (Ne.symm hr')]
  obtain ⟨⟨f', m'⟩, h1, h2, h3, h4, h5, h6⟩ := hloop
  exact ⟨f', m', h1, h2, h3, h4, h5, h6⟩

end PcsProofs.Basis
