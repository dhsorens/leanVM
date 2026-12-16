import PcsProofs.Basis.RingFold
import PcsProofs.Basis.DotBlock
import PcsProofs.Lanes

/-!
# `Projection::end_run`

A `Projection` keeps, per ring, the fold of the block of the current run of equal blocks and
the sum of the ring's weights over the run (`masses`). Ending the run adds the fold times the
mass to the ring's 64 unreduced sums (`sigmas`) and clears both. What a ring's sums stand for
with the run ended (`pend`) does not change.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The 64 values a ring's eight lanes of unreduced sums stand for. -/
def sigE (s : Array stable_primitives.field.lanes.portable.Acc8 8#usize) : List E :=
  s.val.flatMap fun a ↦ a.val.map Field.redU

/-- An entry of a ring's sums, from its lane. -/
theorem sigE_getD (s : Array stable_primitives.field.lanes.portable.Acc8 8#usize) (k j : ℕ)
    (a : stable_primitives.field.lanes.portable.Acc8) (ha : s.val[k]? = some a) (hj : j < 8) :
    (sigE s).getD (8 * k + j) 0 = (a.val.map Field.redU).getD j 0 :=
  flatMap_getD (fun a : stable_primitives.field.lanes.portable.Acc8 ↦ a.val.map Field.redU)
    (fun a ↦ by rw [List.length_map]; exact a.property) s.val k j a ha hj

/-- Entry `i` of ring `r`'s sums. -/
def sigAt (sigmas : List (Array stable_primitives.field.lanes.portable.Acc8 8#usize))
    (r i : ℕ) : E :=
  (sigmas[r]?).elim 0 fun s ↦ (sigE s).getD i 0

/-- **Entry `i` of ring `r`'s sums with the run ended**: the fold of the run's block times the
run's mass, added. -/
def pend (folds : List (Option (Array stable_primitives.field.lanes.portable.F192x8 8#usize)))
    (masses : List F192)
    (sigmas : List (Array stable_primitives.field.lanes.portable.Acc8 8#usize)) (r i : ℕ) : E :=
  sigAt sigmas r i + (folds[r]?).elim 0 fun o ↦ o.elim 0 fun F ↦
    (lanesE F).getD i 0 * (masses[r]?).elim 0 toE

/-- `&mut a[i]` of an array, and the array with a value written back. -/
theorem array_index_mut' {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < N.val) :
    ∃ x, Array.index_mut_usize a i = ok (x, a.set i) ∧ a.val[i.val]? = some x := by
  have hs : Array.index_usize a i ⦃ x => a.val[i.val]? = some x ⦄ := by
    step*
    simp [x_post1]
  obtain ⟨x, hx, hxv⟩ := WP.spec_imp_exists hs
  refine ⟨x, ?_, hxv⟩
  unfold Array.index_mut_usize
  exact (Keccak256Proofs.bind_of_eq hx _).trans rfl

/-- `a[i]` of an array. -/
theorem array_index' {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < N.val) : ∃ x, Array.index_usize a i = ok x ∧ a.val[i.val]? = some x := by
  have hs : Array.index_usize a i ⦃ x => a.val[i.val]? = some x ⦄ := by
    step*
    simp [x_post1]
  exact WP.spec_imp_exists hs

/-- `Option::take` gives the option and leaves `None`. -/
theorem take_ok {T : Type} (o : Option T) : core.option.Option.take o = ok (o, none) := rfl

/-- **`end_run`'s loop over a ring's lanes**: the fold times the mass, added to the ring's
sums. -/
theorem end_run_lanes (v : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8
    8#usize)) (r : Std.Usize) (s0 : Array stable_primitives.field.lanes.portable.Acc8 8#usize)
    (hr : v.val[r.val]? = some s0)
    (fold : Array stable_primitives.field.lanes.portable.F192x8 8#usize)
    (mass : stable_primitives.field.lanes.portable.F192x8) (m : E)
    (hm : es mass.val = List.replicate 8 m) (e : Std.Usize) (he : e.val = 8) :
    ∃ v' : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize),
      stack_open.basis.Projection.end_run_loop0_loop0 { start := 0#usize, «end» := e } v r fold
        mass = ok v' ∧ v'.val.length = v.val.length ∧
      (∀ r', r' ≠ r.val → v'.val[r']? = v.val[r']?) ∧
      ∀ i, i < 64 → sigAt v'.val r.val i = (sigE s0).getD i 0 + (lanesE fold).getD i 0 * m := by
  have hrl : r.val < v.val.length := (List.getElem?_eq_some_iff.mp hr).1
  unfold stack_open.basis.Projection.end_run_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ e
    (fun k (acc : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize)) ↦
      acc.val.length = v.val.length ∧ (∀ r', r' ≠ r.val → acc.val[r']? = v.val[r']?) ∧
      ∀ i, i < 64 → sigAt acc.val r.val i =
        (sigE s0).getD i 0 + if i < 8 * k then (lanesE fold).getD i 0 * m else 0) _ ?_ ?_
    0#usize v (by scalar_tac) ⟨rfl, fun _ _ ↦ rfl, fun i _ ↦ by
      show sigAt v.val r.val i = _ + if i < 8 * 0 then _ else _
      rw [ite_eq_right (by omega), add_zero, sigAt, hr]
      rfl⟩
  · rintro k acc hk ⟨hlen, hoth, hsig⟩
    refine ⟨acc, ?_, hlen, hoth, fun i hi ↦ by rw [hsig i hi, ite_eq_left (by omega)]⟩
    unfold stack_open.basis.Projection.end_run_loop0_loop0.body
    rust_run [Keccak256Proofs.range_next_ge k e hk.ge]
  · rintro k acc hk ⟨hlen, hoth, hsig⟩
    have hk' : k.val < 8 := by omega
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k e hk
    obtain ⟨s, back, hs, hsv, hback⟩ := VerifierProofs.Library.vec_index_mut acc r (by
      show r.val < acc.val.length
      omega)
    obtain ⟨a1, ha1, ha1v⟩ := array_index_mut' s k hk'
    obtain ⟨fx, hfx, hfxv⟩ := array_index' fold k hk'
    obtain ⟨u, hu, huv⟩ := Field.lanes_mul_unreduced_spec fx mass
    obtain ⟨a3, ha3, ha3v⟩ := acc_add_assign a1 u
    refine ⟨k', back (s.set k a3), hk'v, ?_, ?_, fun r' hr' ↦ ?_, fun i hi ↦ ?_⟩
    · unfold stack_open.basis.Projection.end_run_loop0_loop0.body
      rust_run [hnext, hs, ha1, hfx, hu, ha3]
    · rw [hback, List.length_set, hlen]
    · rw [hback, List.getElem?_set_ne (Ne.symm hr')]
      exact hoth r' hr'
    · have hsl : s.val.length = 8 := s.property
      have hnew : sigAt (back (s.set k a3)).val r.val i =
          (sigE (s.set k a3)).getD i 0 := by
        rw [sigAt, hback, List.getElem?_set_self (by omega)]
        rfl
      have hold : sigAt acc.val r.val i = (sigE s).getD i 0 := by
        rw [sigAt, hsv]
        rfl
      have hi8 : i = 8 * (i / 8) + i % 8 := by omega
      have hj : i % 8 < 8 := Nat.mod_lt _ (by omega)
      rw [hnew, hk'v]
      have hsetv : (s.set k a3).val = s.val.set k.val a3 := by simp
      by_cases hik : i / 8 = k.val
      · have hget : (s.set k a3).val[i / 8]? = some a3 := by
          rw [hsetv, hik, List.getElem?_set_self (by omega)]
        have hA : a1.val.length = 8 := a1.property
        have hU : u.val.length = 8 := u.property
        have hF : fx.val.length = 8 := fx.property
        have hM : mass.val.length = 8 := mass.property
        have hmg : (List.replicate 8 m).getD (i % 8) 0 = m := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hj]
          rfl
        rw [hi8, sigE_getD _ _ _ _ hget hj, ha3v,
          zipWith_getD _ _ _ _ (by simp [hA, hj]) (by simp [hU, hj]), huv,
          zipWith_getD _ _ _ _ (by simp [es, hF, hj]) (by simp [es, hM, hj]), hm, hmg,
          ← sigE_getD s (i / 8) (i % 8) a1 (hik ▸ ha1v) hj, ← hi8, ← hold, hsig i hi,
          ite_eq_right (by omega), add_zero, ite_eq_left (by omega)]
        congr 1
        rw [hi8, lanesE_getD fold (i / 8) (i % 8) fx (hik ▸ hfxv) hj, ← hi8]
      · obtain ⟨a, ha⟩ : ∃ a, s.val[i / 8]? = some a :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hget : (s.set k a3).val[i / 8]? = some a := by
          rw [hsetv, List.getElem?_set_ne (Ne.symm hik)]
          exact ha
        have hsame : (sigE (s.set k a3)).getD i 0 = (sigE s).getD i 0 := by
          rw [hi8, sigE_getD _ _ _ _ hget hj, sigE_getD _ _ _ _ ha hj]
        rw [hsame, ← hold, hsig i hi]
        by_cases hlt : i < 8 * k.val
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- **`end_run`'s loop over the rings**: every run ended. -/
theorem end_run_rings
    (folds : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8 8#usize)))
    (masses : alloc.vec.Vec F192)
    (sigmas : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize)) (n : ℕ)
    (hf : folds.val.length = n) (hm : masses.val.length = n) (hs : sigmas.val.length = n) :
    ∃ (f' : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8 8#usize)))
      (m' : alloc.vec.Vec F192)
      (s' : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize)),
      stack_open.basis.Projection.end_run_loop0 { start := 0#usize, «end» := Slice.len folds }
        folds masses sigmas = ok (f', m', s') ∧
      f'.val = List.replicate n none ∧ m'.val.length = n ∧
      (∀ (r : ℕ) (x : F192), m'.val[r]? = some x → toE x = 0) ∧ s'.val.length = n ∧
      ∀ r, r < n → ∀ i, i < 64 → sigAt s'.val r i = pend folds.val masses.val sigmas.val r i := by
  have hen : (Slice.len folds).val = n := hf
  have hloop : ∃ r : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8
      8#usize)) × alloc.vec.Vec F192 ×
      alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize),
      stack_open.basis.Projection.end_run_loop0 { start := 0#usize, «end» := Slice.len folds }
        folds masses sigmas = ok r ∧
      r.1.val = List.replicate n none ∧ r.2.1.val.length = n ∧
      (∀ (q : ℕ) (x : F192), r.2.1.val[q]? = some x → toE x = 0) ∧ r.2.2.val.length = n ∧
      ∀ q, q < n → ∀ i, i < 64 →
        sigAt r.2.2.val q i = pend folds.val masses.val sigmas.val q i := by
    unfold stack_open.basis.Projection.end_run_loop0
    refine VerifierProofs.Loops.range_loop _ (Slice.len folds)
      (fun r (acc : alloc.vec.Vec (Option (Array stable_primitives.field.lanes.portable.F192x8
          8#usize)) × alloc.vec.Vec F192 ×
          alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize)) ↦
        acc.1.val.length = n ∧ acc.2.1.val.length = n ∧ acc.2.2.val.length = n ∧
        (∀ r', r' < r → acc.1.val[r']? = some none ∧ (∀ x, acc.2.1.val[r']? = some x → toE x = 0) ∧
          ∀ i, i < 64 → sigAt acc.2.2.val r' i = pend folds.val masses.val sigmas.val r' i) ∧
        ∀ r', r ≤ r' → acc.1.val[r']? = folds.val[r']? ∧ acc.2.1.val[r']? = masses.val[r']? ∧
          acc.2.2.val[r']? = sigmas.val[r']?) _ ?_ ?_
      0#usize (folds, masses, sigmas) (by scalar_tac)
      ⟨hf, hm, hs, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
    · rintro r ⟨F, M, S⟩ hr ⟨hFl, hMl, hSl, hdone, -⟩
      dsimp only at hFl hMl hSl hdone
      refine ⟨(F, M, S), ?_, ?_, hMl, fun r' x hx ↦ ?_, hSl, fun r' hr' ↦ (hdone r' (by omega)).2.2⟩
      · unfold stack_open.basis.Projection.end_run_loop0.body
        rust_run [Keccak256Proofs.range_next_ge r _ hr.ge]
      · refine List.ext_getElem? fun r' ↦ ?_
        by_cases hr' : r' < n
        · rw [(hdone r' (by omega)).1, List.getElem?_replicate, ite_eq_left hr']
        · rw [List.getElem?_eq_none (by show F.val.length ≤ r'; omega),
            List.getElem?_eq_none (by simp; omega)]
      · have hr' : r' < n := by
          rw [← hMl]
          exact (List.getElem?_eq_some_iff.mp hx).1
        exact (hdone r' (by omega)).2.1 x hx
    · rintro r ⟨F, M, S⟩ hr ⟨hFl, hMl, hSl, hdone, hrest⟩
      dsimp only at hFl hMl hSl hdone hrest
      have hrn : r.val < n := by omega
      obtain ⟨r1, hr1v, hnext⟩ := Keccak256Proofs.range_next_lt r _ hr
      obtain ⟨hFr, hMr, hSr⟩ := hrest r.val (Nat.le_refl _)
      obtain ⟨o1, back, ho1, ho1v, hback⟩ := VerifierProofs.Library.vec_index_mut F r (by
        show r.val < F.val.length
        omega)
      obtain ⟨x, back1, hx, hxv, hback1⟩ := VerifierProofs.Library.vec_index_mut M r (by
        show r.val < M.val.length
        omega)
      obtain ⟨s0, hs0⟩ : ∃ s0, S.val[r.val]? = some s0 :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have key : ∃ S' : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize),
          stack_open.basis.Projection.end_run_loop0.body { start := r, «end» := Slice.len folds }
            F M S = ok (.cont ({ start := r1, «end» := Slice.len folds },
              back none, back1 ⟨0#u64, 0#u64, 0#u64⟩, S')) ∧
          S'.val.length = n ∧ (∀ r', r' ≠ r.val → S'.val[r']? = S.val[r']?) ∧
          ∀ i, i < 64 → sigAt S'.val r.val i = pend folds.val masses.val sigmas.val r.val i := by
        cases o1 with
        | none =>
          refine ⟨S, ?_, hSl, fun _ _ ↦ rfl, fun i _ ↦ ?_⟩
          · unfold stack_open.basis.Projection.end_run_loop0.body
            rust_run [hnext, ho1, take_ok _, hx, Field.zero_eq]
          · rw [pend, ← hFr, ho1v]
            simp only [Option.elim_some, Option.elim_none, add_zero]
            rw [sigAt, sigAt, hSr]
        | some fold =>
          obtain ⟨f, hf', hfv⟩ := VerifierProofs.Library.vec_index M r (by
            show r.val < M.val.length
            omega)
          obtain ⟨mass, hmass, hmassv⟩ := Lanes.splat_spec f
          obtain ⟨S', hS', hS'l, hS'o, hS'v⟩ := end_run_lanes S r s0 hs0 fold mass (toE f) hmassv
            8#usize rfl
          refine ⟨S', ?_, by rw [hS'l, hSl], hS'o, fun i hi ↦ ?_⟩
          · unfold stack_open.basis.Projection.end_run_loop0.body
            rust_run [hnext, ho1, take_ok _, hf', hmass, LANES_eq, hS', hx, Field.zero_eq]
          · rw [hS'v i hi, pend, ← hFr, ho1v, ← hMr, hfv, sigAt, ← hSr, hs0]
            rfl
      obtain ⟨S', hbody, hS'l, hS'o, hS'v⟩ := key
      refine ⟨r1, (back none, back1 ⟨0#u64, 0#u64, 0#u64⟩, S'), hr1v, hbody, ?_, ?_, hS'l,
        fun r' hr' ↦ ?_, fun r' hr' ↦ ?_⟩
      · show (back none).val.length = n
        rw [hback, List.length_set, hFl]
      · show (back1 _).val.length = n
        rw [hback1, List.length_set, hMl]
      · show (back none).val[r']? = some none ∧ (∀ x, (back1 _).val[r']? = some x → toE x = 0) ∧
          ∀ i, i < 64 → sigAt S'.val r' i = _
        rw [hback, hback1]
        by_cases hrr : r' = r.val
        · subst hrr
          rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega)]
          exact ⟨rfl, fun x hx ↦ by rw [← Option.some.inj hx]; rfl, hS'v⟩
        · rw [List.getElem?_set_ne (Ne.symm hrr), List.getElem?_set_ne (Ne.symm hrr)]
          obtain ⟨h1, h2, h3⟩ := hdone r' (by omega)
          exact ⟨h1, h2, fun i hi ↦ by rw [sigAt, hS'o r' hrr]; exact h3 i hi⟩
      · show (back none).val[r']? = _ ∧ (back1 _).val[r']? = _ ∧ S'.val[r']? = _
        have hrr : r' ≠ r.val := by omega
        rw [hback, hback1, List.getElem?_set_ne (Ne.symm hrr), List.getElem?_set_ne (Ne.symm hrr),
          hS'o r' hrr]
        exact hrest r' (by omega)
  obtain ⟨⟨f', m', s'⟩, h1, h2⟩ := hloop
  exact ⟨f', m', s', h1, h2⟩

/-- **`end_run` ends every ring's run**: the folds and the masses cleared, the sums as they
stood with the runs ended. -/
theorem end_run_spec (P : stack_open.basis.Projection) (n : ℕ) (hf : P.folds.val.length = n)
    (hm : P.masses.val.length = n) (hs : P.sigmas.val.length = n) :
    ∃ P', stack_open.basis.Projection.end_run P = ok P' ∧ P'.blocks = P.blocks ∧
      P'.last = P.last ∧ P'.dots = P.dots ∧ P'.q = P.q ∧
      P'.folds.val = List.replicate n none ∧ P'.masses.val.length = n ∧
      (∀ (r : ℕ) (x : F192), P'.masses.val[r]? = some x → toE x = 0) ∧ P'.sigmas.val.length = n ∧
      ∀ r, r < n → ∀ i, i < 64 →
        sigAt P'.sigmas.val r i = pend P.folds.val P.masses.val P.sigmas.val r i := by
  obtain ⟨f', m', s', hloop, h1, h2, h3, h4, h5⟩ := end_run_rings P.folds P.masses P.sigmas n
    hf hm hs
  refine ⟨{ P with folds := f', masses := m', sigmas := s' }, ?_, rfl, rfl, rfl, rfl, h1, h2, h3,
    h4, h5⟩
  unfold stack_open.basis.Projection.end_run
  rust_run [VerifierProofs.Library.vec_len P.folds, hloop]

end PcsProofs.Basis
