import PcsProofs.Basis.Active

/-!
# `initial_basis`: the table `A`

A row of `A` per lane: a point claim's entry is its scale times its weight on the lane, and a
ring claim's 192 entries are `RingWeight::apply` at the coordinate basis times its weight on the
lane, left zero where that weight is zero.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- An entry of the values a Rust list stands for. -/
theorem es_getD_of (l : List F192) (i : ℕ) (x : F192) (h : l[i]? = some x) :
    (es l).getD i 0 = toE x := by
  simp [es, List.getD_eq_getElem?_getD, h]

/-- **A row's point claims**: each entry the claim's scale times its table's value on the
lane. The rest of the table is kept. -/
theorem row_claims (lambdas : Slice F192) (cls : alloc.vec.Vec (alloc.vec.Vec F192))
    (n l : Std.Usize) (a : alloc.vec.Vec F192) (hlen : cls.val.length = lambdas.val.length)
    (hcl : ∀ c, c < cls.val.length → ∃ t, cls.val[c]? = some t ∧ l.val < t.val.length)
    (hrow : l.val * n.val + cls.val.length ≤ a.val.length) :
    ∃ a', stack_open.basis.initial_basis_loop6_loop0 { start := 0#usize, «end» := Slice.len cls }
        lambdas cls n a l = ok a' ∧ a'.val.length = a.val.length ∧
      (∀ (c : ℕ) (t : alloc.vec.Vec F192), cls.val[c]? = some t →
        ∃ x, a'.val[l.val * n.val + c]? = some x ∧
          toE x = (es lambdas.val).getD c 0 * (es t.val).getD l.val 0) ∧
      ∀ j, (j < l.val * n.val ∨ l.val * n.val + cls.val.length ≤ j) →
        a'.val[j]? = a.val[j]? := by
  have hmax := a.property
  unfold stack_open.basis.initial_basis_loop6_loop0
  refine VerifierProofs.Loops.range_loop _ (Slice.len cls)
    (fun i (a' : alloc.vec.Vec F192) ↦ a'.val.length = a.val.length ∧
      (∀ (c : ℕ) (t : alloc.vec.Vec F192), c < i → cls.val[c]? = some t →
        ∃ x, a'.val[l.val * n.val + c]? = some x ∧
          toE x = (es lambdas.val).getD c 0 * (es t.val).getD l.val 0) ∧
      ∀ j, (j < l.val * n.val ∨ l.val * n.val + i ≤ j) → a'.val[j]? = a.val[j]?) _ ?_ ?_
    0#usize a (by scalar_tac) ⟨rfl, fun c t hc ↦ absurd hc (by simp), fun _ _ ↦ rfl⟩
  · rintro i a' hi ⟨h1, h2, h3⟩
    have hi' : i.val = cls.val.length := hi
    refine ⟨a', ?_, h1, fun c t ht ↦ h2 c t (by
      have := (List.getElem?_eq_some_iff.mp ht).1
      omega) ht, fun j hj ↦ h3 j (by omega)⟩
    unfold stack_open.basis.initial_basis_loop6_loop0.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro c a' hc ⟨h1, h2, h3⟩
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    have hc2 : c.val < cls.val.length := hc
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.slice_index lambdas c (by
      show c.val < lambdas.val.length
      omega)
    obtain ⟨t, ht, htv⟩ := VerifierProofs.Library.vec_index cls c hc2
    obtain ⟨t0, ht0, hlt⟩ := hcl c.val hc2
    obtain rfl : t0 = t := Option.some.inj (ht0.symm.trans htv)
    obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.vec_index t0 l hlt
    obtain ⟨f2, hf2, hf2v⟩ := Field.mul_spec f f1
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul l n (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add i c (by
      rw [hiv]
      scalar_tac)
    have hi1v' : i1.val = l.val * n.val + c.val := by rw [hi1v, hiv]
    have hia : i1.val < a'.val.length := by omega
    obtain ⟨x, back, hback, -, hbackv⟩ := VerifierProofs.Library.vec_index_mut a' i1 hia
    refine ⟨c', back f2, hc', ?_, by rw [hbackv, List.length_set]; exact h1,
      fun k t' hk ht' ↦ ?_, fun j hj ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop6_loop0.body
      rust_run [hnext, hf, ht, hf1, hf2, hi, hi1, hback]
    · rw [hbackv, hi1v']
      by_cases hkc : k = c.val
      · subst hkc
        obtain rfl : t' = t0 := Option.some.inj (ht'.symm.trans htv)
        refine ⟨f2, List.getElem?_set_self (by omega), ?_⟩
        rw [hf2v, es_getD_of _ _ _ hfv, es_getD_of _ _ _ hf1v]
      · rw [List.getElem?_set_ne (by omega)]
        exact h2 k t' (by omega) ht'
    · rw [hbackv, hi1v', List.getElem?_set_ne (by omega)]
      exact h3 j (by omega)

/-- **A ring claim's entries of a row**: `RingWeight::apply` at each coordinate basis element
times the lane's weight. The rest of the table is kept. -/
theorem ring_coords (rings : Slice ring_switch.RingWeight)
    (v : alloc.vec.Vec stack_open.basis.Ring) (n l i : Std.Usize) (lane : F192)
    (a : alloc.vec.Vec F192) (R : ring_switch.RingWeight) (hR : rings.val[i.val]? = some R)
    (G : stack_open.basis.Ring) (hG : v.val[i.val]? = some G)
    (hrow : l.val * n.val + G.first.val + 192 ≤ a.val.length) :
    ∃ a', stack_open.basis.initial_basis_loop6_loop1_loop0
        { start := 0#usize, «end» := 192#usize } rings v n a l i lane = ok a' ∧
      a'.val.length = a.val.length ∧
      (∀ w, w < 192 → ∃ value y, toE value = RingSwitch.unitE w * toE lane ∧
        ring_switch.RingWeight.apply R value = ok y ∧
        a'.val[l.val * n.val + G.first.val + w]? = some y) ∧
      ∀ j, (j < l.val * n.val + G.first.val ∨ l.val * n.val + G.first.val + 192 ≤ j) →
        a'.val[j]? = a.val[j]? := by
  have hmax := a.property
  have h192 : (192#usize : Std.Usize).val = 192 := rfl
  unfold stack_open.basis.initial_basis_loop6_loop1_loop0
  refine VerifierProofs.Loops.range_loop _ 192#usize
    (fun k (a' : alloc.vec.Vec F192) ↦ a'.val.length = a.val.length ∧
      (∀ w, w < k → ∃ value y, toE value = RingSwitch.unitE w * toE lane ∧
        ring_switch.RingWeight.apply R value = ok y ∧
        a'.val[l.val * n.val + G.first.val + w]? = some y) ∧
      ∀ j, (j < l.val * n.val + G.first.val ∨ l.val * n.val + G.first.val + k ≤ j) →
        a'.val[j]? = a.val[j]?) _ ?_ ?_
    0#usize a (by scalar_tac) ⟨rfl, fun w hw ↦ absurd hw (by simp), fun _ _ ↦ rfl⟩
  · rintro k a' hk ⟨h1, h2, h3⟩
    have hk' : k.val = 192 := hk
    refine ⟨a', ?_, h1, fun w hw ↦ h2 w (by omega), fun j hj ↦ h3 j (by omega)⟩
    unfold stack_open.basis.initial_basis_loop6_loop1_loop0.body
    rust_run [Keccak256Proofs.range_next_ge k _ hk.ge]
  · rintro w a' hw ⟨h1, h2, h3⟩
    obtain ⟨w', hw', hnext⟩ := Keccak256Proofs.range_next_lt w _ hw
    have hw2 : w.val < 192 := hw
    obtain ⟨R', hR', hR'v⟩ := VerifierProofs.Library.slice_index rings i
      (List.getElem?_eq_some_iff.mp hR).1
    obtain rfl : R' = R := Option.some.inj (hR'v.symm.trans hR)
    obtain ⟨f, hf, hfv⟩ := Field.unit_spec w hw2
    obtain ⟨f1, hf1, hf1v⟩ := Field.mul_spec f lane
    obtain ⟨f2, hf2, -⟩ := RingSwitch.apply_spec R' f1
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul l n (by scalar_tac)
    obtain ⟨G', hG', hG'v⟩ := VerifierProofs.Library.vec_index v i
      (List.getElem?_eq_some_iff.mp hG).1
    obtain rfl : G' = G := Option.some.inj (hG'v.symm.trans hG)
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 G'.first (by
      rw [hi1v]
      scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add i2 w (by
      rw [hi2v, hi1v]
      scalar_tac)
    have hi3v' : i3.val = l.val * n.val + G'.first.val + w.val := by rw [hi3v, hi2v, hi1v]
    have hia : i3.val < a'.val.length := by omega
    obtain ⟨x, back, hback, -, hbackv⟩ := VerifierProofs.Library.vec_index_mut a' i3 hia
    refine ⟨w', back f2, hw', ?_, by rw [hbackv, List.length_set]; exact h1,
      fun k hk ↦ ?_, fun j hj ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop6_loop1_loop0.body
      rust_run [hnext, hR', hf, hf1, hf2, hi1, hG', hi2, hi3, hback]
    · rw [hbackv, hi3v']
      by_cases hkw : k = w.val
      · subst hkw
        exact ⟨f1, f2, by rw [hf1v, hfv]; rfl, hf2, List.getElem?_set_self (by omega)⟩
      · rw [List.getElem?_set_ne (by omega)]
        exact h2 k (by omega)
    · rw [hbackv, hi3v', List.getElem?_set_ne (by omega)]
      exact h3 j (by omega)

/-- **A row's ring claims**: a ring claim with a weight on the lane that is not zero has its
192 entries written, and the others are kept. -/
theorem row_rings (rings : Slice ring_switch.RingWeight)
    (v : alloc.vec.Vec stack_open.basis.Ring) (rls : alloc.vec.Vec (alloc.vec.Vec F192))
    (n l : Std.Usize) (a : alloc.vec.Vec F192) (nc : ℕ)
    (hv : ∀ r, r < rings.val.length → ∃ G t, v.val[r]? = some G ∧ G.first.val = nc + 192 * r ∧
      rls.val[r]? = some t ∧ l.val < t.val.length)
    (hrow : l.val * n.val + nc + 192 * rings.val.length ≤ a.val.length) :
    ∃ a', stack_open.basis.initial_basis_loop6_loop1 ⟨0#u64, 0#u64, 0#u64⟩
        { start := 0#usize, «end» := Slice.len rings } rings v rls n a l = ok a' ∧
      a'.val.length = a.val.length ∧
      (∀ (r : ℕ) (R : ring_switch.RingWeight) (t : alloc.vec.Vec F192),
        rings.val[r]? = some R → rls.val[r]? = some t → ∀ w, w < 192 →
        ((es t.val).getD l.val 0 = 0 →
          a'.val[l.val * n.val + (nc + 192 * r + w)]? =
            a.val[l.val * n.val + (nc + 192 * r + w)]?) ∧
        ((es t.val).getD l.val 0 ≠ 0 → ∃ value y,
          toE value = RingSwitch.unitE w * (es t.val).getD l.val 0 ∧
          ring_switch.RingWeight.apply R value = ok y ∧
          a'.val[l.val * n.val + (nc + 192 * r + w)]? = some y)) ∧
      ∀ j, (j < l.val * n.val + nc ∨ l.val * n.val + nc + 192 * rings.val.length ≤ j) →
        a'.val[j]? = a.val[j]? := by
  unfold stack_open.basis.initial_basis_loop6_loop1
  refine VerifierProofs.Loops.range_loop _ (Slice.len rings)
    (fun i (a' : alloc.vec.Vec F192) ↦ a'.val.length = a.val.length ∧
      (∀ (r : ℕ) (R : ring_switch.RingWeight) (t : alloc.vec.Vec F192), r < i →
        rings.val[r]? = some R → rls.val[r]? = some t → ∀ w, w < 192 →
        ((es t.val).getD l.val 0 = 0 →
          a'.val[l.val * n.val + (nc + 192 * r + w)]? =
            a.val[l.val * n.val + (nc + 192 * r + w)]?) ∧
        ((es t.val).getD l.val 0 ≠ 0 → ∃ value y,
          toE value = RingSwitch.unitE w * (es t.val).getD l.val 0 ∧
          ring_switch.RingWeight.apply R value = ok y ∧
          a'.val[l.val * n.val + (nc + 192 * r + w)]? = some y)) ∧
      ∀ j, (j < l.val * n.val + nc ∨ l.val * n.val + nc + 192 * i ≤ j) →
        a'.val[j]? = a.val[j]?) _ ?_ ?_
    0#usize a (by scalar_tac)
    ⟨rfl, fun r R t hr ↦ absurd hr (by simp), fun _ _ ↦ rfl⟩
  · rintro i a' hi ⟨h1, h2, h3⟩
    have hi' : i.val = rings.val.length := hi
    refine ⟨a', ?_, h1, fun r R t hR ht ↦ h2 r R t (by
      have := (List.getElem?_eq_some_iff.mp hR).1
      omega) hR ht, fun j hj ↦ h3 j (by rw [hi']; exact hj)⟩
    unfold stack_open.basis.initial_basis_loop6_loop1.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro i a' hi ⟨h1, h2, h3⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hi2 : i.val < rings.val.length := hi
    have hmul : 192 * (i.val + 1) ≤ 192 * rings.val.length := Nat.mul_le_mul_left _ hi2
    obtain ⟨G, t, hG, hGf, ht, hlt⟩ := hv i.val hi2
    obtain ⟨t', ht', ht'v⟩ := VerifierProofs.Library.vec_index rls i
      (List.getElem?_eq_some_iff.mp ht).1
    obtain rfl : t' = t := Option.some.inj (ht'v.symm.trans ht)
    obtain ⟨lane, hlane, hlanev⟩ := VerifierProofs.Library.vec_index t' l hlt
    have hlaneE : (es t'.val).getD l.val 0 = toE lane := es_getD_of _ _ _ hlanev
    have hR : rings.val[i.val]? = some rings.val[i.val] := List.getElem?_eq_getElem hi2
    by_cases hz : toE lane ≠ 0
    · obtain ⟨a'', ha'', ha''l, ha''w, ha''o⟩ := ring_coords rings v n l i lane a' _ hR G hG
        (by omega)
      refine ⟨i', a'', hi', ?_, ha''l.trans h1, fun r R0 t0 hr hR0 ht0 w hw ↦ ?_,
        fun j hj ↦ ?_⟩
      · unfold stack_open.basis.initial_basis_loop6_loop1.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq ht' _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hlane _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero lane) _).trans ?_
        rw [decide_eq_true hz, DEGREE_E_eq]
        simp only [↓reduceIte]
        rust_run [ha'']
      · by_cases hri : r = i.val
        · subst hri
          obtain rfl : R0 = rings.val[i.val] := Option.some.inj (hR0.symm.trans hR)
          obtain rfl : t0 = t' := Option.some.inj (ht0.symm.trans ht)
          rw [hlaneE]
          refine ⟨fun h0 ↦ absurd h0 hz, fun _ ↦ ?_⟩
          obtain ⟨value, y, g1, g2, g3⟩ := ha''w w hw
          refine ⟨value, y, g1, g2, ?_⟩
          rw [← g3, hGf]
          congr 1
          omega
        · have hr' : r < i.val := by omega
          have hmul' : 192 * (r + 1) ≤ 192 * i.val := Nat.mul_le_mul_left _ hr'
          rw [ha''o _ (by omega)]
          exact h2 r R0 t0 hr' hR0 ht0 w hw
      · rw [ha''o j (by omega)]
        exact h3 j (by omega)
    · refine ⟨i', a', hi', ?_, h1, fun r R0 t0 hr hR0 ht0 w hw ↦ ?_, fun j hj ↦ h3 j (by omega)⟩
      · unfold stack_open.basis.initial_basis_loop6_loop1.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq ht' _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hlane _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero lane) _).trans ?_
        rw [decide_eq_false hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hri : r = i.val
        · subst hri
          obtain rfl : t0 = t' := Option.some.inj (ht0.symm.trans ht)
          rw [hlaneE]
          exact ⟨fun _ ↦ h3 _ (by omega), fun h0 ↦ absurd h0 hz⟩
        · exact h2 r R0 t0 (by omega) hR0 ht0 w hw

end PcsProofs.Basis
