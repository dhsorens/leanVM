import PcsProofs.Basis.TableA

/-!
# `initial_basis`: the rows of the table `A`

The loop over the lanes writes row after row into a table of zeros, so a row keeps what its
turn wrote.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **Row `l` of the table `A`**, rows of `n` entries: a point claim's entry is its scale times
its table's value on the lane, and a ring claim's 192 entries are zero where its table is zero
on the lane, else `RingWeight::apply` at the coordinate basis times that value. -/
def RowOf (lambdas : List F192) (rings : List ring_switch.RingWeight)
    (rls cls : List (alloc.vec.Vec F192)) (n : ℕ) (A : List F192) (l : ℕ) : Prop :=
  (∀ (c : ℕ) (t : alloc.vec.Vec F192), cls[c]? = some t →
    ∃ x, A[l * n + c]? = some x ∧ toE x = (es lambdas).getD c 0 * (es t.val).getD l 0) ∧
  ∀ (r : ℕ) (R : ring_switch.RingWeight) (t : alloc.vec.Vec F192),
    rings[r]? = some R → rls[r]? = some t → ∀ w, w < 192 →
    ((es t.val).getD l 0 = 0 →
      A[l * n + (cls.length + 192 * r + w)]? = some ⟨0#u64, 0#u64, 0#u64⟩) ∧
    ((es t.val).getD l 0 ≠ 0 → ∃ value y,
      toE value = RingSwitch.unitE w * (es t.val).getD l 0 ∧
      ring_switch.RingWeight.apply R value = ok y ∧
      A[l * n + (cls.length + 192 * r + w)]? = some y)

/-- A row is read from its own entries. -/
theorem RowOf.congr {lambdas : List F192} {rings : List ring_switch.RingWeight}
    {rls cls : List (alloc.vec.Vec F192)} {n : ℕ} {A B : List F192} {l : ℕ}
    (hn : n = cls.length + 192 * rings.length)
    (hAB : ∀ j, l * n ≤ j → j < l * n + n → B[j]? = A[j]?)
    (h : RowOf lambdas rings rls cls n A l) : RowOf lambdas rings rls cls n B l := by
  refine ⟨fun c t ht ↦ ?_, fun r R t hR ht w hw ↦ ?_⟩
  · have hc := (List.getElem?_eq_some_iff.mp ht).1
    rw [hAB _ (by omega) (by omega)]
    exact h.1 c t ht
  · have hr := (List.getElem?_eq_some_iff.mp hR).1
    have hmul : 192 * (r + 1) ≤ 192 * rings.length := Nat.mul_le_mul_left _ hr
    rw [hAB _ (by omega) (by omega)]
    exact h.2 r R t hR ht w hw

/-- **`initial_basis`'s loop over the lanes**: every row of the table. -/
theorem rows_build (lambdas : Slice F192) (rings : Slice ring_switch.RingWeight)
    (v : alloc.vec.Vec stack_open.basis.Ring) (rls cls : alloc.vec.Vec (alloc.vec.Vec F192))
    (n e : Std.Usize) (a : alloc.vec.Vec F192) (hlen : cls.val.length = lambdas.val.length)
    (hcl : ∀ c, c < cls.val.length → ∃ t, cls.val[c]? = some t ∧ e.val ≤ t.val.length)
    (hv : ∀ r, r < rings.val.length → ∃ G t, v.val[r]? = some G ∧
      G.first.val = cls.val.length + 192 * r ∧ rls.val[r]? = some t ∧ e.val ≤ t.val.length)
    (hn : n.val = cls.val.length + 192 * rings.val.length)
    (ha : a.val.length = e.val * n.val) (hz : ∀ x ∈ a.val, x = ⟨0#u64, 0#u64, 0#u64⟩) :
    ∃ a', stack_open.basis.initial_basis_loop6 ⟨0#u64, 0#u64, 0#u64⟩
        { start := 0#usize, «end» := e } lambdas rings v rls cls n a = ok a' ∧
      a'.val.length = a.val.length ∧
      ∀ l, l < e.val → RowOf lambdas.val rings.val rls.val cls.val n.val a'.val l := by
  unfold stack_open.basis.initial_basis_loop6
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (a' : alloc.vec.Vec F192) ↦ a'.val.length = a.val.length ∧
      (∀ l, l < i → RowOf lambdas.val rings.val rls.val cls.val n.val a'.val l) ∧
      ∀ j, i * n.val ≤ j → a'.val[j]? = a.val[j]?) _ ?_ ?_
    0#usize a (by scalar_tac) ⟨rfl, fun l hl ↦ absurd hl (by simp), fun _ _ ↦ rfl⟩
  · rintro i a' hi ⟨h1, h2, h3⟩
    have hi' : i.val = e.val := hi
    refine ⟨a', ?_, h1, fun l hl ↦ h2 l (by omega)⟩
    unfold stack_open.basis.initial_basis_loop6.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro l a' hl ⟨h1, h2, h3⟩
    obtain ⟨l', hl', hnext⟩ := Keccak256Proofs.range_next_lt l _ hl
    have hl2 : l.val < e.val := hl
    have hrow : l.val * n.val + n.val ≤ e.val * n.val := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hl2
    obtain ⟨a1, ha1, ha1l, ha1c, ha1o⟩ := row_claims lambdas cls n l a' hlen
      (fun c hc ↦ by
        obtain ⟨t, ht, hte⟩ := hcl c hc
        exact ⟨t, ht, by omega⟩) (by omega)
    obtain ⟨a2, ha2, ha2l, ha2r, ha2o⟩ := row_rings rings v rls n l a1 cls.val.length
      (fun r hr ↦ by
        obtain ⟨G, t, hG, hGf, ht, hte⟩ := hv r hr
        exact ⟨G, t, hG, hGf, ht, by omega⟩) (by omega)
    have hl'n : l'.val * n.val = l.val * n.val + n.val := by rw [hl', Nat.succ_mul]
    refine ⟨l', a2, hl', ?_, ha2l.trans (ha1l.trans h1), fun k hk ↦ ?_, fun j hj ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop6.body
      rust_run [hnext, VerifierProofs.Library.vec_len cls, ha1,
        VerifierProofs.Library.slice_len rings, ha2]
    · by_cases hkl : k = l.val
      · subst hkl
        refine ⟨fun c t ht ↦ ?_, fun r R t hR ht w hw ↦ ?_⟩
        · have hc := (List.getElem?_eq_some_iff.mp ht).1
          rw [ha2o _ (Or.inl (by omega))]
          exact ha1c c t ht
        · have hr := (List.getElem?_eq_some_iff.mp hR).1
          have hmul : 192 * (r + 1) ≤ 192 * rings.val.length := Nat.mul_le_mul_left _ hr
          obtain ⟨g1, g2⟩ := ha2r r R t hR ht w hw
          refine ⟨fun h0 ↦ ?_, g2⟩
          rw [g1 h0, ha1o _ (Or.inr (by omega)), h3 _ (by omega)]
          have hlt : l.val * n.val + (cls.val.length + 192 * r + w) < a.val.length := by omega
          rw [List.getElem?_eq_getElem hlt, hz _ (List.getElem_mem hlt)]
      · have hk' : k < l.val := by omega
        have hkn : k * n.val + n.val ≤ l.val * n.val := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hk'
        refine RowOf.congr hn (fun j _ hj2 ↦ ?_) (h2 k hk')
        rw [ha2o j (Or.inl (by omega)), ha1o j (Or.inl (by omega))]
    · rw [ha2o j (Or.inr (by omega)), ha1o j (Or.inr (by omega))]
      exact h3 j (by omega)

end PcsProofs.Basis
