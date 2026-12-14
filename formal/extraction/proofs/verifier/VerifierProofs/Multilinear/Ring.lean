import VerifierProofs.Field.Poly

/-!
# `E` is a commutative ring

The statement's `E` (`formal/Statement/Field.lean`) with its own sum and product is a commutative
ring, from `K`'s laws (`VerifierProofs/Field/Poly.lean`): the product is the one of
`K[y]/(y^3 - y - 1)`. And the statement's powers, by squaring, at the exponents the verifier
uses: `2`, and `2^k` as `k` squarings.

`E.commRing` is a local instance where `ring` is wanted, never a global one: the statement's
`x ^ n` is `E.pow`, not the instance's.
-/

open LeanVM.Parameters

namespace VerifierProofs.Multilinear

attribute [local instance] VerifierProofs.Field.K.commRing

theorem E.add_def (x y : E) : x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := rfl

theorem E.mul_def (x y : E) : x * y =
    ⟨x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1),
      x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2,
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2⟩ := rfl

theorem E.zero_def : (0 : E) = ⟨0, 0, 0⟩ := rfl

theorem E.one_def : (1 : E) = ⟨1, 0, 0⟩ := rfl

theorem E.neg_def (x : E) : -x = x := rfl

/-- `E` is a commutative ring under the statement's operations. -/
@[reducible] def E.commRing : CommRing E :=
  CommRing.ofMinimalAxioms
    (fun x y z ↦ by simp only [E.add_def, E.ofLimbs.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun x ↦ by simp only [E.add_def, E.zero_def, zero_add])
    (fun x ↦ by
      simp only [E.add_def, E.zero_def, E.neg_def, VerifierProofs.Field.K.add_self])
    (fun x y z ↦ by simp only [E.mul_def, E.ofLimbs.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun x y ↦ by simp only [E.mul_def, E.ofLimbs.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun x ↦ by simp [E.mul_def, E.one_def])
    (fun x y z ↦ by
      simp only [E.mul_def, E.add_def, E.ofLimbs.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)

attribute [local instance] E.commRing

/-- In characteristic two. -/
theorem E.add_self (x : E) : x + x = 0 := by
  simp only [E.add_def, E.zero_def, VerifierProofs.Field.K.add_self]

/-- The power as a product, one factor at a time. -/
def E.npow (x : E) : ℕ → E
  | 0 => 1
  | n + 1 => E.npow x n * x

theorem E.npow_add (x : E) (m n : ℕ) : E.npow x (m + n) = E.npow x m * E.npow x n := by
  induction n with
  | zero => simp [E.npow]
  | succ n ih => rw [← Nat.add_assoc, E.npow, ih, E.npow]; ring

theorem E.npow_sq (x : E) (k : ℕ) : E.npow (x * x) k = E.npow x (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E.npow, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, E.npow, E.npow]; ring

/-- The statement's power by squaring is the product it accumulates. -/
theorem powBySquaring_eq (fuel : ℕ) (b : E) (n : ℕ) (acc : E) (h : n ≤ fuel) :
    powBySquaring fuel b n acc = acc * E.npow b n := by
  induction fuel generalizing b n acc with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [powBySquaring, E.npow]
  | succ fuel ih =>
    rw [powBySquaring]
    split_ifs with h0 h1
    · subst h0; simp [E.npow]
    · rw [ih _ _ _ (by omega), E.npow_sq]
      conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, E.npow]
      ring
    · rw [ih _ _ _ (by omega), E.npow_sq]
      conv_rhs => rw [show n = 2 * (n / 2) by omega]

/-- The statement's power `x ^ n`, which is `E.pow x n`, is the product of that many factors. -/
theorem E.pow_eq (x : E) (n : ℕ) : E.pow x n = E.npow x n := by
  rw [E.pow, powBySquaring_eq _ _ _ _ le_rfl, one_mul]

theorem E.pow_one (x : E) : E.pow x 1 = x := by
  rw [E.pow_eq, E.npow, E.npow, one_mul]

theorem E.pow_two (x : E) : E.pow x 2 = x * x := by
  rw [E.pow_eq, E.npow, E.npow, E.npow, one_mul]

/-- One more squaring doubles the exponent. -/
theorem E.pow_two_pow_succ (x : E) (k : ℕ) :
    E.pow x (2 ^ (k + 1)) = E.pow x (2 ^ k) * E.pow x (2 ^ k) := by
  rw [E.pow_eq, E.pow_eq, ← E.npow_add]
  congr 1
  omega

end VerifierProofs.Multilinear
