import PcsProofs.Basis.Lib

/-!
# A word's lowest set bit

`isolate_lowest_one` and `trailing_zeros`, which `BitFold::new` builds its subset-sum tables
with: `x & -x` is the power of two at the lowest set bit of `x`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.Basis

/-- A positive number has a lowest set bit. -/
theorem lowest_bit (x : ℕ) (hx : 0 < x) :
    ∃ t, x.testBit t = true ∧ ∀ b, b < t → x.testBit b = false := by
  have hex : ∃ i, x.testBit i = true := by
    by_contra hne
    have h0 : x = 0 := Nat.eq_of_testBit_eq fun i ↦ by
      rw [Nat.zero_testBit]
      by_contra hi
      exact hne ⟨i, by simpa using hi⟩
    omega
  refine ⟨Nat.find hex, Nat.find_spec hex, fun b hb ↦ ?_⟩
  have := Nat.find_min hex hb
  simpa using this

/-- A number with lowest set bit `t` is `2^t` times an odd number. -/
theorem odd_part (x t : ℕ) (ht : x.testBit t = true) (hlow : ∀ b, b < t → x.testBit b = false) :
    x = 2 ^ t * (2 * (x / 2 ^ t / 2) + 1) + 0 := by
  have hmod : x % 2 ^ t = 0 := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < t
    · simp [hlow i hi]
    · simp [hi]
  have hodd : x / 2 ^ t % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht
    simpa using ht
  have hdm := Nat.div_add_mod x (2 ^ t)
  have hdm2 := Nat.div_add_mod (x / 2 ^ t) 2
  rw [hmod] at hdm
  rw [hodd] at hdm2
  rw [hdm2]
  omega

/-- Bit `j` of `2^t` times an odd number. -/
theorem testBit_odd (t c j : ℕ) :
    (2 ^ t * (2 * c + 1) + 0).testBit j =
      if j < t then false else if j = t then true else c.testBit (j - t - 1) := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos t)]
  by_cases h1 : j < t
  · simp [h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j = t
    · subst h2
      simp
    · rw [ite_eq_right h2]
      obtain ⟨i, hi⟩ : ∃ i, j - t = i + 1 := ⟨j - t - 1, by omega⟩
      rw [hi, Nat.testBit_succ, Nat.add_sub_cancel]
      congr 1
      omega

/-- **`x & -x` is the power of two at the lowest set bit**, for `x` below `2^n`. -/
theorem and_neg (n x t : ℕ) (hx : x < 2 ^ n) (ht : x.testBit t = true)
    (hlow : ∀ b, b < t → x.testBit b = false) : x &&& (2 ^ n - x) = 2 ^ t := by
  have htn : t < n := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt hge)))
    rw [this] at ht
    cases ht
  have hodd := odd_part x t ht hlow
  set k := x / 2 ^ t / 2 with hk
  have hn : 2 ^ n = 2 ^ t * (2 * 2 ^ (n - t - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hkl : k < 2 ^ (n - t - 1) := by
    have h1 : 2 ^ t * (2 * k + 1) < 2 ^ t * (2 * 2 ^ (n - t - 1)) := by omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hneg : 2 ^ n - x = 2 ^ t * (2 * (2 ^ (n - t - 1) - (k + 1)) + 1) + 0 := by
    rw [hn]
    conv_lhs => rw [hodd]
    rw [Nat.add_zero, Nat.add_zero, ← Nat.mul_sub]
    congr 1
    omega
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_and, hneg, Nat.testBit_two_pow]
  conv_lhs => rw [hodd]
  rw [testBit_odd, testBit_odd, Nat.testBit_two_pow_sub_succ hkl]
  by_cases h1 : j < t
  · simp [h1, show t ≠ j by omega]
  · by_cases h2 : j = t
    · simp [h2]
    · simp only [h1, h2, show t ≠ j by omega, ↓reduceIte, decide_false]
      cases k.testBit (j - t - 1) <;> simp

/-- **`isolate_lowest_one` of a positive word**: the power of two at its lowest set bit. -/
theorem isolate_eq (v : Std.Usize) (hv : 0 < v.val) :
    ∃ low t, core.num.Usize.isolate_lowest_one v = ok low ∧ low.val = 2 ^ t ∧
      v.val.testBit t = true ∧ ∀ b, b < t → v.val.testBit b = false := by
  obtain ⟨t, ht, hlow⟩ := lowest_bit v.val hv
  refine ⟨_, t, rfl, ?_, ht, hlow⟩
  show (v.bv &&& -v.bv).toNat = 2 ^ t
  have hlt : v.bv.toNat < 2 ^ UScalarTy.Usize.numBits := v.bv.isLt
  rw [BitVec.toNat_and, BitVec.toNat_neg, Nat.mod_eq_of_lt (by
    have : 0 < v.bv.toNat := hv
    omega)]
  exact and_neg _ _ t hlt ht hlow

/-- **`trailing_zeros` of a power of two** is its exponent. -/
theorem trailing_zeros_pow (low : Std.Usize) (t : ℕ) (h : low.val = 2 ^ t) (ht : t < 32) :
    ∃ z : Std.U32, core.num.Usize.trailing_zeros low = ok z ∧ z.val = t := by
  have htb : t < UScalarTy.Usize.numBits := by
    have h32 : 32 ≤ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    omega
  have hfind : ((List.range UScalarTy.Usize.numBits).find? fun i ↦ low.val.testBit i) = some t := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [h], List.mem_range.2 htb, fun j hj ↦ ?_⟩
    simp [h, Nat.testBit_two_pow]
    omega
  refine ⟨_, rfl, ?_⟩
  rw [hfind]
  show (BitVec.ofNat 32 t).toNat = t
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

end PcsProofs.Basis
