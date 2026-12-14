module

public import VerifierProofs.Field.Poly
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The Rust carry-less product

`clmul_low` multiplies integers: with both operands split into the four classes of their bit
positions modulo 4 (`cls`), a class product is a number in base 16 whose digit `m` counts the
pairs of set bits at distance `m` (`clsPoly`, over `ℕ`). Below bit 64 a digit counts at most 16
pairs, and only the last one can reach 16, so no digit carries into the next and its low bit is
the parity: the coefficient of the product over `GF(2)` (`bit_clmulLow`). The high half is the
low half of the reversed operands (`toPoly_clmulBits`), and `spread` is the square
(`toPoly_spreadBits`).
-/

open Polynomial LeanVM.Parameters LeanVM.Fast.Field

@[expose] public section

namespace VerifierProofs.Field

/-! ## Numbers in base 16 -/

/-- Below a digit that carries, the digits of a polynomial's value at 16 are its coefficients. -/
theorem eval_digits (P : ℕ[X]) (M : ℕ) (h : ∀ m < M, P.coeff m < 16) :
    ∃ Q, P.eval 16 / 16 ^ M = P.coeff M + 16 * Q := by
  induction M generalizing P with
  | zero =>
    refine ⟨P.divX.eval 16, ?_⟩
    conv_lhs => rw [← divX_mul_X_add P]
    simp [Nat.mul_comm, Nat.add_comm]
  | succ M ih =>
    obtain ⟨Q, hQ⟩ := ih P.divX fun m hm ↦ by rw [coeff_divX]; exact h (m + 1) (by omega)
    refine ⟨Q, ?_⟩
    rw [← coeff_divX, ← hQ, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    have h0 := h 0 (by omega)
    conv_lhs => rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    omega

/-- The parity of a digit no lower digit carries into. -/
theorem testBit_eval (P : ℕ[X]) (M : ℕ) (h : ∀ m < M, P.coeff m < 16) :
    (P.eval 16).testBit (4 * M) = (P.coeff M).testBit 0 := by
  obtain ⟨Q, hQ⟩ := eval_digits P M h
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_mul,
    show 2 ^ 4 = 16 from rfl, hQ]
  congr 1
  simp only [pow_zero, Nat.div_one, eq_iff_iff]
  omega

/-- The bits of a number whose digits in base 16 are 0 or 1. -/
theorem testBit_eval_of_le_one (P : ℕ[X]) (h : ∀ m, P.coeff m ≤ 1) (k : ℕ) :
    (P.eval 16).testBit k = decide (k % 4 = 0 ∧ P.coeff (k / 4) = 1) := by
  obtain ⟨Q, hQ⟩ := eval_digits P (k / 4) fun m _ ↦ by have := h m; omega
  have hc := h (k / 4)
  have hk : (2 : ℕ) ^ k = 16 ^ (k / 4) * 2 ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
    norm_num
  rw [Nat.testBit_eq_decide_div_mod_eq, hk, ← Nat.div_div_eq_div_mul, hQ]
  congr 1
  have hr : k % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize k % 4 = r at hr ⊢
  generalize P.coeff (k / 4) = c at hc ⊢
  clear hk hQ
  interval_cases r <;>
    simp only [eq_iff_iff, pow_zero, pow_one, Nat.reducePow, Nat.div_one, true_and,
      OfNat.ofNat_ne_zero, one_ne_zero, false_and, iff_false] <;>
    omega

/-! ## The classes of bit positions -/

/-- Every fourth bit, from bit 0. -/
def M0 : BitVec 64 := 0x1111111111111111#64

/-- The bits of `a` at the positions `c` modulo 4. -/
def cls (a : BitVec 64) (c : ℕ) : BitVec 64 := a &&& M0 <<< c

theorem getLsbD_M0 (k : ℕ) : M0.getLsbD k = decide (k < 64 ∧ k % 4 = 0) := by
  by_cases hk : k < 64
  · have h : ∀ j, j < 64 → M0.getLsbD j = decide (j % 4 = 0) := by decide
    rw [h k hk]
    simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge M0 k (by omega)]

theorem getLsbD_cls (a : BitVec 64) (c k : ℕ) :
    (cls a c).getLsbD k = (a.getLsbD k && decide (c ≤ k ∧ (k - c) % 4 = 0)) := by
  rw [cls, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, getLsbD_M0]
  by_cases hk : k < 64
  · by_cases hc : c ≤ k
    · simp [hk, hc, show ¬k < c by omega, show k - c < 64 by omega]
    · simp [hc, show k < c by omega]
  · simp [BitVec.getLsbD_of_ge a k (by omega)]

/-- A class as a number in base 16: digit `p` is the bit at `c + 4 p`. -/
noncomputable def clsPoly (a : BitVec 64) (c : ℕ) : ℕ[X] :=
  ∑ p ∈ Finset.range 16, C (a.getLsbD (c + 4 * p)).toNat * X ^ p

theorem coeff_clsPoly (a : BitVec 64) (c p : ℕ) :
    (clsPoly a c).coeff p = (a.getLsbD (c + 4 * p)).toNat := by
  rw [clsPoly, finsetSum_coeff]
  by_cases hp : p < 16
  · rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [Ne.symm hi]) (fun h ↦ by simp [hp] at h)]
    simp
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have : p ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [this]

theorem coeff_clsPoly_le (a : BitVec 64) (c p : ℕ) : (clsPoly a c).coeff p ≤ 1 := by
  rw [coeff_clsPoly]
  exact Bool.toNat_le _

/-- The class, as a number. -/
theorem toNat_cls (a : BitVec 64) (c : ℕ) :
    (cls a c).toNat = 2 ^ c * (clsPoly a c).eval 16 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [BitVec.testBit_toNat, getLsbD_cls, Nat.testBit_two_pow_mul,
    testBit_eval_of_le_one _ (coeff_clsPoly_le a c), coeff_clsPoly]
  by_cases hc : c ≤ k
  · by_cases h4 : (k - c) % 4 = 0
    · rw [show c + 4 * ((k - c) / 4) = k by omega]
      cases a.getLsbD k <;> simp [hc, h4]
    · simp [h4]
  · simp [hc]

/-- A coefficient of a product of two classes counts pairs, at most one per index below it. -/
theorem coeff_clsPoly_mul_le (a b : BitVec 64) (i j m : ℕ) :
    (clsPoly a i * clsPoly b j).coeff m ≤ m + 1 := by
  rw [coeff_mul]
  calc ∑ x ∈ Finset.antidiagonal m, (clsPoly a i).coeff x.1 * (clsPoly b j).coeff x.2
      ≤ ∑ _x ∈ Finset.antidiagonal m, 1 := Finset.sum_le_sum fun x _ ↦
        Nat.mul_le_mul (coeff_clsPoly_le a i x.1) (coeff_clsPoly_le b j x.2)
    _ = m + 1 := by simp

/-- A natural number in `GF(2)` is its parity. -/
theorem natCast_eq_bit (n : ℕ) : (n : ZMod 2) = bit (n.testBit 0) := by
  rw [← Nat.mod_add_div n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    (CharTwo.two_eq_zero : (2 : ZMod 2) = 0), zero_mul, add_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [h, Nat.testBit_eq_decide_div_mod_eq]

/-- **A bit of a class product, below bit 64, is the parity of its digit.** -/
theorem bit_cls_mul (a b : BitVec 64) (i j k : ℕ) (hi : i < 4) (hj : j < 4) (hk : k < 64)
    (hm : (i + j) % 4 = k % 4) :
    bit ((cls a i * cls b j).getLsbD k) =
      if i + j ≤ k then (((clsPoly a i * clsPoly b j).coeff ((k - (i + j)) / 4) : ℕ) : ZMod 2)
      else 0 := by
  have hv : (cls a i).toNat * (cls b j).toNat =
      2 ^ (i + j) * (clsPoly a i * clsPoly b j).eval 16 := by
    rw [toNat_cls, toNat_cls, eval_mul, pow_add]
    ring
  rw [← BitVec.testBit_toNat, BitVec.toNat_mul, Nat.testBit_mod_two_pow, hv,
    Nat.testBit_two_pow_mul]
  by_cases hle : i + j ≤ k
  · have h4 : k - (i + j) = 4 * ((k - (i + j)) / 4) := by omega
    simp only [hle, ↓reduceIte]
    rw [natCast_eq_bit, h4, testBit_eval _ _ fun m hm ↦
      lt_of_le_of_lt (coeff_clsPoly_mul_le a b i j m) (by omega), ← h4]
    simp [hk]
  · simp [hle]

/-! ## The product over `GF(2)`, by classes -/

theorem natCast_toNat (b : Bool) : ((b.toNat : ℕ) : ZMod 2) = bit b := by
  cases b <;> simp

/-- A class over `GF(2)`, its bits four apart again. -/
noncomputable def clsF2 (a : BitVec 64) (c : ℕ) : (ZMod 2)[X] :=
  X ^ c * expand (ZMod 2) 4 ((clsPoly a c).map (Nat.castRingHom (ZMod 2)))

/-- A word is the sum of its four classes. -/
theorem toPoly_eq_sum_cls (a : BitVec 64) : toPoly a = ∑ c ∈ Finset.range 4, clsF2 a c := by
  refine toPoly_eq a _ fun k ↦ ?_
  have hlt : k % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [finsetSum_coeff, Finset.sum_eq_single (k % 4)]
  · rw [clsF2, coeff_X_pow_mul', coeff_expand (by omega), coeff_map, coeff_clsPoly,
      show k % 4 + 4 * ((k - k % 4) / 4) = k by omega]
    simp [Nat.mod_le, show 4 ∣ k - k % 4 by omega, natCast_toNat]
  · intro c hc hne
    have := Finset.mem_range.mp hc
    rw [clsF2, coeff_X_pow_mul', coeff_expand (by omega)]
    by_cases h1 : c ≤ k
    · simp [show ¬4 ∣ k - c by omega]
    · simp [h1]
  · exact fun h ↦ absurd (Finset.mem_range.mpr hlt) h

/-- **A coefficient of the product below `x^64`**: one class product for each class of `a`. -/
theorem coeff_mul_cls (a b : BitVec 64) (k : ℕ) (hk : k < 64) :
    (toPoly a * toPoly b).coeff k =
      ∑ i ∈ Finset.range 4, bit ((cls a i * cls b ((k % 4 + 4 - i) % 4)).getLsbD k) := by
  rw [toPoly_eq_sum_cls a, toPoly_eq_sum_cls b, Finset.sum_mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.mp hi
  have hterm (j : ℕ) : clsF2 a i * clsF2 b j = X ^ (i + j) * expand (ZMod 2) 4
      ((clsPoly a i * clsPoly b j).map (Nat.castRingHom (ZMod 2))) := by
    rw [clsF2, clsF2, Polynomial.map_mul, map_mul, pow_add]
    ring
  have hj : (k % 4 + 4 - i) % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [finsetSum_coeff, Finset.sum_eq_single ((k % 4 + 4 - i) % 4)]
  · rw [hterm, coeff_X_pow_mul', coeff_expand (by omega), coeff_map,
      bit_cls_mul a b i _ k hi hj hk (by omega)]
    by_cases hle : i + (k % 4 + 4 - i) % 4 ≤ k
    · simp [hle, show 4 ∣ k - (i + (k % 4 + 4 - i) % 4) by omega]
    · simp [hle]
  · intro j hj' hne
    have := Finset.mem_range.mp hj'
    rw [hterm, coeff_X_pow_mul', coeff_expand (by omega)]
    by_cases h1 : i + j ≤ k
    · simp [show ¬4 ∣ k - (i + j) by omega]
    · simp [h1]
  · exact fun h ↦ absurd (Finset.mem_range.mpr hj) h

/-! ## `clmul_low` -/

/-- The sum of the class products that land in the class `c`. -/
def zc (a b : BitVec 64) (c : ℕ) : BitVec 64 :=
  cls a 0 * cls b ((c + 4 - 0) % 4) ^^^ cls a 1 * cls b ((c + 4 - 1) % 4) ^^^
    cls a 2 * cls b ((c + 4 - 2) % 4) ^^^ cls a 3 * cls b ((c + 4 - 3) % 4)

/-- `clmul_low`, on bit vectors. -/
def clmulLow (a b : BitVec 64) : BitVec 64 :=
  cls (zc a b 0) 0 ||| cls (zc a b 1) 1 ||| cls (zc a b 2) 2 ||| cls (zc a b 3) 3

/-- **`clmul_low`'s bits are the coefficients of the product below `x^64`.** -/
theorem bit_clmulLow (a b : BitVec 64) (k : ℕ) (hk : k < 64) :
    bit ((clmulLow a b).getLsbD k) = (toPoly a * toPoly b).coeff k := by
  have e (c : ℕ) (hc : c < 4) : decide (c ≤ k ∧ (k - c) % 4 = 0) = decide (k % 4 = c) :=
    decide_eq_decide.mpr (by omega)
  have hr : k % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [coeff_mul_cls a b k hk]
  simp only [clmulLow, BitVec.getLsbD_or, getLsbD_cls, e 0 (by omega), e 1 (by omega),
    e 2 (by omega), e 3 (by omega)]
  generalize k % 4 = r at hr ⊢
  interval_cases r <;>
    simp [zc, Finset.sum_range_succ, bit_xor, BitVec.getLsbD_xor, add_assoc]

/-! ## The high half, by reversal -/

theorem natDegree_toPoly_le (a : BitVec 64) : (toPoly a).natDegree ≤ 63 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [coeff_toPoly, BitVec.getLsbD_of_ge a N (by omega)]
    rfl

theorem toPoly_reverse (a : BitVec 64) : toPoly a.reverse = reflect 63 (toPoly a) :=
  toPoly_eq _ _ fun k ↦ by
    rw [coeff_reflect, coeff_toPoly, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    by_cases hk : k ≤ 63
    · rw [revAt_le hk]
      simp [show k < 64 by omega]
    · rw [revAt_eq_self_of_lt (by omega), BitVec.getLsbD_of_ge a k (by omega)]
      simp [show ¬k < 64 by omega]

/-- `clmul`, on bit vectors: the high half is the low half of the reversed operands, reversed. -/
def clmulBits (a b : BitVec 64) : BitVec 128 :=
  BitVec.setWidth 128 ((clmulLow a.reverse b.reverse).reverse >>> 1) <<< 64 |||
    BitVec.setWidth 128 (clmulLow a b)

/-- **`clmul` is the product of the polynomials.** -/
theorem toPoly_clmulBits (a b : BitVec 64) : toPoly (clmulBits a b) = toPoly a * toPoly b := by
  refine toPoly_eq _ _ fun k ↦ ?_
  have hdeg : (toPoly a * toPoly b).natDegree ≤ 126 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_toPoly_le a) (natDegree_toPoly_le b))
  rw [clmulBits, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD]
  by_cases h1 : k < 64
  · rw [← bit_clmulLow a b k h1]
    simp [h1, show k < 128 by omega]
  · by_cases h2 : k < 127
    · have hrev : (toPoly a * toPoly b).coeff k =
          (toPoly a.reverse * toPoly b.reverse).coeff (126 - k) := by
        rw [toPoly_reverse, toPoly_reverse,
          ← reflect_mul _ _ (natDegree_toPoly_le a) (natDegree_toPoly_le b), coeff_reflect,
          revAt_le (by omega), show 126 - (126 - k) = k by omega]
      rw [hrev, ← bit_clmulLow _ _ _ (by omega : 126 - k < 64),
        BitVec.getLsbD_of_ge (clmulLow a b) k (by omega),
        show 64 - 1 - (1 + (k - 64)) = 126 - k by omega]
      simp [h1, show k < 128 by omega, show 1 + (k - 64) < 64 by omega, show k - 64 < 128 by omega]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        BitVec.getLsbD_of_ge (clmulLow a b) k (by omega)]
      by_cases h3 : k < 128
      · simp [show ¬1 + (k - 64) < 64 by omega]
      · simp [h3]

/-- **`clmul` is the statement's carry-less product.** -/
theorem clmulBits_eq (a b : UInt64) :
    clmulBits a.toBitVec b.toBitVec =
      wide (K.clmul 64 a 0 b 0 0).1 (K.clmul 64 a 0 b 0 0).2 :=
  toPoly_inj (by rw [toPoly_clmulBits, toPoly_clmul])

/-! ## `spread` -/

/-- One step of `spread`: every block of `2 B` bits keeps its low half and receives the high
half of the block below. -/
def spreadStep (x : BitVec 128) (B : ℕ) (m : BitVec 128) : BitVec 128 := (x ||| x <<< B) &&& m

/-- `spread`, on bit vectors. -/
def spreadBits (a : BitVec 64) : BitVec 128 :=
  let x := BitVec.setWidth 128 a
  let x := spreadStep x 32 0x00000000FFFFFFFF00000000FFFFFFFF#128
  let x := spreadStep x 16 0x0000FFFF0000FFFF0000FFFF0000FFFF#128
  let x := spreadStep x 8 0x00FF00FF00FF00FF00FF00FF00FF00FF#128
  let x := spreadStep x 4 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F#128
  let x := spreadStep x 2 0x33333333333333333333333333333333#128
  spreadStep x 1 0x55555555555555555555555555555555#128

/-- The bits of `a` in blocks of `B`, every other block empty. -/
def Spread (a : BitVec 64) (B : ℕ) (x : BitVec 128) : Prop :=
  ∀ k < 128, x.getLsbD k = (decide (k % (2 * B) < B) && a.getLsbD (k / (2 * B) * B + k % (2 * B)))

/-- `omega`, for each of the block sizes `h` lists. -/
local macro "omega_blocks" h:ident : tactic =>
  `(tactic| (rcases $h:ident with h | h | h | h | h | h <;> subst h <;> omega))

/-- A step halves the blocks. -/
theorem spread_step (a : BitVec 64) (B : ℕ) (hB : B ∈ [32, 16, 8, 4, 2, 1]) (x m : BitVec 128)
    (hm : ∀ k < 128, m.getLsbD k = decide (k % (2 * B) < B)) (h : Spread a (2 * B) x) :
    Spread a B (spreadStep x B m) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  have hx := h k hk
  have hx' := h (k - B) (by omega)
  rw [spreadStep, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hm k hk, hx,
    hx']
  by_cases h1 : k % (2 * B) < B
  · by_cases h2 : k % (2 * (2 * B)) < 2 * B
    · -- The low half of a block of `4 B`: the bit stays, and nothing lands on it.
      have h3 : decide (k < B) = true ∨ decide ((k - B) % (2 * (2 * B)) < 2 * B) = false := by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        omega_blocks hB
      have h4 : k / (2 * (2 * B)) * (2 * B) + k % (2 * (2 * B)) = k / (2 * B) * B + k % (2 * B) := by
        omega_blocks hB
      rw [h4]
      rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
    · -- The high half: empty, and it receives the bit `B` below.
      have h3 : ¬k < B := by omega_blocks hB
      have h4 : (k - B) % (2 * (2 * B)) < 2 * B := by omega_blocks hB
      have h5 : (k - B) / (2 * (2 * B)) * (2 * B) + (k - B) % (2 * (2 * B)) =
          k / (2 * B) * B + k % (2 * B) := by omega_blocks hB
      rw [h5]
      simp [h1, h2, h3, h4, hk]
  · simp [h1]

theorem spread_spreadBits (a : BitVec 64) : Spread a 1 (spreadBits a) := by
  have h0 : Spread a 64 (BitVec.setWidth 128 a) := fun k hk ↦ by
    rw [BitVec.getLsbD_setWidth]
    by_cases h : k < 64
    · simp [hk, show k % 128 = k by omega, show k / 128 = 0 by omega, h]
    · simp [hk, show k % 128 = k by omega, h, BitVec.getLsbD_of_ge a k (by omega)]
  refine spread_step a 1 (by simp) _ _ (by decide) ?_
  refine spread_step a 2 (by simp) _ _ (by decide) ?_
  refine spread_step a 4 (by simp) _ _ (by decide) ?_
  refine spread_step a 8 (by simp) _ _ (by decide) ?_
  refine spread_step a 16 (by simp) _ _ (by decide) ?_
  exact spread_step a 32 (by simp) _ _ (by decide) h0

/-- **`spread` is the square of the polynomial.** -/
theorem toPoly_spreadBits (a : BitVec 64) : toPoly (spreadBits a) = toPoly a * toPoly a := by
  rw [← pow_two, ← ZMod.expand_card]
  refine toPoly_eq _ _ fun k ↦ ?_
  rw [coeff_expand (by omega), coeff_toPoly]
  by_cases hk : k < 128
  · rw [spread_spreadBits a k hk]
    by_cases h2 : k % 2 = 0
    · simp [h2, show 2 ∣ k by omega]
    · simp [show ¬2 ∣ k by omega, show ¬k % 2 < 1 by omega]
  · rw [BitVec.getLsbD_of_ge _ k (by omega), BitVec.getLsbD_of_ge a (k / 2) (by omega)]
    simp

/-- **`spread` is the statement's carry-less square.** -/
theorem spreadBits_eq (a : UInt64) :
    spreadBits a.toBitVec = wide (K.clmul 64 a 0 a 0 0).1 (K.clmul 64 a 0 a 0 0).2 :=
  toPoly_inj (by rw [toPoly_spreadBits, toPoly_clmul])

end VerifierProofs.Field

end
