module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Statement.Field

/-!
# `K` as polynomials over `GF(2)`

A word is the polynomial of its bits (`toPoly`): `xor` is the sum, the statement's carry-less
product `K.clmul` the product (`toPoly_clmul`), and `K.reduce` the reduction modulo
`x^64 + x^4 + x^3 + x + 1` (`repr_reduce`). So `K` maps into the quotient ring by an injective
map `repr` that keeps sums and products, which is how the laws of a commutative ring reach `K`.
-/

open Polynomial LeanVM.Parameters LeanVM.Fast.Field

@[expose] public section

namespace VerifierProofs.Field

/-- A bit in `GF(2)`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

/-- The polynomial of a word's bits. -/
noncomputable def toPoly {w : ℕ} (v : BitVec w) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range w, C (bit (v.getLsbD i)) * X ^ i

theorem coeff_toPoly {w : ℕ} (v : BitVec w) (k : ℕ) : (toPoly v).coeff k = bit (v.getLsbD k) := by
  rw [toPoly, finsetSum_coeff]
  by_cases hk : k < w
  · rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [Ne.symm hi]) (fun h ↦ by simp [hk] at h)]
    simp
  · rw [BitVec.getLsbD_of_ge v k (by omega)]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have : k ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [this]

theorem poly_ext {p q : (ZMod 2)[X]} (h : ∀ k, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (DFunLike.ext _ _ h)

theorem toPoly_inj {w : ℕ} {a b : BitVec w} (h : toPoly a = toPoly b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i _ ↦ bit_inj (by rw [← coeff_toPoly, ← coeff_toPoly, h])

/-- A polynomial that has the bits of a word as coefficients is the word's. -/
theorem toPoly_eq {w : ℕ} (v : BitVec w) (p : (ZMod 2)[X])
    (h : ∀ k, p.coeff k = bit (v.getLsbD k)) : toPoly v = p :=
  poly_ext fun k ↦ by rw [coeff_toPoly, h]

@[simp] theorem toPoly_zero {w : ℕ} : toPoly (0 : BitVec w) = 0 :=
  toPoly_eq _ _ fun k ↦ by simp

theorem toPoly_xor {w : ℕ} (a b : BitVec w) : toPoly (a ^^^ b) = toPoly a + toPoly b :=
  toPoly_eq _ _ fun k ↦ by simp [coeff_toPoly, bit_xor]

theorem degree_toPoly_lt {w : ℕ} (v : BitVec w) : (toPoly v).degree < w :=
  (degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ by
    rw [coeff_toPoly, BitVec.getLsbD_of_ge v m (by exact_mod_cast hm)]; rfl

/-- A shift that drops no bit is a product by a power of `X`. -/
theorem toPoly_shiftLeft {w : ℕ} (v : BitVec w) (s : ℕ)
    (h : ∀ i, w ≤ i + s → v.getLsbD i = false) : toPoly (v <<< s) = X ^ s * toPoly v :=
  toPoly_eq (v <<< s) (X ^ s * toPoly v) fun k ↦ by
    rw [coeff_X_pow_mul', coeff_toPoly, BitVec.getLsbD_shiftLeft]
    by_cases hs : s ≤ k
    · by_cases hk : k < w
      · simp [hs, hk, show ¬k < s by omega]
      · simp [hs, hk, h (k - s) (by omega)]
    · simp [hs, show k < s by omega]

/-- A 128-bit word, by halves. -/
theorem toPoly_wide (hi lo : UInt64) :
    toPoly (wide hi lo) = toPoly lo.toBitVec + X ^ 64 * toPoly hi.toBitVec :=
  toPoly_eq _ _ fun k ↦ by
    rw [coeff_add, coeff_X_pow_mul', coeff_toPoly, coeff_toPoly, getLsbD_wide]
    by_cases hk : k < 64
    · simp [hk, show ¬64 ≤ k by omega]
    · simp [hk, show 64 ≤ k by omega]

/-! ## The carry-less product is the product -/

/-- The polynomial of a word's low `n` bits. -/
noncomputable def lowPoly (a : BitVec 64) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, C (bit (a.getLsbD i)) * X ^ i

theorem lowPoly_succ (a : BitVec 64) (n : ℕ) :
    lowPoly a (n + 1) = C (bit (a.getLsbD 0)) + X * lowPoly (a >>> 1) n := by
  rw [lowPoly, Finset.sum_range_succ', lowPoly, Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [BitVec.getLsbD_ushiftRight, pow_succ, Nat.add_comm 1 i]
    ring

/-- `clmulWide` adds the product of the low `n` bits of `a` and `b`, while `b` has room. -/
theorem toPoly_clmulWide (n : ℕ) (a : BitVec 64) (b acc : BitVec 128)
    (h : ∀ i, 128 ≤ i + n → b.getLsbD i = false) :
    toPoly (clmulWide n a b acc) = toPoly acc + lowPoly a n * toPoly b := by
  induction n generalizing a b acc with
  | zero => simp [clmulWide, lowPoly]
  | succ n ih =>
    have hb : ∀ i, 128 ≤ i + n → (b <<< 1).getLsbD i = false := fun i hi ↦ by
      rw [BitVec.getLsbD_shiftLeft]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp
      · simp [h (i - 1) (by omega)]
    rw [clmulWide, ih _ _ _ hb, lowPoly_succ, toPoly_shiftLeft b 1 fun i hi ↦ h i (by omega)]
    cases a.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte, bit_false, map_zero]
      ring
    · simp only [↓reduceIte, toPoly_xor, bit_true, map_one]
      ring

/-- **The statement's carry-less product is the product of the polynomials.** -/
theorem toPoly_clmul (a b : UInt64) :
    toPoly (wide (K.clmul 64 a 0 b 0 0).1 (K.clmul 64 a 0 b 0 0).2) =
      toPoly a.toBitVec * toPoly b.toBitVec := by
  have hb : ∀ i, 128 ≤ i + 64 → (wide 0 b).getLsbD i = false := fun i hi ↦ by
    simp [getLsbD_wide, show ¬i < 64 by omega]
  rw [wide_clmul, toPoly_clmulWide 64 _ _ _ hb, wide_zero, toPoly_zero, zero_add, toPoly_wide]
  show toPoly a.toBitVec * (toPoly b.toBitVec + X ^ 64 * toPoly (0 : BitVec 64)) = _
  rw [toPoly_zero, mul_zero, add_zero]

/-! ## The reduction -/

/-- `x^64 + x^4 + x^3 + x + 1`. -/
noncomputable def modulus : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1

/-- `x^4 + x^3 + x + 1`, what `x^64` reduces to. -/
noncomputable def tail : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X + 1

theorem modulus_monic : modulus.Monic := by
  unfold modulus
  monicity!

theorem natDegree_modulus : modulus.natDegree = 64 := by
  unfold modulus
  compute_degree!

/-- `X^s` times a word: the bits that stay, and the bits pushed past `x^63`. -/
theorem toPoly_shift_split (v : BitVec 64) (s : ℕ) (hs : s ≤ 64) :
    X ^ s * toPoly v = toPoly (v <<< s) + X ^ 64 * toPoly (v >>> (64 - s)) := by
  refine poly_ext fun k ↦ ?_
  rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_toPoly, coeff_toPoly, coeff_toPoly,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h1 : k < 64
  · by_cases h2 : k < s <;> simp [h1, h2, show ¬64 ≤ k by omega, show s ≤ k ↔ ¬k < s by omega]
  · rw [show 64 - s + (k - 64) = k - s by omega]
    simp [h1, show 64 ≤ k by omega, show s ≤ k by omega]

theorem toBitVec_shl (h : UInt64) (n : UInt64) (hn : n.toNat < 64) :
    (h <<< n).toBitVec = h.toBitVec <<< n.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec,
    show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hn]

theorem toBitVec_shr (h : UInt64) (n : UInt64) (hn : n.toNat < 64) :
    (h >>> n).toBitVec = h.toBitVec >>> n.toNat := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec,
    show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hn]

/-- A word times the tail: `K.tailLow` below `x^64` and `K.tailHigh` above. -/
theorem tail_mul (h : UInt64) :
    tail * toPoly h.toBitVec =
      toPoly (K.tailLow h).toBitVec + X ^ 64 * toPoly (K.tailHigh h).toBitVec := by
  have e1 : X ^ 1 * toPoly h.toBitVec = toPoly (h.toBitVec <<< (1 : UInt64).toNat) +
      X ^ 64 * toPoly (h.toBitVec >>> (63 : UInt64).toNat) :=
    toPoly_shift_split h.toBitVec 1 (by omega)
  have e3 : X ^ 3 * toPoly h.toBitVec = toPoly (h.toBitVec <<< (3 : UInt64).toNat) +
      X ^ 64 * toPoly (h.toBitVec >>> (61 : UInt64).toNat) :=
    toPoly_shift_split h.toBitVec 3 (by omega)
  have e4 : X ^ 4 * toPoly h.toBitVec = toPoly (h.toBitVec <<< (4 : UInt64).toNat) +
      X ^ 64 * toPoly (h.toBitVec >>> (60 : UInt64).toNat) :=
    toPoly_shift_split h.toBitVec 4 (by omega)
  simp only [K.tailLow, K.tailHigh, UInt64.toBitVec_xor, toPoly_xor,
    toBitVec_shl h 1 (by decide), toBitVec_shl h 3 (by decide), toBitVec_shl h 4 (by decide),
    toBitVec_shr h 63 (by decide), toBitVec_shr h 61 (by decide), toBitVec_shr h 60 (by decide)]
  rw [tail]
  linear_combination e1 + e3 + e4

/-- The spill of a spill is empty. -/
theorem tailHigh_tailHigh (h : UInt64) : K.tailHigh (K.tailHigh h) = 0 := by
  apply UInt64.toBitVec_inj.mp
  simp only [K.tailHigh, UInt64.toBitVec_xor,
    toBitVec_shr _ 63 (by decide), toBitVec_shr _ 61 (by decide), toBitVec_shr _ 60 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega) [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge]

/-- The quotient map onto `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
noncomputable abbrev mk : (ZMod 2)[X] →+* AdjoinRoot modulus := AdjoinRoot.mk modulus

theorem mk_X_pow_64 : mk (X ^ 64) = mk tail := by
  have h : mk modulus = 0 := AdjoinRoot.mk_self
  have e : (X ^ 64 : (ZMod 2)[X]) = modulus + tail := by
    rw [modulus, tail]
    linear_combination (-(X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X])) * (CharTwo.two_eq_zero : (2 : (ZMod 2)[X]) = 0)
  rw [e, map_add, h, zero_add]

/-- **`K.reduce` is the reduction modulo the modulus.** -/
theorem mk_reduce (hi lo : UInt64) :
    mk (toPoly (K.reduce hi lo).toBitVec) = mk (toPoly (wide hi lo)) := by
  have h1 := congrArg mk (tail_mul hi)
  have h2 := congrArg mk (tail_mul (K.tailHigh hi))
  rw [tailHigh_tailHigh] at h2
  rw [show (0 : UInt64).toBitVec = 0 from rfl, toPoly_zero, mul_zero, add_zero] at h2
  simp only [map_add, map_mul, mk_X_pow_64] at h1 h2
  simp only [K.reduce, UInt64.toBitVec_xor, toPoly_xor, toPoly_wide, map_add, map_mul, mk_X_pow_64]
  rw [h1, h2]
  ring

/-! ## `K` in the quotient -/

/-- A `K` word in `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
noncomputable def repr (a : K) : AdjoinRoot modulus := mk (toPoly a.lane.toBitVec)

theorem repr_add (a b : K) : repr (a + b) = repr a + repr b := by
  show mk (toPoly (a.lane ^^^ b.lane).toBitVec) = _
  rw [UInt64.toBitVec_xor, toPoly_xor, map_add]
  rfl

theorem repr_mul (a b : K) : repr (a * b) = repr a * repr b := by
  show mk (toPoly (K.reduce _ _).toBitVec) = _
  rw [mk_reduce, toPoly_clmul, map_mul]
  rfl

theorem repr_zero : repr 0 = 0 := by
  show mk (toPoly (0 : BitVec 64)) = 0
  rw [toPoly_zero, map_zero]

theorem toPoly_one : toPoly (1 : BitVec 64) = 1 :=
  toPoly_eq _ _ fun k ↦ by
    rw [coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · simp [show k ≠ 0 by omega]

theorem repr_one : repr 1 = 1 := by
  show mk (toPoly (1 : BitVec 64)) = 1
  rw [toPoly_one, map_one]

/-- **Two `K` words with one image are equal**: a polynomial below degree 64 that the modulus
divides is zero. -/
theorem repr_inj {a b : K} (h : repr a = repr b) : a = b := by
  have hd : modulus ∣ toPoly (a.lane.toBitVec ^^^ b.lane.toBitVec) := by
    rw [toPoly_xor, ← CharTwo.sub_eq_add]
    exact AdjoinRoot.mk_eq_mk.mp h
  have h0 : toPoly (a.lane.toBitVec ^^^ b.lane.toBitVec) = 0 := by
    by_contra hne
    refine modulus_monic.not_dvd_of_degree_lt hne ?_ hd
    rw [degree_eq_natDegree modulus_monic.ne_zero, natDegree_modulus]
    exact degree_toPoly_lt _
  have hx : a.lane.toBitVec ^^^ b.lane.toBitVec = 0 := toPoly_inj (h0.trans toPoly_zero.symm)
  have hl : a.lane = b.lane := UInt64.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hx)
  cases a
  cases b
  exact congrArg K.ofLane hl

/-! ## The laws of a commutative ring of characteristic two, on `K` -/

theorem K.add_comm (a b : K) : a + b = b + a := repr_inj (by simp only [repr_add]; ring)
theorem K.add_assoc (a b c : K) : a + b + c = a + (b + c) :=
  repr_inj (by simp only [repr_add]; ring)
theorem K.zero_add (a : K) : 0 + a = a := repr_inj (by simp only [repr_add, repr_zero]; ring)
theorem K.add_zero (a : K) : a + 0 = a := repr_inj (by simp only [repr_add, repr_zero]; ring)
theorem K.add_self (a : K) : a + a = 0 := by
  show K.ofLane (a.lane ^^^ a.lane) = _
  rw [UInt64.xor_self]
  rfl
theorem K.mul_comm (a b : K) : a * b = b * a := repr_inj (by simp only [repr_mul]; ring)
theorem K.mul_assoc (a b c : K) : a * b * c = a * (b * c) :=
  repr_inj (by simp only [repr_mul]; ring)
theorem K.one_mul (a : K) : 1 * a = a := repr_inj (by simp only [repr_mul, repr_one]; ring)
theorem K.mul_one (a : K) : a * 1 = a := repr_inj (by simp only [repr_mul, repr_one]; ring)
theorem K.zero_mul (a : K) : 0 * a = 0 := repr_inj (by simp only [repr_mul, repr_zero]; ring)
theorem K.mul_zero (a : K) : a * 0 = 0 := repr_inj (by simp only [repr_mul, repr_zero]; ring)
theorem K.mul_add (a b c : K) : a * (b + c) = a * b + a * c :=
  repr_inj (by simp only [repr_mul, repr_add]; ring)
theorem K.add_mul (a b c : K) : (a + b) * c = a * c + b * c :=
  repr_inj (by simp only [repr_mul, repr_add]; ring)

/-- `K` as a commutative ring, on the statement's operations: what lets `ring` close an identity
of `K`. Negation is the identity (`K.add_self`). -/
@[reducible] def K.commRing : CommRing K :=
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_self K.mul_assoc K.mul_comm K.one_mul
    K.mul_add

/-! ## The inverse -/

theorem repr_powTwoPow (a : K) (k : ℕ) : repr (K.powTwoPow a k) = repr a ^ 2 ^ k := by
  induction k generalizing a with
  | zero => simp [K.powTwoPow]
  | succ k ih => rw [K.powTwoPow, ih, repr_mul, ← pow_two, ← pow_mul, pow_succ']

/-- The statement's inverse is the power `2^64 - 2`, at zero too. -/
theorem repr_inv (a : K) : repr a⁻¹ = repr a ^ 18446744073709551614 := by
  show repr (K.inv a) = _
  unfold K.inv
  split
  · next h => rw [h, repr_zero, zero_pow (by norm_num)]
  · simp only [repr_mul, repr_powTwoPow]
    ring

end VerifierProofs.Field

end
