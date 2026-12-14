import VerifierProofs.Field.Bits

/-!
# `E` as a commutative ring, and words as sums of windows

The laws of a commutative ring on `E`, limb by limb from `K`'s
(`VerifierProofs/Field/Poly.lean`), and what `Scaled` rests on: the powers of `x` are the words
with one bit (`gpow_eq`), and a word splits into a low part and the bits above it
(`ofBits_split`), so a product by a word is a sum of products by its windows.
-/

open LeanVM.Parameters

namespace VerifierProofs.Field

attribute [local instance] K.commRing

/-! ## The laws of a commutative ring, on `E` -/

theorem E.mul_def (x y : E) : x * y =
    ⟨x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1),
      x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2,
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2⟩ := rfl

theorem E.add_def (x y : E) : x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := rfl

theorem E.zero_def : (0 : E) = ⟨0, 0, 0⟩ := rfl

theorem E.one_def : (1 : E) = ⟨1, 0, 0⟩ := rfl

theorem E.limbs_eq {a0 a1 a2 b0 b1 b2 : K} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    E.ofLimbs a0 a1 a2 = E.ofLimbs b0 b1 b2 := by
  rw [h0, h1, h2]

/-- Characteristic two. -/
theorem K.two : (2 : K) = 0 := by
  rw [← one_add_one_eq_two]
  exact K.add_self 1

theorem E.add_assoc (a b c : E) : a + b + c = a + (b + c) := by
  simp only [E.add_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.zero_add (a : E) : 0 + a = a := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [E.add_def, E.zero_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.add_self (a : E) : a + a = 0 := by
  simp only [E.add_def, E.zero_def]
  exact E.limbs_eq (K.add_self _) (K.add_self _) (K.add_self _)

theorem E.mul_assoc (a b c : E) : a * b * c = a * (b * c) := by
  simp only [E.mul_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.mul_comm (a b : E) : a * b = b * a := by
  simp only [E.mul_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.one_mul (a : E) : 1 * a = a := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [E.mul_def, E.one_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.mul_add (a b c : E) : a * (b + c) = a * b + a * c := by
  simp only [E.mul_def, E.add_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-- `E` as a commutative ring, on the statement's operations. Negation is the identity
(`E.add_self`). -/
@[reducible] def E.commRing : CommRing E :=
  CommRing.ofMinimalAxioms E.add_assoc E.zero_add E.add_self E.mul_assoc E.mul_comm E.one_mul
    E.mul_add

attribute [local instance] E.commRing

/-! ## `K` in `E`, and the two variables -/

theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := by
  simp only [ofK, E.add_def]
  refine E.limbs_eq rfl ?_ ?_ <;> ring

theorem ofK_zero : ofK 0 = 0 := rfl

theorem ofK_one : ofK 1 = 1 := rfl

theorem ofK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := by
  simp only [ofK, E.mul_def]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-- `y`. -/
def Y : E := ⟨0, 1, 0⟩

/-- The product by `x`, limb by limb. -/
theorem mulX_eq (e : E) : (⟨e.c0 * g, e.c1 * g, e.c2 * g⟩ : E) = e * ofK g := by
  simp only [E.mul_def, ofK]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-- The product by `y`, with `y^3 = y + 1`. -/
theorem mulY_eq (e : E) : (⟨e.c2, e.c0 + e.c2, e.c1⟩ : E) = e * Y := by
  simp only [E.mul_def, Y]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-- The powers of `y`. -/
def ypow : ℕ → E
  | 0 => 1
  | t + 1 => ypow t * Y

/-- A word of `E` by its limbs. -/
theorem E.eq_limbs (a : E) :
    a = ypow 0 * ofK a.c0 + ypow 1 * ofK a.c1 + ypow 2 * ofK a.c2 := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [ypow, Y, E.mul_def, E.add_def, E.one_def, ofK]
  refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-! ## Words by their bits -/

/-- The powers of `x`. -/
def gpow : ℕ → K
  | 0 => 1
  | k + 1 => gpow k * g

theorem ofBits_two_pow (k : ℕ) :
    K.ofBits (2 ^ k) = K.ofLane (UInt64.ofBitVec (1#64 <<< k)) := by
  refine congrArg K.ofLane (UInt64.toBitVec_inj.mp ?_)
  show BitVec.ofNat 64 (2 ^ k) = 1#64 <<< k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (1#64).toNat = 1 from rfl, Nat.one_mul]

theorem getLsbD_one_shiftLeft (k i : ℕ) (hi : i < 64) :
    (1#64 <<< k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : i < k
  · simp [h, hi, show i ≠ k by omega]
  · simp [h, hi, show (i - k = 0) ↔ i = k by omega]

/-- **The powers of `x` below `x^64` are the words with one bit.** -/
theorem gpow_eq (k : ℕ) (hk : k < 64) : gpow k = K.ofBits (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gpow, ih (by omega), ofBits_two_pow, ofBits_two_pow, ← timesX_eq]
    refine congrArg K.ofLane (congrArg UInt64.ofBitVec ?_)
    have h63 : (1#64 <<< k) >>> 63 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      simp [show ¬63 + i < k by omega, show ¬63 + i - k = 0 by omega]
    rw [h63]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_one_shiftLeft _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      getLsbD_one_shiftLeft _ _ (by omega)]
    by_cases h0 : i < 1
    · simp [h0, hi, show i ≠ k + 1 by omega]
    · simp [h0, hi, show (i - 1 = k) ↔ i = k + 1 by omega]

/-- **A word is its low `k` bits plus the bits above them.** -/
theorem ofBits_split (k hi lo : ℕ) (h : lo < 2 ^ k) :
    K.ofBits (2 ^ k * hi + lo) = K.ofBits (2 ^ k * hi) + K.ofBits lo := by
  show _ = K.ofLane (UInt64.ofNat (2 ^ k * hi) ^^^ UInt64.ofNat lo)
  refine congrArg K.ofLane (UInt64.toBitVec_inj.mp ?_)
  show BitVec.ofNat 64 (2 ^ k * hi + lo) = BitVec.ofNat 64 (2 ^ k * hi) ^^^ BitVec.ofNat 64 lo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have h0 := Nat.testBit_two_pow_mul_add hi h i
  have h1 := Nat.testBit_two_pow_mul_add hi (Nat.two_pow_pos k) i
  rw [Nat.add_zero] at h1
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, hi', decide_true, Bool.true_and, h0, h1,
    Nat.zero_testBit]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega : k ≤ i)))]

/-- The word of a Rust `u64`. -/
theorem ofBits_toNat (v : BitVec 64) : K.ofBits v.toNat = K.ofLane (UInt64.ofBitVec v) := by
  refine congrArg K.ofLane (UInt64.toBitVec_inj.mp ?_)
  show BitVec.ofNat 64 v.toNat = v
  simp

/-! ## The windows of `Scaled` -/

/-- **A table entry from the one below it**: in the window `w`, the entry of `2^b + j` is the
entry of `j` plus the power `x^(6 w + b)`. -/
theorem window_entry (M : E) (w b j : ℕ) (hj : j < 2 ^ b)
    (h : (2 ^ b + j) * 2 ^ (6 * w) < 2 ^ 64) :
    M * ofK (K.ofBits ((2 ^ b + j) * 2 ^ (6 * w))) =
      M * ofK (K.ofBits (j * 2 ^ (6 * w))) + M * ofK (gpow (6 * w + b)) := by
  have hk : 6 * w + b < 64 := by
    by_contra hge
    have : 2 ^ 64 ≤ 2 ^ (6 * w + b) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_add] at this
    nlinarith [Nat.two_pow_pos (6 * w), Nat.two_pow_pos b]
  have hlo : j * 2 ^ (6 * w) < 2 ^ (6 * w + b) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (6 * w))]
    exact Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos _)
  have e : (2 ^ b + j) * 2 ^ (6 * w) = 2 ^ (6 * w + b) * 1 + j * 2 ^ (6 * w) := by
    rw [Nat.pow_add]
    ring
  rw [e, ofBits_split _ _ _ hlo, Nat.mul_one, ← gpow_eq _ hk, ofK_add]
  ring

/-- **A word from its windows**: the low `6 w + 6` bits are the low `6 w` bits plus the window
`w`. -/
theorem window_sum (M : E) (a w : ℕ) :
    M * ofK (K.ofBits (a % 2 ^ (6 * w))) + M * ofK (K.ofBits (a / 2 ^ (6 * w) % 64 * 2 ^ (6 * w))) =
      M * ofK (K.ofBits (a % 2 ^ (6 * (w + 1)))) := by
  have e : a % 2 ^ (6 * (w + 1)) = 2 ^ (6 * w) * (a / 2 ^ (6 * w) % 64) + a % 2 ^ (6 * w) := by
    rw [show 6 * (w + 1) = 6 * w + 6 by ring, Nat.pow_add, Nat.mod_mul]
    ring
  rw [e, ofBits_split _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)), ofK_add,
    Nat.mul_comm (a / 2 ^ (6 * w) % 64)]
  ring

end VerifierProofs.Field
