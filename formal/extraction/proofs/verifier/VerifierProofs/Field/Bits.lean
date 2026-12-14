import VerifierProofs.Defs
import VerifierProofs.Field.Clmul

/-!
# The bit-level functions of `field.rs`, as bit vectors

`clmul_low`, `clmul`, `spread`, `reduce` and `times_x` never fail: each returns the bit vector
`VerifierProofs/Field/Clmul.lean` reasons about.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters

namespace VerifierProofs.Field
open verifier

/-- A left shift by a constant below the width. -/
theorem shl_i32 {ty : UScalarTy} (x : UScalar ty) (s : Std.I32) (n : ℕ) (hs : s.val = n)
    (hn : n < ty.numBits) : x <<< s = ok ⟨x.bv <<< n⟩ := by
  have h0 : s.val ≥ 0 := by omega
  have ht : s.toNat = n := by simp [hs]
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0, ↓reduceIte,
    ht, hn]

/-- A right shift by a constant below the width. -/
theorem shr_i32 {ty : UScalarTy} (x : UScalar ty) (s : Std.I32) (n : ℕ) (hs : s.val = n)
    (hn : n < ty.numBits) : x >>> s = ok ⟨x.bv >>> n⟩ := by
  have h0 : s.val ≥ 0 := by omega
  have ht : s.toNat = n := by simp [hs]
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight, h0,
    ↓reduceIte, ht, hn]

/-- Close `ok x = ok ⟨v⟩` once both sides are the same bit vector. -/
local macro "bv_ok" : tactic => `(tactic|
  (simp only [Aeneas.Std.bind_ok]
   refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
   simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_xor, UScalar.cast_bv_eq,
     UScalarTy.numBits, U128.ofNat_bv, U64.ofNat_bv]))

theorem wrapping_mul_eq (x y : Std.U64) : core.num.U64.wrapping_mul x y = ok ⟨x.bv * y.bv⟩ := rfl

theorem wrapping_sub_eq (x y : Std.U64) : core.num.U64.wrapping_sub x y = ok ⟨x.bv - y.bv⟩ := rfl

theorem reverse_bits_eq (x : Std.U64) : core.num.U64.reverse_bits x = ok ⟨x.bv.reverse⟩ := rfl

theorem M0_eq : field.clmul_low.M0 = ⟨M0⟩ := by
  unfold field.clmul_low.M0
  rfl

theorem M1_eq : field.clmul_low.M1 = ok ⟨M0 <<< 1⟩ := by
  unfold field.clmul_low.M1
  rw [shl_i32 _ 1#i32 1 rfl (by decide), M0_eq]

theorem M2_eq : field.clmul_low.M2 = ok ⟨M0 <<< 2⟩ := by
  unfold field.clmul_low.M2
  rw [shl_i32 _ 2#i32 2 rfl (by decide), M0_eq]

theorem M3_eq : field.clmul_low.M3 = ok ⟨M0 <<< 3⟩ := by
  unfold field.clmul_low.M3
  rw [shl_i32 _ 3#i32 3 rfl (by decide), M0_eq]

theorem and_mk (a : Std.U64) (m : BitVec 64) : a &&& (⟨m⟩ : Std.U64) = ⟨a.bv &&& m⟩ := rfl

/-- `clmulLow`, as `clmul_low` writes it. -/
theorem clmulLow_def (a b : BitVec 64) : clmulLow a b =
    ((a &&& M0) * (b &&& M0) ^^^ (a &&& M0 <<< 1) * (b &&& M0 <<< 3) ^^^
        (a &&& M0 <<< 2) * (b &&& M0 <<< 2) ^^^ (a &&& M0 <<< 3) * (b &&& M0 <<< 1)) &&& M0 |||
      ((a &&& M0) * (b &&& M0 <<< 1) ^^^ (a &&& M0 <<< 1) * (b &&& M0) ^^^
        (a &&& M0 <<< 2) * (b &&& M0 <<< 3) ^^^ (a &&& M0 <<< 3) * (b &&& M0 <<< 2)) &&&
        M0 <<< 1 |||
      ((a &&& M0) * (b &&& M0 <<< 2) ^^^ (a &&& M0 <<< 1) * (b &&& M0 <<< 1) ^^^
        (a &&& M0 <<< 2) * (b &&& M0) ^^^ (a &&& M0 <<< 3) * (b &&& M0 <<< 3)) &&& M0 <<< 2 |||
      ((a &&& M0) * (b &&& M0 <<< 3) ^^^ (a &&& M0 <<< 1) * (b &&& M0 <<< 2) ^^^
        (a &&& M0 <<< 2) * (b &&& M0 <<< 1) ^^^ (a &&& M0 <<< 3) * (b &&& M0)) &&& M0 <<< 3 := by
  simp only [clmulLow, zc, cls, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, BitVec.shiftLeft_zero]

/-- **`clmul_low`** returns `clmulLow`. -/
theorem clmul_low_eq (a b : Std.U64) : field.clmul_low a b = ok ⟨clmulLow a.bv b.bv⟩ := by
  unfold field.clmul_low
  simp only [M0_eq, M1_eq, M2_eq, M3_eq, lift, wrapping_mul_eq, Aeneas.Std.bind_ok]
  rw [clmulLow_def]
  rfl

/-- **`clmul`** returns `clmulBits`. -/
theorem clmul_eq (a b : Std.U64) : field.clmul a b = ok ⟨clmulBits a.bv b.bv⟩ := by
  unfold field.clmul
  simp only [clmul_low_eq, reverse_bits_eq, Aeneas.Std.bind_ok, lift]
  rw [shr_i32 _ 1#i32 1 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 64#i32 64 rfl (by decide)]
  bv_ok
  rfl

/-- **`spread`** returns `spreadBits`. -/
theorem spread_eq (a : Std.U64) : field.spread a = ok ⟨spreadBits a.bv⟩ := by
  unfold field.spread
  simp only [lift, Aeneas.Std.bind_ok]
  rw [shl_i32 _ 32#i32 32 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 16#i32 16 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 8#i32 8 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 4#i32 4 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 2#i32 2 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shl_i32 _ 1#i32 1 rfl (by decide)]
  bv_ok
  rfl

/-- `reduce`, on bit vectors. -/
def reduceBits (p : BitVec 128) : BitVec 64 :=
  let lo := p.setWidth 64
  let hi := (p >>> 64).setWidth 64
  let v := hi ^^^ (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60)
  lo ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4

/-- **`reduce`** returns `reduceBits`. -/
theorem reduce_eq (p : Std.U128) : field.reduce p = ok ⟨reduceBits p.bv⟩ := by
  unfold field.reduce
  simp only [lift, Aeneas.Std.bind_ok]
  rw [shr_i32 p 64#i32 64 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [shr_i32 _ 63#i32 63 rfl (by decide), Aeneas.Std.bind_ok,
    shr_i32 _ 61#i32 61 rfl (by decide), Aeneas.Std.bind_ok,
    shr_i32 _ 60#i32 60 rfl (by decide), Aeneas.Std.bind_ok,
    shl_i32 _ 1#i32 1 rfl (by decide), Aeneas.Std.bind_ok,
    shl_i32 _ 3#i32 3 rfl (by decide), Aeneas.Std.bind_ok,
    shl_i32 _ 4#i32 4 rfl (by decide)]
  bv_ok
  rfl

/-- **`times_x`**, on bit vectors. -/
theorem times_x_eq (v : Std.U64) :
    field.times_x v = ok ⟨v.bv <<< 1 ^^^ (0#64 - v.bv >>> 63) &&& 27#64⟩ := by
  unfold field.times_x
  rw [shl_i32 v 1#i32 1 rfl (by decide), shr_i32 v 63#i32 63 rfl (by decide)]
  simp only [Aeneas.Std.bind_ok, wrapping_sub_eq, lift]
  rfl

/-! ## The reduction, in `K` -/

open LeanVM.Fast.Field in
theorem setWidth_wide (hi lo : UInt64) : (wide hi lo).setWidth 64 = lo.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [getLsbD_wide, hi']

open LeanVM.Fast.Field in
theorem setWidth_wide_shiftRight (hi lo : UInt64) :
    (wide hi lo >>> 64).setWidth 64 = hi.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [getLsbD_wide, hi']

open LeanVM.Fast.Field in
/-- Every 128-bit word is its two halves. -/
theorem wide_extract (p : BitVec 128) :
    wide (UInt64.ofBitVec (p.extractLsb' 64 64)) (UInt64.ofBitVec (p.extractLsb' 0 64)) = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_wide]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

open LeanVM.Fast.Field in
/-- `reduce` on the two halves is the statement's `K.reduce`. -/
theorem reduceBits_wide (hi lo : UInt64) :
    reduceBits (wide hi lo) = (K.reduce hi lo).toBitVec := by
  simp only [reduceBits, setWidth_wide, setWidth_wide_shiftRight, K.reduce, K.tailLow, K.tailHigh,
    UInt64.toBitVec_xor, toBitVec_shl _ 1 (by decide), toBitVec_shl _ 3 (by decide),
    toBitVec_shl _ 4 (by decide), toBitVec_shr _ 63 (by decide), toBitVec_shr _ 61 (by decide),
    toBitVec_shr _ 60 (by decide), BitVec.shiftLeft_xor_distrib]
  show _ = lo.toBitVec ^^^ (hi.toBitVec ^^^ hi.toBitVec <<< 1 ^^^ hi.toBitVec <<< 3 ^^^
      hi.toBitVec <<< 4) ^^^
    ((hi.toBitVec >>> 63 ^^^ hi.toBitVec >>> 61 ^^^ hi.toBitVec >>> 60) ^^^
      (hi.toBitVec >>> 63 <<< 1 ^^^ hi.toBitVec >>> 61 <<< 1 ^^^ hi.toBitVec >>> 60 <<< 1) ^^^
      (hi.toBitVec >>> 63 <<< 3 ^^^ hi.toBitVec >>> 61 <<< 3 ^^^ hi.toBitVec >>> 60 <<< 3) ^^^
      (hi.toBitVec >>> 63 <<< 4 ^^^ hi.toBitVec >>> 61 <<< 4 ^^^ hi.toBitVec >>> 60 <<< 4))
  ac_rfl

/-- The `K` word a 128-bit carry-less product reduces to. -/
def redK (p : BitVec 128) : K := ⟨UInt64.ofBitVec (reduceBits p)⟩

/-- The reduction is additive. -/
theorem redK_xor (p q : BitVec 128) : redK (p ^^^ q) = redK p + redK q := by
  show _ = K.ofLane (UInt64.ofBitVec (reduceBits p) ^^^ UInt64.ofBitVec (reduceBits q))
  refine congrArg K.ofLane (UInt64.toBitVec_inj.mp ?_)
  simp only [reduceBits, UInt64.toBitVec_xor, BitVec.setWidth_xor,
    BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

open LeanVM.Fast.Field in
/-- **The reduced `clmul` is `K`'s product.** -/
theorem redK_clmulBits (a b : BitVec 64) :
    redK (clmulBits a b) = K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b) := by
  show _ = K.ofLane (K.reduce _ _)
  rw [redK, show a = (UInt64.ofBitVec a).toBitVec from rfl,
    show b = (UInt64.ofBitVec b).toBitVec from rfl, clmulBits_eq, reduceBits_wide]

open LeanVM.Fast.Field in
/-- **The reduced `spread` is `K`'s square.** -/
theorem redK_spreadBits (a : BitVec 64) :
    redK (spreadBits a) = K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec a) := by
  show _ = K.ofLane (K.reduce _ _)
  rw [redK, show a = (UInt64.ofBitVec a).toBitVec from rfl, spreadBits_eq, reduceBits_wide]

/-! ## The product by `x` -/

theorem clmul_zero (n : ℕ) (bhi blo hi lo : UInt64) : K.clmul n 0 bhi blo hi lo = (hi, lo) := by
  induction n generalizing bhi blo with
  | zero => rfl
  | succ n ih => simp [K.clmul, ih]

theorem clmul_two (b : UInt64) : K.clmul 64 2 0 b 0 0 = (b >>> 63, b <<< 1) := by
  rw [show (64 : ℕ) = 62 + 1 + 1 from rfl, K.clmul, K.clmul]
  simp [clmul_zero]

/-- The top bit, moved down, is `0` or `1`. -/
theorem ushiftRight_63 (v : BitVec 64) : v >>> 63 = 0#64 ∨ v >>> 63 = 1#64 := by
  cases h : v.getLsbD 63
  · refine .inl (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa using h
    · simp [BitVec.getLsbD_of_ge v (63 + i) (by omega)]
  · refine .inr (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa using h
    · simp [BitVec.getLsbD_of_ge v (63 + i) (by omega), show i ≠ 0 by omega]

/-- **`times_x` is the product by `g = x`.** -/
theorem timesX_eq (v : BitVec 64) :
    K.ofLane (UInt64.ofBitVec (v <<< 1 ^^^ (0#64 - v >>> 63) &&& 27#64)) =
      K.ofLane (UInt64.ofBitVec v) * g := by
  rw [K.mul_comm]
  show _ = K.ofLane (K.reduce (K.clmul 64 2 0 (UInt64.ofBitVec v) 0 0).1
    (K.clmul 64 2 0 (UInt64.ofBitVec v) 0 0).2)
  rw [clmul_two]
  refine congrArg K.ofLane (UInt64.toBitVec_inj.mp ?_)
  simp only [K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor,
    toBitVec_shl _ 1 (by decide), toBitVec_shl _ 3 (by decide), toBitVec_shl _ 4 (by decide),
    toBitVec_shr _ 63 (by decide), toBitVec_shr _ 61 (by decide), toBitVec_shr _ 60 (by decide)]
  simp only [show (1 : UInt64).toNat = 1 from rfl, show (3 : UInt64).toNat = 3 from rfl,
    show (4 : UInt64).toNat = 4 from rfl, show (63 : UInt64).toNat = 63 from rfl,
    show (61 : UInt64).toNat = 61 from rfl, show (60 : UInt64).toNat = 60 from rfl]
  show v <<< 1 ^^^ (0#64 - v >>> 63) &&& 27#64 = _
  rcases ushiftRight_63 v with h | h <;> rw [h] <;> simp

end VerifierProofs.Field
