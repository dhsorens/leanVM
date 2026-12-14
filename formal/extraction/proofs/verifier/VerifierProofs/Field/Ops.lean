import VerifierProofs.Field.Ext
import Keccak256Proofs.Hasher

/-!
# `K` and `E` of `field.rs`

The operations of the two fields on what the Rust values stand for, from the bit-level functions
(`VerifierProofs/Field/Bits.lean`) and the laws of `K` and `E` (`VerifierProofs/Field/Poly.lean`,
`VerifierProofs/Field/Ext.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Fast.Field
open Keccak256Proofs (range_next_lt range_next_ge ok_of_triple bind_of_eq)
open Keccak256Proofs.Hasher (loop_induct)

namespace VerifierProofs.Field
open verifier

attribute [local instance] K.commRing

/-! ## The maps -/

theorem toK_mk (v : BitVec 64) : toK (⟨v⟩ : Std.U64) = K.ofLane (UInt64.ofBitVec v) := rfl

theorem toK_def (a : verifier.field.K) : toK a = K.ofLane (UInt64.ofBitVec a.bv) := rfl

theorem toK_inj {a b : verifier.field.K} : toK a = toK b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : UInt64.ofBitVec a.bv = UInt64.ofBitVec b.bv := congrArg K.lane h
  exact (UScalar.eq_equiv_bv_eq a b).mpr (congrArg UInt64.toBitVec h1)

theorem toE_inj {a b : verifier.field.E} : toE a = toE b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have h0 : toK a0 = toK b0 := congrArg E.c0 h
  have h1 : toK a1 = toK b1 := congrArg E.c1 h
  have h2 : toK a2 = toK b2 := congrArg E.c2 h
  rw [toK_inj.mp h0, toK_inj.mp h1, toK_inj.mp h2]

/-- An `E` word, by limbs. -/
theorem toE_limbs (a : verifier.field.E) : toE a = ⟨toK a.c0, toK a.c1, toK a.c2⟩ := rfl

/-! ## `K` -/

theorem base_mul_spec (a b : Std.U64) :
    ∃ c, field.base_mul a b = ok c ∧ toK c = toK a * toK b :=
  ⟨⟨reduceBits (clmulBits a.bv b.bv)⟩,
    by unfold field.base_mul; rw [clmul_eq, Aeneas.Std.bind_ok, reduce_eq],
    redK_clmulBits a.bv b.bv⟩

theorem times_x_spec (a : Std.U64) : ∃ c, field.times_x a = ok c ∧ toK c = toK a * g :=
  ⟨_, times_x_eq a, timesX_eq a.bv⟩

theorem K.add_spec (a b : verifier.field.K) :
    ∃ c, field.K.Insts.CoreOpsArithAddKK.add a b = ok c ∧ toK c = toK a + toK b :=
  ⟨a ^^^ b, by simp [field.K.Insts.CoreOpsArithAddKK.add, lift], rfl⟩

theorem K.mul_spec (a b : verifier.field.K) :
    ∃ c, field.K.Insts.CoreOpsArithMulKK.mul a b = ok c ∧ toK c = toK a * toK b := by
  obtain ⟨c, hc, h⟩ := base_mul_spec a b
  exact ⟨c, by unfold field.K.Insts.CoreOpsArithMulKK.mul; rw [hc, Aeneas.Std.bind_ok], h⟩

theorem K.square_spec (a : verifier.field.K) :
    ∃ c, field.K.square a = ok c ∧ toK c = toK a * toK a :=
  ⟨⟨reduceBits (spreadBits a.bv)⟩,
    by unfold field.K.square; rw [spread_eq, Aeneas.Std.bind_ok, reduce_eq, Aeneas.Std.bind_ok],
    redK_spreadBits a.bv⟩

/-! ## `K::inv` -/

theorem try_from_one :
    core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize =
      ok (core.result.Result.Ok 1#u32) := by
  unfold core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  have hc : UScalar.cast UScalarTy.U32 1#usize = 1#u32 := by
    rw [UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq]
    apply BitVec.eq_of_toNat_eq
    simp
  simp [lift, U32.rMax, hc]

/-- A `u32` range that is not exhausted gives its start and moves on. -/
theorem range_next_lt_u32 (i e : Std.U32) (h : i.val < e.val) :
    ∃ s : Std.U32, s.val = i.val + 1 ∧
      core.IteratorRange.next core.U32.Insts.CoreIterRangeStep { start := i, «end» := e } =
        ok (some i, { start := s, «end» := e }) := by
  have hadd := UScalar.overflowing_add_eq i 1#u32
  have hmax : ¬i.val + (1#u32).val > UScalar.max .U32 := by scalar_tac
  simp only [hmax, ↓reduceIte] at hadd
  rcases hov : UScalar.overflowing_add i 1#u32 with ⟨r, o⟩
  rw [hov] at hadd
  obtain ⟨hr, ho⟩ := hadd
  simp only at hr ho
  refine ⟨r, by simpa using hr, ?_⟩
  unfold core.IteratorRange.next core.U32.Insts.CoreIterRangeStep
  simp_all [compare, compareOfLessAndEq,
      core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd,
      core.U32.Insts.CoreCloneClone.clone,
      core.U32.Insts.CoreIterRangeStep.forward_checked,
      core.num.U32.checked_add, core.num.U32.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_u32, try_from_one]

/-- An exhausted `u32` range gives nothing. -/
theorem range_next_ge_u32 (i e : Std.U32) (h : e.val ≤ i.val) :
    core.IteratorRange.next core.U32.Insts.CoreIterRangeStep { start := i, «end» := e } =
      ok (none, { start := i, «end» := e }) := by
  have hlt : ¬i.val < e.val := by omega
  unfold core.IteratorRange.next core.U32.Insts.CoreIterRangeStep
  simp only [compare, compareOfLessAndEq, core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd,
    hlt, ↓reduceIte]
  split_ifs <;> simp

/-- The closure of `K::inv`, from any start of its range: the squarings left. -/
theorem inv_closure_loop (a : verifier.field.K) (i n : Std.U32) (hi : i.val ≤ n.val) :
    ∃ c, field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call_loop
        { start := i, «end» := n } a = ok c ∧
      toK c = K.powTwoPow (toK a) (n.val - i.val) := by
  unfold field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call_loop
  refine loop_induct
    (fun x : core.ops.range.Range Std.U32 × verifier.field.K ↦
      field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call_loop.body x.1 x.2)
    (fun x ↦ x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
      K.powTwoPow (toK x.2) (n.val - x.1.start.val) = K.powTwoPow (toK a) (n.val - i.val))
    (fun c ↦ toK c = K.powTwoPow (toK a) (n.val - i.val)) (fun x ↦ n.val - x.1.start.val) ?_
    ({ start := i, «end» := n }, a) ⟨rfl, hi, rfl⟩
  rintro ⟨⟨j, en⟩, v⟩ ⟨hen, hj, hv⟩
  simp only at hen hj hv ⊢
  subst hen
  unfold field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call_loop.body
  by_cases hlt : j.val < en.val
  · obtain ⟨s, hs, hnext⟩ := range_next_lt_u32 j en hlt
    obtain ⟨v', hsq, hv'⟩ := K.square_spec v
    refine ⟨.cont ({ start := s, «end» := en }, v'), ?_, ⟨rfl, by show s.val ≤ en.val; omega, ?_⟩,
      by show en.val - s.val < en.val - j.val; omega⟩
    · exact (bind_of_eq hnext _).trans (by simp [hsq])
    · show K.powTwoPow (toK v') (en.val - s.val) = _
      rw [← hv, hv', show en.val - j.val = en.val - s.val + 1 by omega, K.powTwoPow]
  · refine ⟨.done v, (bind_of_eq (range_next_ge_u32 j en (by omega)) _).trans rfl, ?_⟩
    rw [← hv, show en.val - j.val = 0 by omega]
    rfl

/-- The closure of `K::inv`: `n` squarings. -/
theorem K.inv_closure_spec (a : verifier.field.K) (n : Std.U32) :
    ∃ c, field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call () (a, n) = ok c ∧
      toK c = K.powTwoPow (toK a) n.val :=
  inv_closure_loop a 0#u32 n (by scalar_tac)

/-- `K::inv` is the statement's inverse: both chains reach the power `2^64 - 2`. -/
theorem K.inv_spec (a : verifier.field.K) :
    ∃ c, field.K.inv a = ok c ∧ toK c = (toK a)⁻¹ := by
  obtain ⟨k, hk, ek⟩ := K.inv_closure_spec a 1#u32
  obtain ⟨t2, ht2, e2⟩ := K.mul_spec k a
  obtain ⟨k1, hk1, ek1⟩ := K.inv_closure_spec t2 1#u32
  obtain ⟨t3, ht3, e3⟩ := K.mul_spec k1 a
  obtain ⟨k2, hk2, ek2⟩ := K.inv_closure_spec t3 3#u32
  obtain ⟨t6, ht6, e6⟩ := K.mul_spec k2 t3
  obtain ⟨k3, hk3, ek3⟩ := K.inv_closure_spec t6 6#u32
  obtain ⟨t12, ht12, e12⟩ := K.mul_spec k3 t6
  obtain ⟨k4, hk4, ek4⟩ := K.inv_closure_spec t12 12#u32
  obtain ⟨t24, ht24, e24⟩ := K.mul_spec k4 t12
  obtain ⟨k5, hk5, ek5⟩ := K.inv_closure_spec t24 24#u32
  obtain ⟨t48, ht48, e48⟩ := K.mul_spec k5 t24
  obtain ⟨k6, hk6, ek6⟩ := K.inv_closure_spec t48 12#u32
  obtain ⟨t60, ht60, e60⟩ := K.mul_spec k6 t12
  obtain ⟨k7, hk7, ek7⟩ := K.inv_closure_spec t60 3#u32
  obtain ⟨t63, ht63, e63⟩ := K.mul_spec k7 t3
  obtain ⟨c, hc, ec⟩ := K.inv_closure_spec t63 1#u32
  refine ⟨c, ?_, repr_inj ?_⟩
  · unfold field.K.inv
    simp only [hk, ht2, hk1, ht3, hk2, ht6, hk3, ht12, hk4, ht24, hk5, ht48, hk6, ht60, hk7, ht63,
      hc, Aeneas.Std.bind_ok]
  · rw [repr_inv]
    simp only [ec, e63, ek7, e60, ek6, e48, ek5, e24, ek4, e12, ek3, e6, ek2, e3, ek1, e2, ek,
      repr_mul, repr_powTwoPow, show (1#u32).val = 1 from rfl, show (3#u32).val = 3 from rfl,
      show (6#u32).val = 6 from rfl, show (12#u32).val = 12 from rfl,
      show (24#u32).val = 24 from rfl]
    ring

theorem K.ZERO_spec : toK field.K.ZERO = 0 := by
  unfold field.K.ZERO
  rfl

theorem K.ONE_spec : toK field.K.ONE = 1 := by
  unfold field.K.ONE
  rfl

theorem K.clone_spec (a : verifier.field.K) : field.K.Insts.CoreCloneClone.clone a = ok a := rfl

theorem K.default_spec : ∃ c, field.K.Insts.CoreDefaultDefault.default = ok c ∧ toK c = 0 :=
  ⟨0#u64, by
    unfold field.K.Insts.CoreDefaultDefault.default core.U64.Insts.CoreDefaultDefault.default
    rw [Aeneas.Std.bind_ok], rfl⟩

theorem K.eq_spec (a b : verifier.field.K) :
    field.K.Insts.CoreCmpPartialEqK.eq a b = ok (decide (toK a = toK b)) := by
  simp only [field.K.Insts.CoreCmpPartialEqK.eq, toK_inj]

/-! ## `E` -/

theorem toK_reduce (p : BitVec 128) : toK (⟨reduceBits p⟩ : Std.U64) = redK p := rfl

theorem toK_xor (a b : Std.U64) : toK (a ^^^ b) = toK a + toK b := rfl

/-- The reduction is additive, on Rust's `u128`. -/
theorem redK_bv_xor (p q : Std.U128) : redK (p ^^^ q).bv = redK p.bv + redK q.bv :=
  redK_xor p.bv q.bv

theorem redK_clmul (a b : Std.U64) :
    redK (⟨clmulBits a.bv b.bv⟩ : Std.U128).bv = toK a * toK b :=
  redK_clmulBits a.bv b.bv

theorem redK_spread (a : Std.U64) : redK (⟨spreadBits a.bv⟩ : Std.U128).bv = toK a * toK a :=
  redK_spreadBits a.bv

theorem E.new_spec (c0 c1 c2 : Std.U64) :
    ∃ c, field.E.new c0 c1 c2 = ok c ∧ toE c = ⟨⟨lane c0⟩, ⟨lane c1⟩, ⟨lane c2⟩⟩ :=
  ⟨{ c0, c1, c2 }, rfl, rfl⟩

theorem E.ZERO_spec : ∃ c, field.E.ZERO = ok c ∧ toE c = 0 :=
  ⟨{ c0 := 0#u64, c1 := 0#u64, c2 := 0#u64 }, by unfold field.E.ZERO; rfl, rfl⟩

theorem E.ONE_spec : ∃ c, field.E.ONE = ok c ∧ toE c = 1 :=
  ⟨{ c0 := 1#u64, c1 := 0#u64, c2 := 0#u64 }, by unfold field.E.ONE; rfl, rfl⟩

theorem E.GEN_spec : ∃ c, field.E.GEN = ok c ∧ toE c = LeanVM.Protocol.Verifier.gen :=
  ⟨{ c0 := 2#u64, c1 := 0#u64, c2 := 0#u64 }, by unfold field.E.GEN; rfl, rfl⟩

theorem E.clone_spec (a : verifier.field.E) : field.E.Insts.CoreCloneClone.clone a = ok a := rfl

theorem E.default_spec : ∃ c, field.E.Insts.CoreDefaultDefault.default = ok c ∧ toE c = 0 :=
  ⟨{ c0 := 0#u64, c1 := 0#u64, c2 := 0#u64 }, by
    unfold field.E.Insts.CoreDefaultDefault.default core.U64.Insts.CoreDefaultDefault.default
    rw [Aeneas.Std.bind_ok], rfl⟩

theorem E.eq_spec (a b : verifier.field.E) :
    field.E.Insts.CoreCmpPartialEqE.eq a b = ok (decide (toE a = toE b)) := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [field.E.Insts.CoreCmpPartialEqE.eq, toE_inj, field.E.mk.injEq]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> simp [h0, h1]

theorem E.add_spec (a b : verifier.field.E) :
    ∃ c, field.E.Insts.CoreOpsArithAddEE.add a b = ok c ∧ toE c = toE a + toE b :=
  ⟨{ c0 := a.c0 ^^^ b.c0, c1 := a.c1 ^^^ b.c1, c2 := a.c2 ^^^ b.c2 },
    by simp [field.E.Insts.CoreOpsArithAddEE.add, lift, field.E.new], rfl⟩

theorem E.add_assign_spec (a b : verifier.field.E) :
    ∃ c, field.E.Insts.CoreOpsArithAddAssignE.add_assign a b = ok c ∧ toE c = toE a + toE b :=
  E.add_spec a b

theorem E.frobenius_spec (a : verifier.field.E) :
    ∃ c, field.E.frobenius a = ok c ∧ toE c = E.frobenius (toE a) :=
  ⟨{ c0 := a.c0, c1 := a.c2, c2 := a.c1 ^^^ a.c2 },
    by simp [field.E.frobenius, lift, field.E.new], rfl⟩

theorem E.from_spec (k : verifier.field.K) :
    ∃ c, field.E.Insts.CoreConvertFromK.from k = ok c ∧ toE c = ofK (toK k) :=
  ⟨{ c0 := k, c1 := 0#u64, c2 := 0#u64 }, rfl, rfl⟩

/-- `E * E`: Karatsuba on the unreduced products is the schoolbook product, in characteristic
two. -/
theorem E.mul_spec (a b : verifier.field.E) :
    ∃ c, field.E.Insts.CoreOpsArithMulEE.mul a b = ok c ∧ toE c = toE a * toE b := by
  unfold field.E.Insts.CoreOpsArithMulEE.mul
  simp only [clmul_eq, reduce_eq, lift, Aeneas.Std.bind_ok, field.E.new]
  refine ⟨_, rfl, ?_⟩
  rw [E.mul_def]
  simp only [toE_limbs, toK_reduce, redK_bv_xor, redK_clmul, toK_xor]
  refine E.limbs_eq ?_ ?_ ?_
  · linear_combination (toK a.c1 * toK b.c1 + toK a.c2 * toK b.c2) * K.two
  · linear_combination
      (toK a.c0 * toK b.c0 + 2 * (toK a.c1 * toK b.c1) + toK a.c2 * toK b.c2) * K.two
  · linear_combination (toK a.c0 * toK b.c0 + toK a.c2 * toK b.c2) * K.two

theorem E.mul_assign_spec (a b : verifier.field.E) :
    ∃ c, field.E.Insts.CoreOpsArithMulAssignE.mul_assign a b = ok c ∧ toE c = toE a * toE b :=
  E.mul_spec a b

/-- `E * K`: the product by the lifted `K` word. -/
theorem E.mulK_spec (a : verifier.field.E) (k : verifier.field.K) :
    ∃ c, field.E.Insts.CoreOpsArithMulKE.mul a k = ok c ∧ toE c = toE a * ofK (toK k) := by
  obtain ⟨c0, h0, e0⟩ := base_mul_spec a.c0 k
  obtain ⟨c1, h1, e1⟩ := base_mul_spec a.c1 k
  obtain ⟨c2, h2, e2⟩ := base_mul_spec a.c2 k
  refine ⟨{ c0, c1, c2 }, ?_, ?_⟩
  · unfold field.E.Insts.CoreOpsArithMulKE.mul
    simp only [h0, h1, h2, Aeneas.Std.bind_ok, field.E.new]
  · rw [E.mul_def]
    simp only [toE_limbs, e0, e1, e2, ofK]
    refine E.limbs_eq ?_ ?_ ?_ <;> ring

theorem E.square_spec (a : verifier.field.E) :
    ∃ c, field.E.square a = ok c ∧ toE c = toE a * toE a := by
  unfold field.E.square
  simp only [spread_eq, reduce_eq, lift, Aeneas.Std.bind_ok, field.E.new]
  refine ⟨_, rfl, ?_⟩
  rw [E.mul_def]
  simp only [toE_limbs, toK_reduce, redK_bv_xor, redK_spread]
  refine E.limbs_eq ?_ ?_ ?_
  · linear_combination (-(toK a.c1 * toK a.c2)) * K.two
  · linear_combination (-(toK a.c0 * toK a.c1 + toK a.c1 * toK a.c2)) * K.two
  · linear_combination (-(toK a.c0 * toK a.c2)) * K.two

/-! ## The bit-level functions, on the two halves of a `u128` -/

theorem extract_high_wide (hi lo : UInt64) : (wide hi lo).extractLsb' 64 64 = hi.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [getLsbD_wide, hi']

theorem extract_low_wide (hi lo : UInt64) : (wide hi lo).extractLsb' 0 64 = lo.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [getLsbD_wide, hi']

/-- The low half of `clmul` is `clmul_low`. -/
theorem extract_low_clmulBits (a b : BitVec 64) :
    (clmulBits a b).extractLsb' 0 64 = clmulLow a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have h128 : i < 128 := by omega
  simp [clmulBits, hi', h128]

theorem clmul_low_spec (a b : Std.U64) :
    ∃ c, field.clmul_low a b = ok c ∧
      lane c = (K.clmul 64 (lane a) 0 (lane b) 0 0).2 :=
  ⟨_, clmul_low_eq a b, by
    show UInt64.ofBitVec (clmulLow (lane a).toBitVec (lane b).toBitVec) = _
    rw [← extract_low_clmulBits, clmulBits_eq, extract_low_wide]⟩

theorem clmul_spec (a b : Std.U64) :
    ∃ p : Std.U128, field.clmul a b = ok p ∧
      (UInt64.ofBitVec (p.bv.extractLsb' 64 64), UInt64.ofBitVec (p.bv.extractLsb' 0 64)) =
        K.clmul 64 (lane a) 0 (lane b) 0 0 :=
  ⟨_, clmul_eq a b, by
    show (UInt64.ofBitVec ((clmulBits (lane a).toBitVec (lane b).toBitVec).extractLsb' 64 64),
      UInt64.ofBitVec ((clmulBits (lane a).toBitVec (lane b).toBitVec).extractLsb' 0 64)) = _
    rw [clmulBits_eq, extract_low_wide, extract_high_wide]⟩

theorem spread_spec (a : Std.U64) :
    ∃ p : Std.U128, field.spread a = ok p ∧
      (UInt64.ofBitVec (p.bv.extractLsb' 64 64), UInt64.ofBitVec (p.bv.extractLsb' 0 64)) =
        K.clmul 64 (lane a) 0 (lane a) 0 0 :=
  ⟨_, spread_eq a, by
    show (UInt64.ofBitVec ((spreadBits (lane a).toBitVec).extractLsb' 64 64),
      UInt64.ofBitVec ((spreadBits (lane a).toBitVec).extractLsb' 0 64)) = _
    rw [spreadBits_eq, extract_low_wide, extract_high_wide]⟩

theorem reduce_spec (p : Std.U128) :
    ∃ c, field.reduce p = ok c ∧
      lane c = K.reduce (UInt64.ofBitVec (p.bv.extractLsb' 64 64))
        (UInt64.ofBitVec (p.bv.extractLsb' 0 64)) :=
  ⟨_, reduce_eq p, by
    show UInt64.ofBitVec (reduceBits p.bv) = _
    conv_lhs => rw [← wide_extract p.bv, reduceBits_wide]⟩

/-! ## `E::inv` -/

theorem E.inv_spec (a : verifier.field.E) :
    ∃ c, field.E.inv a = ok c ∧ toE c = (toE a)⁻¹ := by
  obtain ⟨s, hs, es⟩ := E.frobenius_spec a
  obtain ⟨s2, hs2, es2⟩ := E.frobenius_spec s
  obtain ⟨m, hm, em⟩ := E.mul_spec s s2
  obtain ⟨n, hn, en⟩ := E.mul_spec a m
  obtain ⟨k, hk, ek⟩ := K.inv_spec n.c0
  obtain ⟨e1, he1, ee1⟩ := E.from_spec k
  obtain ⟨c, hc, ec⟩ := E.mul_spec m e1
  refine ⟨c, ?_, ?_⟩
  · unfold field.E.inv
    simp only [hs, hs2, hm, hn, hk, he1, hc, Aeneas.Std.bind_ok]
  · have hk' : toK k = (toE a * toE m).c0⁻¹ := by rw [ek, ← en]; rfl
    show _ = E.inv (toE a)
    rw [ec, ee1, hk', em, es2, es, E.mul_def]
    simp only [ofK, E.inv]
    refine E.limbs_eq ?_ ?_ ?_ <;> ring

/-! ## `E::pow` -/

/-- Fuel beyond the exponent is not used. -/
theorem powBySquaring_fuel {α : Type} [Mul α] (f n : ℕ) (h : n ≤ f) (b acc : α) :
    powBySquaring f b n acc = powBySquaring n b n acc := by
  induction f using Nat.strong_induction_on generalizing n b acc with
  | _ f ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases f <;> simp [powBySquaring]
    · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [powBySquaring, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [ih f (by omega) _ (by omega), ih m (by omega) _ (by omega)]

/-- One step of the square-and-multiply loop. -/
theorem powBySquaring_step {α : Type} [Mul α] (n : ℕ) (hn : n ≠ 0) (b acc : α) :
    powBySquaring n b n acc =
      powBySquaring (n / 2) (b * b) (n / 2) (if n % 2 = 1 then acc * b else acc) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [powBySquaring, hn, ↓reduceIte]
  rw [powBySquaring_fuel m _ (by omega)]

theorem u64_and_one (n : Std.U64) : n &&& 1#u64 = 1#u64 ↔ n.val % 2 = 1 := by
  rw [UScalar.eq_equiv_bv_eq, ← BitVec.toNat_inj]
  show (n.bv &&& 1#64).toNat = 1 ↔ n.bv.toNat % 2 = 1
  rw [BitVec.toNat_and]
  show n.bv.toNat &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod]

theorem u64_shr_one_val (n : Std.U64) : (⟨n.bv >>> 1⟩ : Std.U64).val = n.val / 2 := by
  show (n.bv >>> 1).toNat = n.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]

theorem E.pow_loop_spec (a : verifier.field.E) (N : ℕ) (base out : verifier.field.E) (n : Std.U64)
    (h : powBySquaring n.val (toE base) n.val (toE out) = powBySquaring N (toE a) N 1) :
    ∃ c, field.E.pow_loop base out n = ok c ∧ toE c = toE a ^ N := by
  unfold field.E.pow_loop
  refine loop_induct
    (fun x : verifier.field.E × verifier.field.E × Std.U64 ↦ field.E.pow_loop.body x.1 x.2.1 x.2.2)
    (fun x ↦ powBySquaring x.2.2.val (toE x.1) x.2.2.val (toE x.2.1) =
      powBySquaring N (toE a) N 1)
    (fun c ↦ toE c = toE a ^ N) (fun x ↦ x.2.2.val) ?_ (base, out, n) h
  rintro ⟨b, o, m⟩ hinv
  simp only at hinv ⊢
  unfold field.E.pow_loop.body
  by_cases hm : m = 0#u64
  · refine ⟨.done o, by simp [hm], ?_⟩
    rw [hm] at hinv
    exact hinv
  · have hm' : m.val ≠ 0 := fun h0 ↦ hm (by scalar_tac)
    obtain ⟨b', hb, eb⟩ := E.square_spec b
    obtain ⟨o', ho, eo⟩ := E.mul_assign_spec o b
    rw [powBySquaring_step _ hm', ← u64_shr_one_val, ← eb] at hinv
    have hne : (m != 0#u64) = true := by simpa using hm
    by_cases hodd : m.val % 2 = 1
    · refine ⟨.cont (b', o', ⟨m.bv >>> 1⟩), ?_, ?_, ?_⟩
      · simp only [hne, ↓reduceIte, lift, Aeneas.Std.bind_ok, (u64_and_one m).mpr hodd, ho, hb,
          shr_i32 m 1#i32 1 rfl (by decide)]
      · simp only [hodd, ↓reduceIte] at hinv
        rw [← eo] at hinv
        exact hinv
      · show (⟨m.bv >>> 1⟩ : Std.U64).val < m.val
        rw [u64_shr_one_val]
        omega
    · refine ⟨.cont (b', o, ⟨m.bv >>> 1⟩), ?_, ?_, ?_⟩
      · simp only [hne, ↓reduceIte, lift, Aeneas.Std.bind_ok,
          mt (u64_and_one m).mp hodd, hb, shr_i32 m 1#i32 1 rfl (by decide)]
      · simp only [hodd, ↓reduceIte] at hinv
        exact hinv
      · show (⟨m.bv >>> 1⟩ : Std.U64).val < m.val
        rw [u64_shr_one_val]
        omega

theorem E.pow_spec (a : verifier.field.E) (n : Std.U64) :
    ∃ c, field.E.pow a n = ok c ∧ toE c = toE a ^ n.val := by
  obtain ⟨o, ho, eo⟩ := E.ONE_spec
  unfold field.E.pow
  rw [ho, Aeneas.Std.bind_ok]
  exact E.pow_loop_spec a n.val a o n (by rw [eo])

end VerifierProofs.Field
