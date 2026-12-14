import VerifierProofs.Defs
import VerifierProofs.Field.Ops
import VerifierProofs.Field.Scaled

/-!
# The fields: `crates/verifier/src/field.rs` computes the statement's `K` and `E`

One theorem per extracted function of `field.rs`: it returns, and what it returns stands for the
statement's operation (`formal/Statement/FieldK.lean`, `formal/Statement/Field.lean`) on what its
arguments stand for. The proofs are `VerifierProofs/Field/`'s.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters

namespace VerifierProofs

/-- The two 64-bit halves of a Rust `u128`, the high one first, as `K.clmul` returns a carry-less
product. -/
def halves (p : Std.U128) : UInt64 × UInt64 :=
  (UInt64.ofBitVec (p.bv.extractLsb' 64 64), UInt64.ofBitVec (p.bv.extractLsb' 0 64))

/-! ## The maps -/

theorem toK_inj {a b : verifier.field.K} : toK a = toK b ↔ a = b :=
  Field.toK_inj

theorem toE_inj {a b : verifier.field.E} : toE a = toE b ↔ a = b :=
  Field.toE_inj

/-! ## The carry-less product and its reduction -/

/-- `clmul_low`: the low half of the carry-less product. -/
theorem clmul_low_spec (a b : Std.U64) :
    ∃ c, verifier.field.clmul_low a b = ok c ∧
      lane c = (K.clmul 64 (lane a) 0 (lane b) 0 0).2 :=
  Field.clmul_low_spec a b

/-- `clmul`: the statement's carry-less product. -/
theorem clmul_spec (a b : Std.U64) :
    ∃ p, verifier.field.clmul a b = ok p ∧ halves p = K.clmul 64 (lane a) 0 (lane b) 0 0 :=
  Field.clmul_spec a b

/-- `spread`: the carry-less square. -/
theorem spread_spec (a : Std.U64) :
    ∃ p, verifier.field.spread a = ok p ∧ halves p = K.clmul 64 (lane a) 0 (lane a) 0 0 :=
  Field.spread_spec a

/-- `reduce`: the statement's reduction of the two halves. -/
theorem reduce_spec (p : Std.U128) :
    ∃ c, verifier.field.reduce p = ok c ∧ lane c = K.reduce (halves p).1 (halves p).2 :=
  Field.reduce_spec p

/-- `base_mul`: `K`'s product. -/
theorem base_mul_spec (a b : Std.U64) :
    ∃ c, verifier.field.base_mul a b = ok c ∧ toK c = toK a * toK b :=
  Field.base_mul_spec a b

/-- `times_x`: the product by the generator `g = x`. -/
theorem times_x_spec (a : Std.U64) :
    ∃ c, verifier.field.times_x a = ok c ∧ toK c = toK a * g :=
  Field.times_x_spec a

/-! ## `K` -/

theorem K.ZERO_spec : toK verifier.field.K.ZERO = 0 :=
  Field.K.ZERO_spec

theorem K.ONE_spec : toK verifier.field.K.ONE = 1 :=
  Field.K.ONE_spec

theorem K.clone_spec (a : verifier.field.K) :
    verifier.field.K.Insts.CoreCloneClone.clone a = ok a :=
  Field.K.clone_spec a

theorem K.default_spec :
    ∃ c, verifier.field.K.Insts.CoreDefaultDefault.default = ok c ∧ toK c = 0 :=
  Field.K.default_spec

theorem K.eq_spec (a b : verifier.field.K) :
    verifier.field.K.Insts.CoreCmpPartialEqK.eq a b = ok (decide (toK a = toK b)) :=
  Field.K.eq_spec a b

theorem K.add_spec (a b : verifier.field.K) :
    ∃ c, verifier.field.K.Insts.CoreOpsArithAddKK.add a b = ok c ∧ toK c = toK a + toK b :=
  Field.K.add_spec a b

theorem K.mul_spec (a b : verifier.field.K) :
    ∃ c, verifier.field.K.Insts.CoreOpsArithMulKK.mul a b = ok c ∧ toK c = toK a * toK b :=
  Field.K.mul_spec a b

theorem K.square_spec (a : verifier.field.K) :
    ∃ c, verifier.field.K.square a = ok c ∧ toK c = toK a * toK a :=
  Field.K.square_spec a

/-- The closure of `K::inv`: `n` squarings. -/
theorem K.inv_closure_spec (a : verifier.field.K) (n : Std.U32) :
    ∃ c, verifier.field.K.inv.closure.Insts.CoreOpsFunctionFnPairKU32K.call () (a, n) = ok c ∧
      toK c = K.powTwoPow (toK a) n.val :=
  Field.K.inv_closure_spec a n

theorem K.inv_spec (a : verifier.field.K) :
    ∃ c, verifier.field.K.inv a = ok c ∧ toK c = (toK a)⁻¹ :=
  Field.K.inv_spec a

/-! ## `E` -/

theorem E.new_spec (c0 c1 c2 : Std.U64) :
    ∃ c, verifier.field.E.new c0 c1 c2 = ok c ∧ toE c = ⟨⟨lane c0⟩, ⟨lane c1⟩, ⟨lane c2⟩⟩ :=
  Field.E.new_spec c0 c1 c2

theorem E.ZERO_spec : ∃ c, verifier.field.E.ZERO = ok c ∧ toE c = 0 :=
  Field.E.ZERO_spec

theorem E.ONE_spec : ∃ c, verifier.field.E.ONE = ok c ∧ toE c = 1 :=
  Field.E.ONE_spec

theorem E.GEN_spec :
    ∃ c, verifier.field.E.GEN = ok c ∧ toE c = LeanVM.Protocol.Verifier.gen :=
  Field.E.GEN_spec

theorem E.clone_spec (a : verifier.field.E) :
    verifier.field.E.Insts.CoreCloneClone.clone a = ok a :=
  Field.E.clone_spec a

theorem E.default_spec :
    ∃ c, verifier.field.E.Insts.CoreDefaultDefault.default = ok c ∧ toE c = 0 :=
  Field.E.default_spec

theorem E.eq_spec (a b : verifier.field.E) :
    verifier.field.E.Insts.CoreCmpPartialEqE.eq a b = ok (decide (toE a = toE b)) :=
  Field.E.eq_spec a b

theorem E.add_spec (a b : verifier.field.E) :
    ∃ c, verifier.field.E.Insts.CoreOpsArithAddEE.add a b = ok c ∧ toE c = toE a + toE b :=
  Field.E.add_spec a b

theorem E.add_assign_spec (a b : verifier.field.E) :
    ∃ c, verifier.field.E.Insts.CoreOpsArithAddAssignE.add_assign a b = ok c ∧
      toE c = toE a + toE b :=
  Field.E.add_assign_spec a b

theorem E.mul_spec (a b : verifier.field.E) :
    ∃ c, verifier.field.E.Insts.CoreOpsArithMulEE.mul a b = ok c ∧ toE c = toE a * toE b :=
  Field.E.mul_spec a b

theorem E.mul_assign_spec (a b : verifier.field.E) :
    ∃ c, verifier.field.E.Insts.CoreOpsArithMulAssignE.mul_assign a b = ok c ∧
      toE c = toE a * toE b :=
  Field.E.mul_assign_spec a b

/-- `E * K`: the product by the lifted `K` word. -/
theorem E.mulK_spec (a : verifier.field.E) (k : verifier.field.K) :
    ∃ c, verifier.field.E.Insts.CoreOpsArithMulKE.mul a k = ok c ∧
      toE c = toE a * ofK (toK k) :=
  Field.E.mulK_spec a k

theorem E.square_spec (a : verifier.field.E) :
    ∃ c, verifier.field.E.square a = ok c ∧ toE c = toE a * toE a :=
  Field.E.square_spec a

theorem E.frobenius_spec (a : verifier.field.E) :
    ∃ c, verifier.field.E.frobenius a = ok c ∧ toE c = E.frobenius (toE a) :=
  Field.E.frobenius_spec a

theorem E.pow_spec (a : verifier.field.E) (n : Std.U64) :
    ∃ c, verifier.field.E.pow a n = ok c ∧ toE c = toE a ^ n.val :=
  Field.E.pow_spec a n

theorem E.from_spec (k : verifier.field.K) :
    ∃ c, verifier.field.E.Insts.CoreConvertFromK.from k = ok c ∧ toE c = ofK (toK k) :=
  Field.E.from_spec k

theorem E.inv_spec (a : verifier.field.E) :
    ∃ c, verifier.field.E.inv a = ok c ∧ toE c = (toE a)⁻¹ :=
  Field.E.inv_spec a

/-! ## `Scaled` -/

/-- A Rust `Scaled` multiplies by `r`: `Scaled::mul` returns, and its value stands for the product
of `r` and its argument. -/
def Scaled.Multiplies (s : verifier.field.Scaled) (r : E) : Prop :=
  ∀ a : verifier.field.E, ∃ c, verifier.field.Scaled.mul s a = ok c ∧ toE c = r * toE a

/-- `Scaled::new r` multiplies by `r`. -/
theorem Scaled.new_spec (r : verifier.field.E) :
    ∃ s, verifier.field.Scaled.new r = ok s ∧ Scaled.Multiplies s (toE r) :=
  Field.scaled_new_mul r

/-- `Scaled::mul`: the product by the `r` the tables were built from. -/
theorem Scaled.mul_spec (s : verifier.field.Scaled) (r : E) (h : Scaled.Multiplies s r)
    (a : verifier.field.E) :
    ∃ c, verifier.field.Scaled.mul s a = ok c ∧ toE c = r * toE a := h a

end VerifierProofs
