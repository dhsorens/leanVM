import PcsProofs.Defs
import VerifierProofs.Field
import VerifierProofs.Layout.Keccak

/-!
# `F64`, and the unreduced products of `F192`

`mul_wide` is the verifier's `clmul` and `gf2_64::reduce` the verifier's `reduce`, so `F64`'s
product is `K`'s by the verifier's lemmas on carry-less products (`VerifierProofs/Field`).

An `gf2_64x3.F192Unreduced` holds three 128-bit coefficients not yet reduced, and stands for the `E`
element they reduce to (`redU`). Each function that returns one never fails and returns a value
written here as a bit-level term (`mulU`, `mulBaseU`, `sqU`, `xorU`), whose `redU` is the
operation of `E`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open VerifierProofs.Field (clmulBits reduceBits redK)
open stable_primitives.field

namespace PcsProofs.Field

attribute [local instance] VerifierProofs.Field.K.commRing

/-! ## The maps -/

/-- A Rust `F64` stands for what the verifier's `K` with the same bits stands for. -/
theorem toK_eq (a : Std.U64) : toK a = VerifierProofs.toK a := rfl

/-- An `E` element, by limbs. -/
theorem toE_limbs (a : F192) : toE a = ⟨toK a.c0, toK a.c1, toK a.c2⟩ := rfl

instance : Inhabited F192 := ⟨⟨0#u64, 0#u64, 0#u64⟩⟩

/-! ## Arrays of three -/

/-- An array of three is its three entries. -/
theorem array3_eq {α : Type} (a : Array α 3#usize) :
    ∃ x y z, a = Array.make 3#usize [x, y, z] := by
  have h3 : a.val.length = 3 := a.property
  match hv : a.val, h3 with
  | [x, y, z], _ => exact ⟨x, y, z, Aeneas.Std.Array.ext _ _ hv⟩

theorem index3_0 {α : Type} [Inhabited α] (x y z : α) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 0#usize = ok x :=
  Keccak256Proofs.array_index_eq _ _ (by decide)

theorem index3_1 {α : Type} [Inhabited α] (x y z : α) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 1#usize = ok y :=
  Keccak256Proofs.array_index_eq _ _ (by decide)

theorem index3_2 {α : Type} [Inhabited α] (x y z : α) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 2#usize = ok z :=
  Keccak256Proofs.array_index_eq _ _ (by decide)

/-- An array of three mapped by a closure that keeps itself. -/
theorem map3 {T U F : Type} (inst : core.ops.function.FnMut F T U) (f : F) (x y z : T)
    (x' y' z' : U) (hx : inst.call_mut f x = ok (x', f)) (hy : inst.call_mut f y = ok (y', f))
    (hz : inst.call_mut f z = ok (z', f)) :
    core.array.Array.map inst (Array.make 3#usize [x, y, z]) f =
      ok (Array.make 3#usize [x', y', z']) := by
  have hf : List.Forall₂ (fun x y ↦ inst.call_mut f x = ok (y, f))
      (Array.make 3#usize [x, y, z]).val [x', y', z'] := .cons hx (.cons hy (.cons hz .nil))
  obtain ⟨b, hb, hbv⟩ := VerifierProofs.Layout.array_map_spec inst _ f _ hf
  rw [hb]
  exact congrArg ok (Aeneas.Std.Array.ext _ _ hbv)

/-! ## `F64` -/

/-- **`mul_wide`** is the verifier's carry-less product. -/
theorem mul_wide_eq (a b : Std.U64) : lanes.mul_wide a b = ok ⟨clmulBits a.bv b.bv⟩ := by
  unfold lanes.mul_wide lanes.portable.mul_wide
  exact VerifierProofs.Field.clmul_eq a b

/-- **`gf2_64::reduce`** is the verifier's reduction. -/
theorem reduce_eq (p : Std.U128) : gf2_64.reduce p = ok ⟨reduceBits p.bv⟩ :=
  VerifierProofs.Field.reduce_eq p

/-- `F64`'s sum, as a term. -/
theorem f64_add_eq (a b : Std.U64) :
    gf2_64.F64.Insts.CoreOpsArithAddF64F64.add a b = ok (a ^^^ b) := by
  simp [gf2_64.F64.Insts.CoreOpsArithAddF64F64.add, lift]

/-- `F64`'s product, as a term. -/
theorem f64_mul_eq (a b : Std.U64) :
    gf2_64.F64.Insts.CoreOpsArithMulF64F64.mul a b =
      ok ⟨reduceBits (clmulBits a.bv b.bv)⟩ := by
  unfold gf2_64.F64.Insts.CoreOpsArithMulF64F64.mul
  rw [mul_wide_eq, Aeneas.Std.bind_ok, reduce_eq, Aeneas.Std.bind_ok]

/-- The reduced carry-less product is `K`'s product. -/
theorem toK_reduce_clmul (a b : Std.U64) :
    toK (⟨reduceBits (clmulBits a.bv b.bv)⟩ : Std.U64) = toK a * toK b :=
  VerifierProofs.Field.redK_clmulBits a.bv b.bv

/-! ## Unreduced values -/

/-- The `E` element an unreduced value reduces to. -/
def redU (u : gf2_64x3.F192Unreduced) : E :=
  ⟨redK (u.val[0]!).bv, redK (u.val[1]!).bv, redK (u.val[2]!).bv⟩

theorem redU_make (x y z : Std.U128) :
    redU (Array.make 3#usize [x, y, z]) = ⟨redK x.bv, redK y.bv, redK z.bv⟩ := rfl

/-- The closure `gf2_64x3.F192Unreduced::reduce` maps with: `gf2_64::reduce`, the function itself. -/
theorem reduce_call (x : Std.U128) :
    stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleU128U64.call_mut gf2_64.reduce x =
      ok (⟨reduceBits x.bv⟩, gf2_64.reduce) := by
  unfold stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleU128U64.call_mut
  rw [reduce_eq, Aeneas.Std.bind_ok]

/-- **`gf2_64x3.F192Unreduced::reduce`** returns the element the value stands for. -/
theorem unreduced_reduce_spec (u : gf2_64x3.F192Unreduced) :
    ∃ c, gf2_64x3.F192Unreduced.reduce u = ok c ∧ toE c = redU u := by
  obtain ⟨x, y, z, rfl⟩ := array3_eq u
  refine ⟨⟨⟨reduceBits x.bv⟩, ⟨reduceBits y.bv⟩, ⟨reduceBits z.bv⟩⟩, ?_, rfl⟩
  unfold gf2_64x3.F192Unreduced.reduce
  rw [map3 _ _ _ _ _ _ _ _ (reduce_call x) (reduce_call y) (reduce_call z), Aeneas.Std.bind_ok]
  unfold gf2_64x3.F192.from_limbs
  rw [index3_0, Aeneas.Std.bind_ok, index3_1, Aeneas.Std.bind_ok, index3_2, Aeneas.Std.bind_ok]

/-! ## The product -/

/-- `mul_unreduced`, on bit vectors: Karatsuba's six products, folded by `y^3 = y + 1`. -/
def mulU (a b : F192) : gf2_64x3.F192Unreduced :=
  let p0 : Std.U128 := ⟨clmulBits a.c0.bv b.c0.bv⟩
  let p1 : Std.U128 := ⟨clmulBits a.c1.bv b.c1.bv⟩
  let p2 : Std.U128 := ⟨clmulBits a.c2.bv b.c2.bv⟩
  let e1 : Std.U128 := ⟨clmulBits (a.c0 ^^^ a.c1).bv (b.c0 ^^^ b.c1).bv⟩ ^^^ p0 ^^^ p1
  let e2 : Std.U128 := ⟨clmulBits (a.c0 ^^^ a.c2).bv (b.c0 ^^^ b.c2).bv⟩ ^^^ p0 ^^^ p1 ^^^ p2
  let e3 : Std.U128 := ⟨clmulBits (a.c1 ^^^ a.c2).bv (b.c1 ^^^ b.c2).bv⟩ ^^^ p1 ^^^ p2
  Array.make 3#usize [p0 ^^^ e3, e1 ^^^ e3 ^^^ p2, e2 ^^^ p2]

/-- **`mul_unreduced`** returns `mulU`. -/
theorem mul_unreduced_eq (a b : F192) : gf2_64x3.F192.mul_unreduced a b = ok (mulU a b) := by
  unfold gf2_64x3.F192.mul_unreduced gf2_64x3.F192.to_limbs
  simp only [Aeneas.Std.bind_ok, index3_0, index3_1, index3_2, mul_wide_eq, lift]
  rfl

/-- **`mulU` stands for the product**: Karatsuba on the unreduced products is the schoolbook
product, in characteristic two. -/
theorem redU_mulU (a b : F192) : redU (mulU a b) = toE a * toE b := by
  rw [VerifierProofs.Field.E.mul_def, mulU, redU_make]
  simp only [toE_limbs, toK_eq, VerifierProofs.Field.redK_bv_xor, VerifierProofs.Field.redK_clmul,
    VerifierProofs.Field.toK_xor]
  refine VerifierProofs.Field.E.limbs_eq ?_ ?_ ?_
  · linear_combination (VerifierProofs.toK a.c1 * VerifierProofs.toK b.c1 +
      VerifierProofs.toK a.c2 * VerifierProofs.toK b.c2) * VerifierProofs.Field.K.two
  · linear_combination (VerifierProofs.toK a.c0 * VerifierProofs.toK b.c0 +
      2 * (VerifierProofs.toK a.c1 * VerifierProofs.toK b.c1) +
      VerifierProofs.toK a.c2 * VerifierProofs.toK b.c2) * VerifierProofs.Field.K.two
  · linear_combination (VerifierProofs.toK a.c0 * VerifierProofs.toK b.c0 +
      VerifierProofs.toK a.c2 * VerifierProofs.toK b.c2) * VerifierProofs.Field.K.two

/-! ## The product with a `K` word -/

/-- `mul_base_unreduced`, on bit vectors: each limb's product with the word. -/
def mulBaseU (a : F192) (k : Std.U64) : gf2_64x3.F192Unreduced :=
  Array.make 3#usize [⟨clmulBits a.c0.bv k.bv⟩, ⟨clmulBits a.c1.bv k.bv⟩,
    ⟨clmulBits a.c2.bv k.bv⟩]

/-- **`mul_base_unreduced`** returns `mulBaseU`. -/
theorem mul_base_unreduced_eq (a : F192) (k : Std.U64) :
    gf2_64x3.F192.mul_base_unreduced a k = ok (mulBaseU a k) := by
  have hcall : ∀ x : Std.U64,
      gf2_64x3.F192.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleU64U128.call_mut
        k x = ok (⟨clmulBits x.bv k.bv⟩, k) := by
    intro x
    unfold gf2_64x3.F192.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleU64U128.call_mut
    rw [mul_wide_eq, Aeneas.Std.bind_ok]
  unfold gf2_64x3.F192.mul_base_unreduced gf2_64x3.F192.to_limbs
  rw [Aeneas.Std.bind_ok, map3 _ _ _ _ _ _ _ _ (hcall _) (hcall _) (hcall _), Aeneas.Std.bind_ok]
  rfl

/-- **`mulBaseU` stands for the product with the word embedded.** -/
theorem redU_mulBaseU (a : F192) (k : Std.U64) :
    redU (mulBaseU a k) = toE a * ofK (toK k) := by
  rw [VerifierProofs.Field.E.mul_def, mulBaseU, redU_make]
  simp only [toE_limbs, toK_eq, VerifierProofs.Field.redK_clmul, ofK]
  refine VerifierProofs.Field.E.limbs_eq ?_ ?_ ?_ <;> ring

/-! ## The square -/

/-- `square`'s unreduced value, on bit vectors: the limbs' squares, folded by `y^4 = y^2 + y`. -/
def sqU (a : F192) : gf2_64x3.F192Unreduced :=
  Array.make 3#usize [⟨clmulBits a.c0.bv a.c0.bv⟩, ⟨clmulBits a.c2.bv a.c2.bv⟩,
    ⟨clmulBits a.c1.bv a.c1.bv⟩ ^^^ ⟨clmulBits a.c2.bv a.c2.bv⟩]

/-- **`sqU` stands for the square.** -/
theorem redU_sqU (a : F192) : redU (sqU a) = toE a * toE a := by
  rw [VerifierProofs.Field.E.mul_def, sqU, redU_make]
  simp only [toE_limbs, toK_eq, VerifierProofs.Field.redK_bv_xor, VerifierProofs.Field.redK_clmul]
  refine VerifierProofs.Field.E.limbs_eq ?_ ?_ ?_
  · linear_combination (-(VerifierProofs.toK a.c1 * VerifierProofs.toK a.c2)) *
      VerifierProofs.Field.K.two
  · linear_combination (-(VerifierProofs.toK a.c0 * VerifierProofs.toK a.c1 +
      VerifierProofs.toK a.c1 * VerifierProofs.toK a.c2)) * VerifierProofs.Field.K.two
  · linear_combination (-(VerifierProofs.toK a.c0 * VerifierProofs.toK a.c2)) *
      VerifierProofs.Field.K.two

/-- `square`, before its reduction. -/
theorem square_eq (a : F192) :
    gf2_64x3.F192.square a = gf2_64x3.F192Unreduced.reduce (sqU a) := by
  have hcall : ∀ x : Std.U64,
      gf2_64x3.F192.square.closure.Insts.CoreOpsFunctionFnMutTupleU64U128.call_mut () x =
        ok (⟨clmulBits x.bv x.bv⟩, ()) := by
    intro x
    unfold gf2_64x3.F192.square.closure.Insts.CoreOpsFunctionFnMutTupleU64U128.call_mut
    rw [mul_wide_eq, Aeneas.Std.bind_ok]
  unfold gf2_64x3.F192.square gf2_64x3.F192.to_limbs
  rw [Aeneas.Std.bind_ok, map3 _ _ _ _ _ _ _ _ (hcall _) (hcall _) (hcall _)]
  simp only [Aeneas.Std.bind_ok, index3_0, index3_1, index3_2, lift]
  rfl

/-! ## `F192`, as terms -/

theorem zero_eq : gf2_64x3.F192.ZERO = ok ⟨0#u64, 0#u64, 0#u64⟩ := by
  unfold gf2_64x3.F192.ZERO
  rfl

theorem one_eq : gf2_64x3.F192.ONE = ok ⟨1#u64, 0#u64, 0#u64⟩ := by
  unfold gf2_64x3.F192.ONE
  rfl

/-- `F192`'s sum, as a term. -/
theorem add_eq (a b : F192) :
    gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add a b =
      ok ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩ := by
  simp [gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add, lift, gf2_64x3.F192.new]

/-- The limbs' XOR is `E`'s sum. -/
theorem toE_xor (a b : F192) :
    toE ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩ = toE a + toE b := rfl

/-- `F192`'s product, before its reduction. -/
theorem mul_eq (a b : F192) :
    gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul a b =
      gf2_64x3.F192Unreduced.reduce (mulU a b) := by
  unfold gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul
  rw [mul_unreduced_eq, Aeneas.Std.bind_ok]

/-- `F192`'s product is `E`'s. -/
theorem f192_mul (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul a b = ok c ∧ toE c = toE a * toE b := by
  obtain ⟨c, hc, hcv⟩ := unreduced_reduce_spec (mulU a b)
  exact ⟨c, by rw [mul_eq, hc], by rw [hcv, redU_mulU]⟩

end PcsProofs.Field
