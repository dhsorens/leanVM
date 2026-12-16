import PcsProofs.Defs

/-!
# `stable_primitives::field`: the prover's `K` and `E`

The operations of `F64` and `F192` the WHIR prover reaches, each the statement's on the values
the arguments stand for (`toK`, `toE`). The stable prover's fields are not the verifier's code:
`F64`'s product is a carry-less product and a reduction of their own
(`crates/stable_prover/primitives/src/field/gf2_64.rs`), so these are proved here and not taken
from `VerifierProofs/Field.lean`, whose lemmas on carry-less products apply.

The lane types (`F64x8`, `F192x8`, `Acc8`), eight values side by side with sums reduced once,
have no theorem of their own here: a function that computes with them is specified by what it
returns, and their lemmas are helpers of this file's directory.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_primitives.field

namespace PcsProofs.Field

/-- `F64`'s sum is `K`'s. -/
theorem f64_add_spec (a b : F64) :
    ∃ c, gf2_64.F64.Insts.CoreOpsArithAddF64F64.add a b = ok c ∧ toK c = toK a + toK b := by
  sorry

/-- `F64`'s product is `K`'s. -/
theorem f64_mul_spec (a b : F64) :
    ∃ c, gf2_64.F64.Insts.CoreOpsArithMulF64F64.mul a b = ok c ∧ toK c = toK a * toK b := by
  sorry

/-- `F192::ZERO` is `0`. -/
theorem zero_spec : ∃ c, gf2_64x3.F192.ZERO = ok c ∧ toE c = 0 := by
  sorry

/-- `F192::ONE` is `1`. -/
theorem one_spec : ∃ c, gf2_64x3.F192.ONE = ok c ∧ toE c = 1 := by
  sorry

/-- `F192`'s sum is `E`'s. -/
theorem add_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add a b = ok c ∧ toE c = toE a + toE b := by
  sorry

/-- `F192`'s product is `E`'s. -/
theorem mul_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul a b = ok c ∧ toE c = toE a * toE b := by
  sorry

/-- `mul_base` is the product with a `K` word embedded. -/
theorem mul_base_spec (a : F192) (k : F64) :
    ∃ c, gf2_64x3.F192.mul_base a k = ok c ∧ toE c = toE a * ofK (toK k) := by
  sorry

/-- `F192::from(F64)` is the embedding `ofK`. -/
theorem from_f64_spec (k : F64) :
    ∃ c, gf2_64x3.F192.Insts.CoreConvertFromF64.from k = ok c ∧ toE c = ofK (toK k) := by
  sorry

/-- `to_limbs`, as the transcript's scalar: the three limbs in order. -/
theorem to_limbs_spec (a : F192) :
    scalar.to_limbs a = ok (Array.make 3#usize [a.c0, a.c1, a.c2]) := by
  sorry

/-- `from_limbs`, as the transcript's scalar: the element of those limbs. -/
theorem from_limbs_spec (c0 c1 c2 : Std.U64) :
    scalar.from_limbs (Array.make 3#usize [c0, c1, c2]) = ok ⟨c0, c1, c2⟩ := by
  sorry

/-- `powers x n` is the statement's `powers`: `1, x, …, x^(n-1)`. -/
theorem powers_spec (x : F192) (n : Std.Usize) :
    ∃ v, powers x n = ok v ∧ es v.val = Verifier.powers (toE x) n.val := by
  sorry

/-- `dot` is the statement's `dot`, on slices as long as each other. -/
theorem dot_spec (a b : Slice F192) (h : a.length = b.length) :
    ∃ c, dot a b = ok c ∧ toE c = Verifier.dot (es a.val) (es b.val) := by
  sorry

end PcsProofs.Field
