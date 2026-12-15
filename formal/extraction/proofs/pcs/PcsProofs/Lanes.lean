import PcsProofs.Field

/-!
# `stable_primitives::field::lanes`: eight values side by side

The portable lane types the prover's kernels compute with: `F64x8` and `F192x8`, eight field
elements, and `Acc8`, eight unreduced products whose sums are reduced once. In the extraction
each is an array of eight, so a lane value stands for the list of what its eight entries stand
for (`es`, `ks`), and an operation is the field's, entry by entry.

A product is stated with its reduction, as the pair the callers run. The remaining operations
(`from_array`, `to_array`, `load`, `store`, `Acc8::sum`) and what an unreduced value stands for
are stated by the task that proves this file.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_primitives.field.lanes

namespace PcsProofs.Lanes

/-- `F192x8::splat` is eight copies. -/
theorem splat_spec (e : F192) :
    ∃ a, portable.F192x8.splat e = ok a ∧ es a.val = List.replicate 8 (toE e) := by
  sorry

/-- `F192x8`'s sum is `E`'s, entry by entry. -/
theorem add_spec (a b : portable.F192x8) :
    ∃ c, portable.F192x8.Insts.CoreOpsArithAddF192x8F192x8.add a b = ok c ∧
      es c.val = List.zipWith (· + ·) (es a.val) (es b.val) := by
  sorry

/-- `F192x8`'s unreduced product, reduced, is `E`'s, entry by entry. -/
theorem mul_reduce_spec (a b : portable.F192x8) :
    ∃ u c, portable.F192x8.mul_unreduced a b = ok u ∧ portable.Acc8.reduce u = ok c ∧
      es c.val = List.zipWith (· * ·) (es a.val) (es b.val) := by
  sorry

/-- `F192x8`'s unreduced product with `K` words, reduced, is `E`'s with each word embedded,
entry by entry. -/
theorem mul_base_reduce_spec (a : portable.F192x8) (k : portable.F64x8) :
    ∃ u c, portable.F192x8.mul_base_unreduced a k = ok u ∧ portable.Acc8.reduce u = ok c ∧
      es c.val = List.zipWith (fun x y ↦ x * ofK y) (es a.val) (ks k.val) := by
  sorry

end PcsProofs.Lanes
