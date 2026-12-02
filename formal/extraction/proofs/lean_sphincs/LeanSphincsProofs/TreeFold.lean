import LeanSphincsProofs.Common
import Keccak256Proofs.PathFold

/-!
# `tree_fold` with a visitor that only returns is `tree_root`

`scheme::tree_fold` folds a leaf and its path into a hypertree root over `keccak256::path_fold`,
showing every pair of children to a visitor; `scheme::tree_root`, which a patch adds for `verify`,
is the same over `keccak256::path_root`, with no visitor. They are equal, as computations,
whenever the visitor's calls return (`Keccak256Proofs.path_fold_eq_path_root_of_inv`).

The two differ in nothing else: the same cast of the key's leaf index, and node closures that
capture the same pair and have the same `call`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Keccak256Proofs

namespace LeanSphincsProofs

universe u

/-- **`tree_fold` with a visitor whose calls return is `tree_root`**, as computations: the same
root, or the same failure. `inv` is any property of the visitor's states that holds of the one
passed and that every call keeps while returning. -/
theorem tree_fold_eq_tree_root_of_inv {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (inv : T0 → Prop) (hv : VisitorReturns vinst inv) (pk_seed : Array Std.U8 16#usize)
    (key : lean_sphincs.wots.OtsKey) (leaf : Array Std.U8 16#usize)
    (path : Slice (Array Std.U8 16#usize)) (visit : T0) (hinv : inv visit) :
    lean_sphincs.scheme.tree_fold vinst pk_seed key leaf path visit =
      lean_sphincs.scheme.tree_root pk_seed key leaf path := by
  unfold lean_sphincs.scheme.tree_fold lean_sphincs.scheme.tree_root
  refine congrArg _ (funext fun i => ?_)
  exact (path_fold_eq_path_root_of_inv vinst
    (lean_sphincs.scheme.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8162ArrayU816
      vinst) inv hv leaf i path visit (pk_seed, key) hinv).trans rfl

/-- The same with no invariant: every call of the visitor returns, from every state. -/
theorem tree_fold_eq_tree_root {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (hv : ∀ (s : T0) (ch : Array (Array Std.U8 16#usize) 2#usize),
      ∃ s', vinst.call_mut s ch = ok ((), s'))
    (pk_seed : Array Std.U8 16#usize) (key : lean_sphincs.wots.OtsKey)
    (leaf : Array Std.U8 16#usize) (path : Slice (Array Std.U8 16#usize)) (visit : T0) :
    lean_sphincs.scheme.tree_fold vinst pk_seed key leaf path visit =
      lean_sphincs.scheme.tree_root pk_seed key leaf path :=
  tree_fold_eq_tree_root_of_inv vinst (fun _ => True)
    (fun s ch _ => (hv s ch).imp fun _ h => ⟨h, trivial⟩) pk_seed key leaf path visit trivial

/-- **`tree_fold` with the visitor that does nothing is `tree_root`**: at
`Keccak256Proofs.NoVisit`, the model of the closure `|_| ()` that the source's `verify` passes. -/
theorem tree_fold_noVisit (pk_seed : Array Std.U8 16#usize) (key : lean_sphincs.wots.OtsKey)
    (leaf : Array Std.U8 16#usize) (path : Slice (Array Std.U8 16#usize)) :
    lean_sphincs.scheme.tree_fold (NoVisit.fnMut _) pk_seed key leaf path (() : NoVisit) =
      lean_sphincs.scheme.tree_root pk_seed key leaf path :=
  tree_fold_eq_tree_root_of_inv _ _ (NoVisit.returns _) pk_seed key leaf path () trivial

end LeanSphincsProofs
