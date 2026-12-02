import LeanXmssProofs.Common
import Keccak256Proofs.PathFold

/-!
# `layer_root` with a visitor that only returns is `layer_root_unwatched`

`scheme::layer_root` computes a layer's codeword and, over `keccak256::path_fold`, the root its
leaf reaches, showing every pair of children to a visitor; `scheme::layer_root_unwatched`, which a
patch adds for `verify`, is the same over `keccak256::path_root`, with no visitor. They are equal,
as computations, whenever the visitor's calls return
(`Keccak256Proofs.path_fold_eq_path_root_of_inv`).

The two differ in nothing else: the same `wots_leaf` and the same `None` where it has no
codeword, the same cast of the key index and the same slice of the path, and node closures that
capture the same pair and have the same `call`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Keccak256Proofs

namespace LeanXmssProofs

universe u

/-- **`layer_root` with a visitor whose calls return is `layer_root_unwatched`**, as
computations: the same `Option` of a codeword and a root, or the same failure. `inv` is any
property of the visitor's states that holds of the one passed and that every call keeps while
returning. -/
theorem layer_root_eq_layer_root_unwatched_of_inv {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (inv : T0 → Prop) (hv : VisitorReturns vinst inv) (pp : Array Std.U8 16#usize)
    (layer : Std.Usize) (e : Std.U32) (message : Slice Std.U8)
    (signature : lean_xmss.scheme.LayerSignature) (on_children : T0) (hinv : inv on_children) :
    lean_xmss.scheme.layer_root vinst pp layer e message signature on_children =
      lean_xmss.scheme.layer_root_unwatched pp layer e message signature := by
  have key : ∀ (leaf : Array Std.U8 16#usize) (i : Std.Usize) (s : Slice (Array Std.U8 16#usize)),
      keccak256.path_fold vinst
          (lean_xmss.scheme.layer_root.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8162ArrayU816
            vinst) leaf i s on_children (pp, layer) =
        keccak256.path_root
          lean_xmss.scheme.layer_root_unwatched.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8162ArrayU816
          leaf i s (pp, layer) :=
    fun leaf i s => (path_fold_eq_path_root_of_inv vinst _ inv hv leaf i s on_children (pp, layer)
      hinv).trans rfl
  unfold lean_xmss.scheme.layer_root lean_xmss.scheme.layer_root_unwatched
  simp only [key]

/-- The same with no invariant: every call of the visitor returns, from every state. -/
theorem layer_root_eq_layer_root_unwatched {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (hv : ∀ (s : T0) (ch : Array (Array Std.U8 16#usize) 2#usize),
      ∃ s', vinst.call_mut s ch = ok ((), s'))
    (pp : Array Std.U8 16#usize) (layer : Std.Usize) (e : Std.U32) (message : Slice Std.U8)
    (signature : lean_xmss.scheme.LayerSignature) (on_children : T0) :
    lean_xmss.scheme.layer_root vinst pp layer e message signature on_children =
      lean_xmss.scheme.layer_root_unwatched pp layer e message signature :=
  layer_root_eq_layer_root_unwatched_of_inv vinst (fun _ => True)
    (fun s ch _ => (hv s ch).imp fun _ h => ⟨h, trivial⟩) pp layer e message signature on_children
    trivial

/-- **`layer_root` with the visitor that does nothing is `layer_root_unwatched`**: at
`Keccak256Proofs.NoVisit`, the model of the closure `|_| {}` that the source's `verify` passes. -/
theorem layer_root_noVisit (pp : Array Std.U8 16#usize) (layer : Std.Usize) (e : Std.U32)
    (message : Slice Std.U8) (signature : lean_xmss.scheme.LayerSignature) :
    lean_xmss.scheme.layer_root (NoVisit.fnMut _) pp layer e message signature (() : NoVisit) =
      lean_xmss.scheme.layer_root_unwatched pp layer e message signature :=
  layer_root_eq_layer_root_unwatched_of_inv _ _ (NoVisit.returns _) pp layer e message signature ()
    trivial

end LeanXmssProofs
