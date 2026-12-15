import PcsProofs.Defs

/-!
# What the pool's entry points return: the trusted specification

`stable_parallel`'s entry points run tasks on threads, through raw pointers and atomics, which the
extraction does not translate: each is opaque, a signature with no body
(`Parallel/Assumptions/FunsExternal.lean`). This file says what each returns, as an axiom of its
own name. They are the trust base of every theorem that passes through the pool, listed in the
package's `axioms` file and printed by `#print axioms`. Nothing else in the package assumes
anything of the pool, and a sequential form of an entry point may be used only once it is proved
from the axiom here.

Each axiom is the entry point's documented contract (`crates/stable_prover/parallel/src/lib.rs`),
for tasks that return: a task that panics is outside it.

* `map_collect n f` is `(0..n).map(f).collect()`.
* `map_reduce n identity map reduce` is the fold of the `map`s under `reduce` from `identity()`.
  The pool groups the partial results by which worker claimed which index, so the axiom is for a
  `reduce` that is associative and commutative with `identity()` neutral, as the Rust asks.
* `filled n x` is `n` copies of `x`.
* `num_threads` returns a positive count. It shapes how callers split their tasks, and a theorem
  about a caller shows that its result does not depend on the count.

Two entry points have no specification here. `chunks_mut` hands each task a `&mut` chunk, which
the model's closure type has no place to return, so no caller of it is translated as it stands: a
caller gets its body by a patch that no longer calls it. `find_first` is reached only from the
transcript's grind, which is specified whole (`GrindSpec.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)

namespace PcsProofs.Pool

/-- **`map_collect n f` is the list of `f i` for `i < n`**, when every task returns. -/
axiom map_collect_spec {T F : Type} (inst : core.ops.function.Fn F Std.Usize T) (n : Std.Usize)
    (f : F) (g : Nat → T) (h : ∀ i : Std.Usize, i.val < n.val → inst.call f i = ok (g i.val)) :
    ∃ v, stable_parallel.map_collect inst n f = ok v ∧ v.val = (List.range n.val).map g

/-- **`map_reduce n identity map reduce` is the fold of `map i`, `i < n`, under `reduce` from
`identity()`**, when every task returns and `reduce` is the total operation `op`, associative and
commutative, with `identity()` neutral. -/
axiom map_reduce_spec {T ID M R : Type} (instId : core.ops.function.FnOnce ID Unit T)
    (instM : core.ops.function.Fn M Std.Usize T) (instR : core.ops.function.Fn R (T × T) T)
    (n : Std.Usize) (identity : ID) (map : M) (reduce : R) (e : T) (g : Nat → T) (op : T → T → T)
    (hid : instId.call_once identity () = ok e)
    (hmap : ∀ i : Std.Usize, i.val < n.val → instM.call map i = ok (g i.val))
    (hred : ∀ a b, instR.call reduce (a, b) = ok (op a b))
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    (hneutral : ∀ a, op e a = a) :
    stable_parallel.map_reduce instId instM instR n identity map reduce =
      ok ((List.range n.val).foldl (fun acc i ↦ op acc (g i)) e)

/-- **`filled n x` is `n` copies of `x`.** -/
axiom filled_spec {T : Type} (inst : core.marker.Copy T) (n : Std.Usize) (x : T) :
    ∃ v, stable_parallel.filled inst n x = ok v ∧ v.val = List.replicate n.val x

/-- **`num_threads` returns a positive count.** -/
axiom num_threads_spec : ∃ n : Std.Usize, stable_parallel.num_threads = ok n ∧ 0 < n.val

end PcsProofs.Pool
