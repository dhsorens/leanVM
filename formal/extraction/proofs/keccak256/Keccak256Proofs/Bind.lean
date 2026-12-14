import Keccak256Proofs.Defs

/-!
# Stepping through a computation

A computation's first step replaced by the value it returns (`bind_of_eq`): how the proofs of `hash`,
`adrs` and `frame` walk an extracted body whose steps are each known to return.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace Keccak256Proofs

/-- A bind whose first computation returns. -/
theorem bind_of_eq {α β : Type} {x : RustM α} {v : α} (h : x = ok v) (k : α → RustM β) :
    (do let y ← x; k y) = k v := by
  rw [h]
  exact Aeneas.Std.bind_ok _ _

end Keccak256Proofs
