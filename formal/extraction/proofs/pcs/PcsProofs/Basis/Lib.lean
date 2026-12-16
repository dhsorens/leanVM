import PcsProofs.Multilinear

/-!
# What the basis's proofs share

`rust_run`, which runs a body's steps to its result, and a `usize`'s shift and low bit.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.Basis

/-- `rust_run [h₁, …, hₙ]`: closes a goal `(do let x₁ ← m₁; …; let xₙ ← mₙ; k) = r`, with
`hᵢ : mᵢ = ok vᵢ`, when `k` at the values `vᵢ` is `r` by definition. -/
syntax "rust_run" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rust_run []) => `(tactic| rfl)
  | `(tactic| rust_run [$h]) =>
    `(tactic| (refine (Keccak256Proofs.bind_of_eq $h _).trans ?_; rfl))
  | `(tactic| rust_run [$h, $hs,*]) =>
    `(tactic| (refine (Keccak256Proofs.bind_of_eq $h _).trans ?_; rust_run [$hs,*]))

/-- `x >> s`, for a shift below the width. -/
theorem usize_shr (x s : Std.Usize) (hs : s.val < System.Platform.numBits) :
    ∃ z : Std.Usize, x >>> s = ok z ∧ z.val = x.val >>> s.val := by
  have : x >>> s ⦃ z => z.val = x.val >>> s.val ⦄ := by step*
  exact WP.spec_imp_exists this

/-- `x & 1` is the low bit. -/
theorem usize_and_one (x : Std.Usize) : (x &&& 1#usize).val = x.val % 2 := by
  simp [Nat.and_one_is_mod]

end PcsProofs.Basis
