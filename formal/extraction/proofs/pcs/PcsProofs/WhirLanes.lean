import PcsProofs.Basis
import PcsProofs.WhirLanes.Row

/-!
# `whir_lanes.rs`: level 0's fold rounds

Level 0's rounds on the weight's terms: `LaneRounds::new` projects the stack's lanes onto the
terms, `message` and `fold` are a round on the table `A` and the projections, and `finish`
returns the one lane left and the weight lifted over it.

What the rounds compute is in `Basis.lean`'s theorem, through `BasisIs`: this file's theorem
reads it as the relation `fold_rounds` takes (`Rounds`), and `row` is stated on its own.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.WhirLanes

/-- **`row` is row `l` of a table of rows of `n`**, empty past the table. The Rust computes
`l + 1` before the product, so `l` is below `usize::MAX`. -/
theorem row_spec {T : Type} (v : Slice T) (n l : Std.Usize) (hl : l.val < Usize.max)
    (h : (l.val + 1) * n.val ≤ Usize.max) :
    ∃ s, whir_lanes.row v n l = ok s ∧
      s.val = if (l.val + 1) * n.val ≤ v.length then (v.val.drop (l.val * n.val)).take n.val
        else [] :=
  row_eq v n l hl h

/-- **Level 0's rounds, on terms and a table that stand for the weight table `W`, are the
statement's rounds on `W` and the stack's table.** -/
theorem lane_rounds_spec (μ : Nat) (terms : stack_open.basis.Terms) (a : alloc.vec.Vec F192)
    (W : Array E) (hbasis : BasisIs μ terms a W) (stack : alloc.vec.Vec F64) (lanes : Nat)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hstack : stack.length = lanes * 2 ^ (μ - Whir.initialFold)) :
    ∃ l, whir_lanes.LaneRounds.new stack terms a = ok l ∧
      Rounds laneRounds LaneDone Whir.initialFold l (W, stackTableA μ (stackOf μ stack.val)) :=
  hbasis stack lanes hlanes.1 hlanes.2 hstack

end PcsProofs.WhirLanes
