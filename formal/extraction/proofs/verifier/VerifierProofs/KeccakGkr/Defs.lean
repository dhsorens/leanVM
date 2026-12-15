import VerifierProofs.Bus.Defs

/-!
# How the Rust Keccak reduction's values stand for the statement's

The representation the Keccak reduction's theorems (`VerifierProofs/KeccakGkr.lean`) are stated
through. A slice or a vector of `E` stands for the list of the statement's scalars it holds
(`toEs`, or `s.val.map toE` for a slice), as everywhere in this package.

* A Rust `KeccakShape` holds the batch's size and how often a state is committed. The statement's
  reduction takes the first as an argument and fixes the second (`keccakDepth`): `ShapeRep`.
* A Rust `Claim` is the statement's `KeccakClaim`, field by field: `toClaim`.
* A Rust `Window` is the statement's `Window`, field by field: `toWindow`.
* The reduction's result, the opening's point and its slices, is the pair of the two lists:
  `toOpened`. A claim the reduction takes, its weights and its value, is `toWeighted`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.KeccakGkr

/-- **A Rust `KeccakShape` stands for the statement's reduction over `2^logSteps` steps**: it has
that many, and commits a state every `keccakDepth` rounds, the one depth the statement has. -/
structure ShapeRep (shape : keccak.KeccakShape) (logSteps : ℕ) : Prop where
  logSteps : shape.log_steps.val = logSteps
  depth : shape.depth.val = keccakDepth

/-- The statement's claim a Rust `Claim` stands for: field by field. -/
def toClaim (c : keccak.Claim) : KeccakClaim :=
  ⟨toE c.value, toEs c.mu, toEs c.point, toEs c.weights⟩

/-- The statement's window a Rust `Window` stands for: field by field. -/
def toWindow (w : keccak.Window) : Window := ⟨w.slot.val, w.from.val, w.len.val, w.to.val⟩

/-- What the reduction returns: the opening's point and its slices. -/
def toOpened (p : alloc.vec.Vec field.E × alloc.vec.Vec field.E) : List E × List E :=
  (toEs p.1, toEs p.2)

/-- A claim the reduction takes, as `keccak_claims` returns it: its weights and its value. -/
def toWeighted (p : alloc.vec.Vec field.E × field.E) : List E × E := (toEs p.1, toE p.2)

end VerifierProofs.KeccakGkr
