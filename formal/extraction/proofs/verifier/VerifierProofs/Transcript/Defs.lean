import VerifierProofs.Hash
import VerifierProofs.Field

/-!
# How the Rust transcript stands for the statement's verifier state

The representation the transcript layer's theorems are stated through
(`VerifierProofs/Transcript.lean`): the statement's sponge a Rust `Sponge` holds (`toSponge`), the
statement's `VerifierProgramState` a Rust `Transcript` holds (`toVState`), the invariant a Rust
transcript keeps (`Transcript.WF`), the statement's run over Keccak-f[1600] (`runV`), and what it
means for a Rust result to agree with that run (`Agrees`).

The Rust `Transcript` holds no roots: the caller keeps each root it read and passes it back to
`merkle`. The statement's state lists them (`VerifierProgramState.roots`), so `toVState` takes that
list from the caller.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

/-- The permutation the deployed verifier runs the statement's sponge and hashes over:
Keccak-f[1600], in the identity monad. -/
abbrev perm : KeccakState → Id KeccakState := keccakF1600

/-- The statement's sponge a Rust `Sponge` stands for: the same lanes, the first `n_pending`
waiting scalars with their tags, and the challenge a grind drew. -/
def toSponge (s : transcript.Sponge) : Sponge where
  state := toState s.state
  pending := (s.pending.val.take s.n_pending.val).map fun p ↦ (toE p.1, p.2.val)
  ground := Option.map toE s.ground

/-- The statement's opening a Rust `MerklePath` stands for. -/
def toOpening (p : merkle.MerklePath) : Opening where
  leafIndex := p.leaf_index.val
  leaf := p.leaf.val.map toK
  path := p.siblings.val.map toDigest

/-- What a Rust `Read` stands for: its scalars and its openings, in order. -/
def toRead (r : transcript.Read) : Read where
  scalars := r.scalars.val.map toE
  openings := r.openings.val.map fun paths ↦ paths.val.map toOpening

/-- **The statement's verifier state a Rust `Transcript` stands for**, given the roots read so
far, which the Rust caller holds: the sponge, the bytes between the cursors, and what was read. -/
def toVState (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) :
    VerifierProgramState where
  sponge := toSponge t.sponge
  proof := bytes t.proof.val
  roots := roots
  read := toRead t.read

/-- What a Rust `Sponge` keeps: at most `RATE_SCALARS` scalars wait. -/
def Sponge.WF (s : transcript.Sponge) : Prop := s.n_pending.val ≤ 4

/-- What a Rust `Transcript` keeps, from `Transcript::new` on: at most `RATE_SCALARS` scalars
wait, and the scalars read fit a `Vec`, each having taken at least 16 bytes of a proof that fits a
slice (a scalar is 24 bytes, a digest's two halves 32). -/
structure Transcript.WF (t : transcript.Transcript) : Prop where
  sponge : Sponge.WF t.sponge
  scalars : 16 * t.read.scalars.length + t.proof.length ≤ Usize.max

/-- The statement's run of a verifier program over Keccak-f[1600]. -/
def runV {α : Type} (program : VerifierProgram α) (s : VerifierProgramState) :
    Option (α × VerifierProgramState) :=
  Id.run (run perm program s)

/-- **A Rust result agrees with a run of the statement**: `Ok` with a value and a transcript that
stand for the value and the state the run returns, an error where the run rejects. -/
def Agrees {α β : Type} (f : α → β) (roots : List (Digest256 × Nat × Nat × Nat))
    (r : core.result.Result α VerifierError) (t' : transcript.Transcript)
    (o : Option (β × VerifierProgramState)) : Prop :=
  match r with
  | .Ok a => o = some (f a, toVState roots t')
  | .Err _ => o = none

/-- The words a Rust `Vec<K>` stands for. -/
def toRow (row : alloc.vec.Vec field.K) : List K := row.val.map toK

/-- The rows a Rust `Vec<Vec<K>>` stands for. -/
def toRows (rows : alloc.vec.Vec (alloc.vec.Vec field.K)) : List (List K) := rows.val.map toRow

/-- The scalars a Rust `Vec<E>` stands for. -/
def toEs (v : alloc.vec.Vec field.E) : List E := v.val.map toE

end VerifierProofs
