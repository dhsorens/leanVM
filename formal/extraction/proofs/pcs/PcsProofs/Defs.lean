import VerifierProofs.Whir.Defs
import Pcs
import Statement.Prover.Whir
import Statement.Prover.Run

/-!
# How the stable prover's values stand for the statement's

The stable prover's fields are `stable_primitives`'s `F64`, a `u64`, and `F192`, three `u64` limbs
(`crates/stable_prover/primitives/src/field`). Each stands for the statement's `K` or `E` with the
same bits, as the verifier's do (`VerifierProofs/Defs.lean`). A Rust slice or `Vec` of them stands
for the list of what its entries stand for, and for the array of that list where the statement's
prover holds a table (`formal/Statement/Prover/Mle.lean`).

The prover's transcript (`fiat_shamir_prover::ProverState`) holds a duplex sponge, the proof's
bytes so far and the openings so far. Its sponge keeps the waiting scalars in the rate of its
Keccak state, where the statement's `Sponge` lists them beside the state, so a Rust sponge stands
for a statement's by a relation (`FsIs`), not a map: the two give the next permutation the same
input, hold as many waiting scalars, and keep the same ground challenge.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters
open LeanVM.Protocol.Compile
open Keccak256Proofs (bytes)

namespace PcsProofs

/-- The stable prover's base field, a `u64`. -/
abbrev F64 : Type := stable_primitives.field.gf2_64.F64

/-- The stable prover's challenge field, three `u64` limbs. -/
abbrev F192 : Type := stable_primitives.field.gf2_64x3.F192

/-- The prover's transcript, as the stable prover instantiates it. -/
abbrev PS : Type :=
  fiat_shamir_prover.transcript.ProverState F192 stable_primitives.transcript.Pool

/-- The prover's Fiat-Shamir state, as the stable prover instantiates it. -/
abbrev FS : Type := fiat_shamir_prover.FiatShamirState F192

/-- `F192` as the transcript's scalar. -/
noncomputable abbrev scalar : fiat_shamir_prover.Scalar F192 :=
  stable_primitives.field.gf2_64x3.F192.Insts.Fiat_shamir_proverScalar

/-- The stable pool as the transcript's search. -/
noncomputable abbrev search : fiat_shamir_prover.Search stable_primitives.transcript.Pool :=
  stable_primitives.transcript.Pool.Insts.Fiat_shamir_proverSearch

/-- The statement's `K` word a Rust `F64` stands for: the same 64 bits. -/
def toK (x : F64) : K := ⟨VerifierProofs.lane x⟩

/-- The statement's `E` element a Rust `F192` stands for: limb by limb. -/
def toE (x : F192) : E :=
  ⟨⟨VerifierProofs.lane x.c0⟩, ⟨VerifierProofs.lane x.c1⟩, ⟨VerifierProofs.lane x.c2⟩⟩

/-- The statement's words a Rust list of `F64` stands for. -/
def ks (l : List F64) : List K := l.map toK

/-- The statement's elements a Rust list of `F192` stands for. -/
def es (l : List F192) : List E := l.map toE

/-- The statement's table a Rust list of `F64` stands for. -/
def tableK (l : List F64) : Array K := (ks l).toArray

/-- The statement's table a Rust list of `F192` stands for. -/
def tableE (l : List F192) : Array E := (es l).toArray

/-- The statement's stack a Rust stack stands for: its `n` words, the lanes the Rust does not hold
zero. -/
def padK (n : Nat) (l : List F64) : Array K := Array.ofFn (n := n) fun i ↦ (tableK l).getD i.val 0

/-- The positions a Rust list of `usize` stands for. -/
def nats (l : List Std.Usize) : List Nat := l.map (·.val)

/-! ## The transcript -/

/-- **A Rust sponge `fs` stands for the statement's sponge `sp`**: the next permutation takes the
same input from both, as many scalars wait, at most the rate's four, and the challenge a grind
drew is the same. -/
structure FsIs (fs : FS) (sp : Sponge) : Prop where
  /-- The next permutation's input. -/
  input : duplexInput sp = VerifierProofs.toState fs.state
  /-- As many scalars wait. -/
  pending : sp.pending.length = fs.n_pending.val
  /-- At most the rate's four wait. -/
  room : sp.pending.length ≤ rateScalars
  /-- The ground challenge. -/
  ground : sp.ground = Option.map toE fs.ground

/-- The openings a Rust transcript holds, as they end the proof: the last one first. -/
def openingsOf (ps : PS) : Bytes := ps.openings.val.reverse.flatMap fun o ↦ bytes o.val

/-- **The proof a Rust transcript holds**, the bytes `into_proof` returns: what it sent, then its
openings, the last one first. -/
def proofOf (ps : PS) : Bytes := bytes ps.proof.val ++ openingsOf ps

end PcsProofs
