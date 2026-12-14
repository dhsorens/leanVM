import Verifier
import Statement.Verifier.Lib
import Keccak256Proofs.Common

/-!
# How the Rust verifier's values stand for the statement's

The statement's fields are `LeanVM.Parameters.K`, a 64-bit lane, and `E`, three of them
(`formal/Statement/Field.lean`). The Rust `K` is a `u64` and `E` three `u64` limbs
(`crates/verifier/src/field.rs`), so each stands for the statement's value with the same bits.
Every other file of the package states its theorems through these maps.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters

namespace VerifierProofs

/-- The 64-bit lane a Rust `u64` holds. -/
def lane (x : Std.U64) : UInt64 := UInt64.ofBitVec x.bv

/-- The statement's `K` word a Rust `K` stands for: the same 64 bits. -/
def toK (x : verifier.field.K) : K := ⟨lane x⟩

/-- The statement's `E` element a Rust `E` stands for: limb by limb. -/
def toE (x : verifier.field.E) : E := ⟨⟨lane x.c0⟩, ⟨lane x.c1⟩, ⟨lane x.c2⟩⟩

end VerifierProofs
