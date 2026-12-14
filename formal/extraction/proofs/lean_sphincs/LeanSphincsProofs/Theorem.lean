import Keccak256Proofs.Keccak
import LeanSphincsProofs.Verify
import LeanSphincsProofs.Fields

/-!
# The theorem

The Rust `verify` of `crates/lean_sphincs`, as extracted, returns on every input, and returns what
the statement's verification does (`formal/Statement/LeanSphincs.lean`). Nothing is assumed: every
function on its path is extracted with its body, down to the Keccak-f[1600] permutation of
`keccak256` (`Keccak256Proofs.Keccak`). Each function's theorem is proved in the file beside this
one that its name suggests; here they are composed.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Sphincs
open LeanVM.Semantics (KeccakState)
open Keccak256Proofs

namespace LeanSphincsProofs

/-- **The extracted `verify` computes the statement's verification** on the bytes the Rust key,
message and signature stand for, over any permutation the hasher computes Keccak-256 over. -/
theorem verify_bytes_spec {π : KeccakState → KeccakState} (H : HasherSpec π)
    (pk : lean_sphincs.scheme.LeanSphincsPublicKey) (m : Array Std.U8 36#usize)
    (sig : lean_sphincs.scheme.LeanSphincsSignature) :
    lean_sphincs.scheme.verify pk m sig = ok (Id.run (Sphincs.verify (inId π)
      (toPublicKey pk) (toMessage m) (toSignature sig))) := by
  rw [verify_eq_verdict H pk m sig, ← verifyBytes_eq_verdict pk m sig]
  rfl

/-- **The extracted `verify` is leanSPHINCS verification as deployed**, `Sphincs.verifyWithKeccak`,
the function the end statement's unforgeability is about (`Statement/Theorems.lean`). -/
theorem verify_eq_verifyWithKeccak (pk : lean_sphincs.scheme.LeanSphincsPublicKey)
    (m : Array Std.U8 36#usize) (sig : lean_sphincs.scheme.LeanSphincsSignature) :
    lean_sphincs.scheme.verify pk m sig =
      ok (verifyWithKeccak (toPublicKey pk) (toMessage m) (toSignature sig)) :=
  verify_bytes_spec (hasherSpec_of_sponge spongeSpec) pk m sig

end LeanSphincsProofs
