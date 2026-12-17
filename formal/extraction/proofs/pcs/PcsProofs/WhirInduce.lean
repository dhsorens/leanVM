import PcsProofs.Reps
import PcsProofs.Field
import PcsProofs.PoolSpec

/-!
# `whir_induce.rs`: a level's query table

The weight a level's queries add: entry `j` is `Σ_q w_q·X_j(x_q)`, `X_j` the novel basis
polynomial of the coefficient `j`, which is the statement's `queryTableA`
(`formal/Statement/Prover/Whir.lean`): the queries' tensor products of `(1, Ŵ_c(x_q))` summed
with the weights.

The Rust splits a coefficient's bits in two halves and builds a tensor for each, a task of the
pool per run of coefficients that share the high half. `novel_basis_at` reads `Ŵ_c(x)` off the
verifier's `Subspace`, whose theorem is `VerifierProofs/Whir/Subspace.lean`'s.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.WhirInduce

/-- **`novel_basis_at` gives `Ŵ_c(x)`** for every `c < mu`, the statement's `hatAt`, from the
subspace built for `mu`. -/
theorem novel_basis_at_spec (subspace : verifier.whir.Subspace) (mu : Nat)
    (hs : VerifierProofs.Subspace.Rep subspace mu) (x : Std.Usize) :
    ∃ v, whir_induce.novel_basis_at subspace x = ok v ∧ mu ≤ v.length ∧
      ∀ c, c < mu → (tableK v.val).getD c 0 = hatAt c x.val := by
  sorry

/-- **`tensor` is the statement's tensor product** (`tensorA`): entry `j` is the product of the
`s[k]` over the bits `k` of `j`. -/
theorem tensor_spec (s : Slice F64) (h : 2 ^ s.length ≤ Usize.max) :
    ∃ t, whir_induce.tensor s = ok t ∧ tableK t.val = tensorA (ks s.val) := by
  sorry

/-- **`induce_basis` is the statement's query table** (`queryTableA`), of as many weights as
queries. -/
theorem induce_basis_spec (h64 : System.Platform.numBits = 64) (mu : Std.Usize)
    (queries : Slice Std.Usize) (weights : Slice F192) (hmu : mu.val < 64)
    (hlen : queries.length = weights.length) :
    ∃ v, whir_induce.induce_basis mu queries weights = ok v ∧
      tableE v.val = queryTableA mu.val (nats queries.val) (es weights.val) := by
  sorry

end PcsProofs.WhirInduce
