import PcsProofs.WhirCommit
import PcsProofs.WhirRounds
import PcsProofs.WhirInduce
import PcsProofs.WhirLanes

/-!
# `whir.rs`: the levels

`open` is the script's `levelsA` (`formal/Statement/Prover/Whir.lean`) against the program's
`whirLevels`, from level 0's rounds and the stack's oracle to the end of both. A level folds
(`WhirRounds.lean`); below the last it commits the folded polynomial (`WhirCommit.lean`), sends
its value at an out-of-domain point, grinds, draws the queries and `λ`, opens its own oracle, and
glues the out-of-domain and query weights into the weight (`WhirInduce.lean`); the last level
sends the folded polynomial, grinds, draws the queries, opens, and runs the tail sumcheck
(`Multilinear.lean`).

The level loop glues the queries' weights as `induce_basis` of `λ^(q+2)`, where the statement
scales `queryTableA` of `λ^q` by `λ²` (`glueTablesA`): the table is linear in its weights.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.Whir

/-! ## The levels -/

/-- **`open` is the script's levels against the program's**: from level 0's rounds, which stand
for the weight table `w` and the polynomial table `p` of the stack, and the stack's oracle, the
only commitment so far, the Rust runs every level of the ladder, and the proof its transcript
holds at the end is the one the statement's run completes. -/
theorem open_at (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (h64 : System.Platform.numBits = 64) (ps : PS)
    (config : verifier.whir.WhirConfig) (level0 : whir_lanes.LaneRounds)
    (committed : whir.ProverData) (μ R : Nat) (levels : List Whir.Level) (w p : Array E)
    (tree : Tree) (lanes : Nat) (laneFolds : Nat) (basis : List E → E) (s : WhirState)
    (proof : Bytes) (hladder : Whir.ladder μ R = some levels)
    (hconfig : VerifierProofs.toLevels config.folds.val config.log_inv_rates.val
      config.queries.val = levels)
    (hcount : config.folds.length = config.log_inv_rates.length ∧
      config.queries.length = config.folds.length)
    (hdata : DataIs committed tree lanes) (hw : w.size = 2 ^ μ) (hp : p.size = 2 ^ μ)
    (hrounds : Rounds laneRounds LaneDone Whir.initialFold level0 (w, p))
    (hclaims : s.alphas = [])
    (h : At fuel ps (whirLevels μ laneFolds basis 0 levels s) (levelsA μ levels w p)
      [(tree, lanes)] proof) :
    ∃ ps', whir.open ps config level0 committed = ok ps' ∧ proofOf ps' = proof := by
  sorry

end PcsProofs.Whir
