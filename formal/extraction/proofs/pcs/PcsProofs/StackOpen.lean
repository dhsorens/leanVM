import PcsProofs.Whir

/-!
# `stack_open.rs`: the commitment to the stack and its opening

The stable prover's two entry points into the PCS, against the statement's honest script
(`honestScript`, `formal/Statement/Prover/Prove.lean`).

`commit` is the script's second and third steps: commit the stack's level-0 word, then the
out-of-domain sample (`oodFast`), against the verifier's `commitStack` and `readOod`.

`open` is its last two: ring switching (`ringFast`), then the stacked opening (`openingFast`)
of the ring-switched claim, the column claims and the out-of-domain claim, against the
verifier's `ringSwitch` and `verifyStackedOpening` (`openingProgram`, `openingScript`,
`Reps.lean`). The Rust samples the map's sixteen challenges and the batching challenge, builds
the weight's terms (`Basis.lean`), and runs the levels (`Whir.lean`).

`Theorem.lean` restates both without `At`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.StackOpen

/-- **`qkeccak_vars` is the length of the first ring claim's point**, zero with none. -/
theorem qkeccak_vars_spec (ring : stack_open.RingSwitchOpen) :
    ∃ n, stack_open.RingSwitchOpen.qkeccak_vars ring = ok n ∧
      n.val = ((ring.points.val.map (·.length)).head?).getD 0 := by
  sorry

variable {α β : Type}

/-- **`commit` is the script's commitment and out-of-domain sample against the verifier's**:
the oracle it returns stands for the tree the run builds, its claim is the sampled point, and
the transcript stands after both, the tree among the run's. -/
theorem commit_at (fuel : Nat) (h64 : System.Platform.numBits = 64) (ps : PS)
    (stack : Slice F64) (log_n log_inv_rate : Std.Usize) (lanes : Nat)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hlen : stack.length = lanes * 2 ^ (log_n.val - Whir.initialFold))
    (kP : StackClaim → VerifierProgram α) (kS : List E × E → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps
      ((commitStack log_n.val log_inv_rate.val lanes).bind fun _ ↦ (readOod log_n.val).bind kP)
      ((Script.commitS (stackWordFast log_n.val log_inv_rate.val
          (stackOf log_n.val stack.val))).bind fun _ ↦
        (oodFast log_n.val (stackOf log_n.val stack.val)).bind kS) cs proof) :
    ∃ committed ps', stack_open.commit ps stack log_n log_inv_rate = ok (committed, ps') ∧
      committed.log_n = log_n ∧ committed.log_inv_rate = log_inv_rate ∧
      committed.ood.offset.val = 0 ∧ committed.ood.low_point.length = log_n.val ∧
      DataIs committed.prover_data
        (treeOf (log_n.val - Whir.initialFold + log_inv_rate.val)
          (stackWordFast log_n.val log_inv_rate.val (stackOf log_n.val stack.val))) lanes ∧
      At fuel ps'
        (kP (fun x ↦ eqEval (es committed.ood.low_point.val) x,
          mleK (stackOf log_n.val stack.val) (es committed.ood.low_point.val)))
        (kS (es committed.ood.low_point.val,
          mleK (stackOf log_n.val stack.val) (es committed.ood.low_point.val)))
        (cs ++ [(treeOf (log_n.val - Whir.initialFold + log_inv_rate.val)
          (stackWordFast log_n.val log_inv_rate.val (stackOf log_n.val stack.val)), lanes)])
        proof := by
  sorry

/-- **`open` is the honest script's ring switching and stacked opening against the
verifier's**: for a stack of whole lanes, the oracle of its commitment, column claims the layout
places, one ring-switched claim on `q_keccak`, and the commitment's out-of-domain claim, the
Rust returns, and the proof its transcript holds is the one the statement's run completes. -/
theorem open_at (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (h64 : System.Platform.numBits = 64) (ps : PS)
    (committed : stack_open.Committed) (stack : alloc.vec.Vec F64)
    (point_claims : Slice stack_open.StackClaim) (ring : stack_open.RingSwitchOpen)
    (layout : Layout) (columns : List ColumnClaim) (point slices : List E) (value : E)
    (tree : Tree) (lanes : Nat) (proof : Bytes) (hμ : committed.log_n.val = layout.stackLog)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hstack : stack.length = lanes * 2 ^ (layout.stackLog - Whir.initialFold))
    (hdata : DataIs committed.prover_data tree lanes)
    (hood : committed.ood.offset.val = 0 ∧ committed.ood.low_point.length = layout.stackLog)
    (hcolumns : List.Forall₂ (ColumnIs layout) point_claims.val columns)
    (hring : RingIs layout ring point)
    (h : At fuel ps
      (openingProgram layout committed.log_inv_rate.val point slices columns
        (es committed.ood.low_point.val) value)
      (openingScript layout committed.log_inv_rate.val (stackOf layout.stackLog stack.val) point
        slices columns (es committed.ood.low_point.val) value)
      [(tree, lanes)] proof) :
    ∃ ps', stack_open.open ps committed stack point_claims ring = ok ps' ∧
      proofOf ps' = proof := by
  sorry

end PcsProofs.StackOpen
