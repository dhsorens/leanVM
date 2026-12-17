import PcsProofs.StackOpen

/-!
# The stable WHIR prover computes the statement's honest prover

The end theorems of the package, on the two entry points of `crates/stable_prover/pcs`
(`stack_open.rs`), as hax extracts them.

`open_eq`: from a transcript whose sponge stands for the statement's sponge `sp`, if the
statement's run of the honest script's ring switching and stacked opening (`openingScript`)
against the verifier's (`openingProgram`) writes the bytes `rest` and reaches the program's end,
then `stack_open::open` returns, and the proof its transcript holds is what it held, then
`rest`, where the openings it already held follow. `commit_eq` is the same for
`stack_open::commit`, the script's commitment and out-of-domain sample, with the oracle it
returns standing for the tree the run builds.

The run is `runTo` (`Run.lean`), whose bytes are `runFrom`'s (`run_bytes`): `runFrom` of
`formal/Statement/Prover/Run.lean` over Keccak-f[1600], with whether the verifier's program
reached its end. The hypothesis that it did is the statement's completeness for the honest
script, and that it returned at all is that every proof-of-work search found a nonce below
`fuel`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs

/-- **A run's bytes are `runFrom`'s.** -/
theorem run_bytes (fuel : Nat) {α β : Type} (P : VerifierProgram α) (S : Script β) (sp : Sponge)
    (cs : List (Tree × Nat)) (rest : Bytes) (reached : Bool)
    (h : runTo fuel P (some S) sp cs = some (rest, reached)) :
    Id.run (runFrom perm fuel P (some S) sp cs) = some rest := by
  rw [← runTo_fst, h]
  rfl

/-- **`stack_open::commit` computes the honest script's commitment and out-of-domain sample.**
For `lanes` whole lanes of a stack of `2^log_n` words: if the statement's run of the script's
commitment to the stack's level-0 word and of its out-of-domain sample, then any script `kS`,
against the verifier's `commitStack` and `readOod`, then any program `kP`, writes `rest` and
reaches the end, then the Rust returns; its oracle stands for the statement's tree; its claim is
the sampled point `z`; and from the transcript it leaves, with the tree among the run's, the run
of `kS` against `kP` at `z` and the stack's multilinear there completes the same proof. -/
theorem commit_eq (fuel : Nat) (h64 : System.Platform.numBits = 64) (ps : PS) (stack : Slice F64)
    (log_n log_inv_rate : Std.Usize) (lanes : Nat)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hlen : stack.length = lanes * 2 ^ (log_n.val - Whir.initialFold)) {α β : Type}
    (kP : StackClaim → VerifierProgram α) (kS : List E × E → Script β) (cs : List (Tree × Nat))
    (sp : Sponge) (rest : Bytes) (hsp : FsIs ps.fs sp) (hground : ps.fs.ground = none)
    (hfit : (bytes ps.proof.val ++ rest ++ openingsOf ps).length + ps.openings.val.length <
      Usize.max)
    (hrun : runTo fuel
      ((commitStack log_n.val log_inv_rate.val lanes).bind fun _ ↦ (readOod log_n.val).bind kP)
      (some ((Script.commitS (stackWordFast log_n.val log_inv_rate.val
          (stackOf log_n.val stack.val))).bind fun _ ↦
        (oodFast log_n.val (stackOf log_n.val stack.val)).bind kS)) sp cs = some (rest, true)) :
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
        (bytes ps.proof.val ++ rest ++ openingsOf ps) :=
  StackOpen.commit_at fuel h64 ps stack log_n log_inv_rate lanes hlanes hlen kP kS cs _
    ⟨⟨sp, rest, hsp, hrun, rfl, hfit⟩, hground⟩

/-- **The stable WHIR prover computes the statement's honest prover.** For a committed stack of
`lanes` whole lanes, the oracle of its commitment standing for the run's one tree, column claims
the layout places, one ring-switched claim on `q_keccak` at the Keccak reduction's point, and the
commitment's out-of-domain claim: if the statement's run of the honest script's ring switching
and stacked opening against the verifier's, from the sponge the Rust transcript stands at,
writes `rest` and reaches the end, every proof-of-work nonce found below `fuel`, then
`stack_open::open` returns, and the proof its transcript holds is what it held, then `rest`,
then the openings it held. -/
theorem open_eq (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (h64 : System.Platform.numBits = 64) (ps : PS)
    (committed : stack_open.Committed) (stack : alloc.vec.Vec F64)
    (point_claims : Slice stack_open.StackClaim) (ring : stack_open.RingSwitchOpen)
    (layout : Layout) (columns : List ColumnClaim) (point slices : List E) (value : E)
    (tree : Tree) (lanes : Nat) (sp : Sponge) (rest : Bytes)
    (hμ : committed.log_n.val = layout.stackLog)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hstack : stack.length = lanes * 2 ^ (layout.stackLog - Whir.initialFold))
    (hdata : DataIs committed.prover_data tree lanes)
    (hood : committed.ood.offset.val = 0 ∧ committed.ood.low_point.length = layout.stackLog)
    (hcolumns : List.Forall₂ (ColumnIs layout) point_claims.val columns)
    (hring : RingIs layout ring point) (hsp : FsIs ps.fs sp) (hground : ps.fs.ground = none)
    (hfit : (bytes ps.proof.val ++ rest ++ openingsOf ps).length + ps.openings.val.length <
      Usize.max)
    (hrun : runTo fuel
      (openingProgram layout committed.log_inv_rate.val point slices columns
        (es committed.ood.low_point.val) value)
      (some (openingScript layout committed.log_inv_rate.val (stackOf layout.stackLog stack.val)
        point slices columns (es committed.ood.low_point.val) value))
      sp [(tree, lanes)] = some (rest, true)) :
    ∃ ps', stack_open.open ps committed stack point_claims ring = ok ps' ∧
      proofOf ps' = bytes ps.proof.val ++ rest ++ openingsOf ps :=
  StackOpen.open_at fuel hfuel h64 ps committed stack point_claims ring layout columns point
    slices value tree lanes _ hμ hlanes hstack hdata hood hcolumns hring
    ⟨⟨sp, rest, hsp, hrun, rfl, hfit⟩, hground⟩

end PcsProofs
