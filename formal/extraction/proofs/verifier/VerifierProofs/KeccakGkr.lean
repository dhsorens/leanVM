import VerifierProofs.KeccakGkr.Reduction

/-!
# The Keccak reduction: `keccak.rs` computes `Statement/Verifier/Keccak.lean`

What the walk calls of the Keccak reduction, each against the statement's:

* `keccak_claims` (of `lib.rs`) runs `keccakClaims`: the table's claims on its output and input
  words become the reduction's two claims (`keccak_claims_spec`);
* `verify_keccak` runs `verifyKeccak`: the layers down to the committed states, then the opening
  of `q_keccak` (`verify_keccak_spec`).

The representation is in `KeccakGkr/Defs.lean`; the proofs are in `KeccakGkr/*.lean`, one file per
group of functions of `keccak.rs`.

The statement's `verifyKeccak` does not check its arguments' shape: the `KECCAK` table's point and
claims always have it. The Rust does (`AnnouncedTableSizes`), so that a replay of a child's
announced shape is an error and not a panic; `verify_keccak_spec` takes the shape as hypotheses,
which `keccak_claims_spec`'s conclusion and the layout give.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.KeccakGkr

/-- **`keccak_claims`** runs the statement's `keccakClaims`, and its two claims have the shape
`verify_keccak` checks: `keccakBits` output weights and `keccakInputWords` input weights. It
checks nothing, so it does not depend on `checked`. The Rust asserts (`dot`) that it is given as
many output words as `OUTPUT_WORDS` and as many input words as `INPUT_WORDS`: the walk, which
passes those ranges of the table's evaluations, discharges `hout` and `hinput`. -/
theorem keccak_claims_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (out input : Slice field.E) (h : Transcript.WF t)
    (hout : out.length = keccakOutputWords) (hinput : input.length = keccakInputWords) :
    ∃ r t', keccak_claims t out input = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      r.1.1.length = keccakBits ∧ r.2.1.length = keccakInputWords ∧
      runV (keccakClaims (out.val.map toE) (input.val.map toE)) (toVState roots t) =
        some ((toWeighted r.1, toWeighted r.2), toVState roots t') :=
  keccak_claims_run roots t out input h hout hinput

/-- **`verify_keccak`**, checked, runs the statement's `verifyKeccak`: `Ok` with the opening's
point and its slices where the run returns them, an error exactly where it rejects. The point it
returns is a step then a slot of `q_keccak`, and the slices are `kBits`.

The hypotheses are the shape the Rust checks first and the statement assumes:
* `hshape`, the layout's (`keccak_shape` sets the depth to `KECCAK_DEPTH` and the steps to the
  `KECCAK` table's log-height);
* `hinstance`, the walk's: the instance is the `KECCAK` table's point, of the table's log-height;
* `houtput` and `hinputs`, which `keccak_claims_spec` concludes;
* `hpack`, the layout's: the table's log-height is at least `keccakMinStepsLog`;
* `hfit`, the layout's: the opening's point, a step then a slot, is counted by a `usize` (the
  Rust adds the two lengths). -/
theorem verify_keccak_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (shape : keccak.KeccakShape) (logSteps : ℕ)
    («instance» output : Slice field.E) (output_value : field.E) (inputs : Slice field.E)
    (input_value : field.E) (h : Transcript.WF t) (hc : t.checked = true)
    (hshape : ShapeRep shape logSteps) (hinstance : «instance».length = logSteps)
    (houtput : output.length = keccakBits) (hinputs : inputs.length ≤ keccakInputWords)
    (hpack : 4 ≤ logSteps) (hfit : logSteps + qkeccakSlotBits ≤ Usize.max) :
    ∃ r t', keccak.verify_keccak t shape «instance» (output, output_value)
        (inputs, input_value) = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      (∀ p, r = .Ok p → p.1.length = logSteps + qkeccakSlotBits ∧ p.2.length = kBits) ∧
      Agrees toOpened roots r t'
        (runV (verifyKeccak logSteps («instance».val.map toE)
          (output.val.map toE, toE output_value) (inputs.val.map toE, toE input_value))
          (toVState roots t)) := by
  obtain ⟨⟨r, t'⟩, hr, hwf, hc', hg, hgood, hag⟩ := verify_keccak_run roots t shape logSteps
    «instance» output output_value inputs input_value h hc hshape hinstance houtput hinputs hpack
    hfit
  exact ⟨r, t', hr, hwf, hc'.trans hc.symm, hg, hgood, hag⟩

end VerifierProofs.KeccakGkr
