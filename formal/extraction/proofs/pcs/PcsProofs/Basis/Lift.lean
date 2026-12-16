import PcsProofs.Basis.Terms

/-!
# `Terms::lift`

The weight over a lane block from the last row of the table `A`: the row against the terms.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`lift` is the row of `A` against the terms**, over the lane block. -/
theorem lift_spec (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    {lv : ℕ} {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24)
    (a : Slice F192) (ha : a.length = nTerms cl rg) :
    ∃ w, stack_open.basis.Terms.lift terms a = ok w ∧ w.val.length = 2 ^ lv ∧
      ∀ x, x < 2 ^ lv → (tableE w.val).getD x 0 = ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD t 0 * termAt lv cl rg t x := by
  sorry

end PcsProofs.Basis
