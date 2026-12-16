import PcsProofs.Basis.Terms

/-!
# `Terms::project`

The projections of a stack's lanes onto the terms: entry `t` of lane `l`'s row is the sum over
the lane block of the lane's words against term `t`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`project` is the lanes' projections onto the terms**, a row of `nTerms` per lane. The
Rust multiplies the pool's thread count by eight, which must fit a `usize`. -/
theorem project_spec (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    {lv : ℕ} {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24)
    (hfits : 64 * nTerms cl rg ≤ Usize.max) (stack : Slice F64) (lanes : ℕ) (hlanes : lanes ≤ 64)
    (hstack : stack.length = lanes * 2 ^ lv)
    (hthreads : ∃ n, stable_parallel.num_threads = ok n ∧ 8 * n.val ≤ Usize.max) :
    ∃ v, stack_open.basis.Terms.project terms stack = ok v ∧
      v.val.length = lanes * nTerms cl rg ∧
      ∀ i t, i < lanes → t < nTerms cl rg →
        (tableE v.val).getD (i * nTerms cl rg + t) 0 = ∑ x ∈ Finset.range (2 ^ lv),
          ofK ((tableK stack.val).getD (i * 2 ^ lv + x) 0) * termAt lv cl rg t x := by
  sorry

end PcsProofs.Basis
