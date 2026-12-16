import PcsProofs.Basis.Initial

/-!
# The table `A` against the terms is the statement's weight table

With the stack index `y = i·2^lv + x`, lane `i` and position `x`, the rows of `A` that
`initial_basis` returns, against the terms, are the statement's weight on the cube
(`basisNat`), which `basisTableA` reads in the rounds' order, the lane in the low six bits.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.Compile
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The weight table has an entry per stack position. -/
theorem basisTableA_size (μ : ℕ) (scales : List E) (claims : List ClaimDesc) :
    (basisTableA μ scales claims).size = 2 ^ μ := by
  unfold basisTableA
  split_ifs <;> exact Array.size_ofFn

/-- **The weight table is `A` against the terms**, for the table `a` of `initial_basis` on one
ring-switched claim, the column claims and the out-of-domain claim. -/
theorem weight_eq (μ lv : ℕ) (hlv : lv + 6 = μ) (layout : Layout) (hμ : μ = layout.stackLog)
    (claims : List stack_open.StackClaim) (lambdas : List F192) (ring_offset : ℕ)
    (rw : ring_switch.RingWeight) (point f g : List E) (target ringScale : E)
    (columns : List ColumnClaim) (z : List E) (value : E) (oodClaim : stack_open.StackClaim)
    (hlen : claims.length = lambdas.length)
    (hcols : ∃ cs, claims = cs ++ [oodClaim] ∧ List.Forall₂ (ColumnIs layout) cs columns)
    (hood : oodClaim.offset.val = 0 ∧ es oodClaim.low_point.val = z ∧ z.length = μ)
    (hf : f.length = ringMapWidth) (hg : g.length = ringMapWidth)
    (hrp : es rw.point.val = point)
    (hphi : es rw.phi.val = (List.range 192).map fun w ↦
      ringScale * ringPhi f g (RingSwitch.unitE w))
    (hpoint : point.length = (layout.placement qkeccak).variableCount)
    (hinside : (layout.placement qkeccak).variableCount ≤ layout.stackLog)
    (hoffset : ring_offset = blockOff layout.stackLog (layout.placement qkeccak).variableCount
      (layout.placement qkeccak).index)
    (a : List F192)
    (hA : ∀ i c, i < 64 → c < claims.length →
      (tableE a).getD (i * (claims.length + 192 * 1) + c) 0 =
        (es lambdas).getD c 0 * laneWeight lv ((claimFactors claims μ).getD c []) i)
    (hR : ∀ i w, i < 64 → w < 192 →
      (laneWeight lv (pointFactors point ring_offset μ) i = 0 →
        (tableE a).getD (i * (claims.length + 192 * 1) + (claims.length + w)) 0 = 0) ∧
      (laneWeight lv (pointFactors point ring_offset μ) i ≠ 0 →
        ∃ v y, toE v = RingSwitch.unitE w * laneWeight lv (pointFactors point ring_offset μ) i ∧
          ring_switch.RingWeight.apply rw v = ok y ∧
          (tableE a).getD (i * (claims.length + 192 * 1) + (claims.length + w)) 0 = toE y)) :
    ∀ i x, i < 64 → x < 2 ^ lv →
      (basisTableA μ (ringScale :: es lambdas)
          (.ring layout target point f g :: restClaims layout columns z value)).getD
            (x * 64 + i) 0 =
        ∑ t ∈ Finset.range (nTerms (claimFactors claims μ) (ringFactors [rw] ring_offset μ)),
          (tableE a).getD
              (i * nTerms (claimFactors claims μ) (ringFactors [rw] ring_offset μ) + t) 0 *
            termAt lv (claimFactors claims μ) (ringFactors [rw] ring_offset μ) t x := by
  sorry

end PcsProofs.Basis
