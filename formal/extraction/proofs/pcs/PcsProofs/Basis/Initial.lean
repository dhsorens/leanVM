import PcsProofs.Basis.Terms

/-!
# `initial_basis`: the terms and the table `A`

`initial_basis` returns the terms of its claims, the point claims' factors from
`point_factors` at their offsets and the ring claims' at the ring offset, and the table `A`, a
row per lane: a point claim's entry is its scale times its weight on the lane bits, and a ring
claim's 192 entries are what `RingWeight::apply` returns at the coordinate basis times the
ring claim's weight on the lane bits, zero where that weight is zero.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The factors of the point claims. -/
def claimFactors (claims : List stack_open.StackClaim) (bits : ℕ) : List (List (E × E)) :=
  claims.map fun c ↦ pointFactors (es c.low_point.val) c.offset.val bits

/-- The factors of the ring claims, all placed at one offset. -/
def ringFactors (rings : List ring_switch.RingWeight) (offset bits : ℕ) : List (List (E × E)) :=
  rings.map fun rw ↦ pointFactors (es rw.point.val) offset bits

/-- **`initial_basis` returns the terms of its claims and the table `A`.** The Rust asserts
that the ring claims are aligned, and its tables fit a `usize`. -/
theorem initial_basis_terms (h64 : System.Platform.numBits = 64) (log_n lane_vars : Std.Usize)
    (claims : Slice stack_open.StackClaim) (lambdas : Slice F192) (ring_offset : Std.Usize)
    (rings : Slice ring_switch.RingWeight) (hlog : log_n.val ≤ 30)
    (hlane : lane_vars.val + 6 = log_n.val) (hlow : 6 ≤ lane_vars.val)
    (hlen : claims.length = lambdas.length)
    (hfits : 64 * (claims.length + 192 * rings.length) ≤ Usize.max)
    (halign : ∀ rw ∈ rings.val, rw.point.val.length < 64 ∧
      2 ^ rw.point.val.length ∣ ring_offset.val) :
    ∃ terms a, stack_open.basis.initial_basis log_n lane_vars claims lambdas ring_offset rings =
        ok (terms, a) ∧
      TermsIs terms lane_vars.val (claimFactors claims.val log_n.val)
        (ringFactors rings.val ring_offset.val log_n.val) ∧
      a.val.length = 64 * (claims.length + 192 * rings.length) ∧
      (∀ i c, i < 64 → c < claims.length →
        (tableE a.val).getD (i * (claims.length + 192 * rings.length) + c) 0 =
          (es lambdas.val).getD c 0 *
            laneWeight lane_vars.val ((claimFactors claims.val log_n.val).getD c []) i) ∧
      ∀ i r w (hr : r < rings.val.length), i < 64 → w < 192 →
        (laneWeight lane_vars.val
            ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i = 0 →
          (tableE a.val).getD
            (i * (claims.length + 192 * rings.length) + (claims.length + 192 * r + w)) 0 = 0) ∧
        (laneWeight lane_vars.val
            ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i ≠ 0 →
          ∃ value y, toE value = RingSwitch.unitE w * laneWeight lane_vars.val
              ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i ∧
            ring_switch.RingWeight.apply rings.val[r] value = ok y ∧
            (tableE a.val).getD
              (i * (claims.length + 192 * rings.length) + (claims.length + 192 * r + w)) 0 =
                toE y) := by
  sorry

end PcsProofs.Basis
