import PcsProofs.RingSwitch
import PcsProofs.Basis.Factors

/-!
# The terms of the opening's weight

`initial_basis` never writes the weight `W` over the stack. With the stack index split as
`y = l·2^lv + x`, a lane `l` and a position `x` in the lane block of `2^lv` words, it keeps

    W(l, x) = Σ_t A(l, t)·K_t(x),

a table `A` with a row of `nTerms` per lane and the terms `K_t` over a lane block. This file
says what the terms are, from the factors of the claims (`pointFactors`), and what it is for a
Rust `Terms` to hold them (`TermsIs`). Everything `basis.rs` and `whir_lanes.rs` compute is
stated against these definitions.

* A point claim `c` has one term, its weight over the lane block: the product of its factors on
  the bits below `lv` (`claimTerm`). Its factors on the bits from `lv` up are its row of `A`,
  scaled.
* A ring claim `r` has 192 terms, one per coordinate `w` of `E`: coordinate `w` of the equality
  weight over the lane block (`coordE` of its `claimTerm`), which is 0 or 1. Its row of `A`
  holds the map `Φ` at the coordinate basis, scaled by the weight on the lane bits, and the sum
  over `w` is `Φ` of the weight because `Φ` is additive.

A Rust `Terms` stores a term as its two tables over a block of 64 positions and over the
blocks: a claim's `gamma` over the blocks (with the range of blocks where it is not zero) and
the `pi` of its pattern, the claims with the same six low factors; a ring claim's `e_lo` and
`e_hi`, and the fold of a block's bit rows against `e_lo`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The terms -/

/-- Coordinate `w` of an element of `E`: bit `w mod 64` of limb `w / 64`. -/
def coordE (e : E) (w : ℕ) : Bool :=
  (if w / 64 = 0 then e.c0 else if w / 64 = 1 then e.c1 else e.c2).lane.toNat.testBit (w % 64)

/-- A claim's weight over a lane block of `2^lv` positions: the product of its factors on the
bits below `lv`. -/
def claimTerm (lv : ℕ) (fs : List (E × E)) (x : ℕ) : E := (tableL (fs.take lv)).getD x 0

/-- A claim's weight on the lane bits: the product of its factors from bit `lv` up. -/
def laneWeight (lv : ℕ) (fs : List (E × E)) (l : ℕ) : E := (tableL (fs.drop lv)).getD l 0

/-- The number of terms: one per point claim, 192 per ring claim. -/
def nTerms (cl rg : List (List (E × E))) : ℕ := cl.length + 192 * rg.length

/-- **Term `t` at position `x` of a lane block**, for point claims with factors `cl` and ring
claims with factors `rg`: a point claim's weight, or a coordinate of a ring claim's. -/
def termAt (lv : ℕ) (cl rg : List (List (E × E))) (t x : ℕ) : E :=
  if t < cl.length then claimTerm lv (cl.getD t []) x
  else if coordE (claimTerm lv (rg.getD ((t - cl.length) / 192) []) x) ((t - cl.length) % 192)
    then 1 else 0

/-! ## A Rust `Terms` -/

/-- The 64 values of a block held eight to a lane. -/
def lanesE (pi : Array stable_primitives.field.lanes.portable.F192x8 8#usize) : List E :=
  pi.val.flatMap fun lane ↦ es lane.val

/-- **A `BitFold` holds the weights `ws`, one per bit of a row**: entry `v` of the table of byte
`j` is the sum of the weights of the set bits of `v`. -/
def BitFoldIs (bf : stable_primitives.bit_fold.BitFold) (ws : List E) : Prop :=
  8 * bf.tables.val.length = ws.length ∧
    ∀ j v, j < bf.tables.val.length → v < 256 →
      (es ((bf.tables.val.map (·.val)).getD j [])).getD v 0 =
        ∑ b ∈ Finset.range 8, if v.testBit b then ws.getD (8 * j + b) 0 else 0

/-- **A Rust pattern holds the claims of `cl` whose six low factors are its own**, the table of
those factors, and the blocks where one of its claims is not zero. -/
structure PatternIs (lv : ℕ) (cl : List (List (E × E)))
    (claims : List stack_open.basis.ClaimBlocks) (p : stack_open.basis.Pattern) : Prop where
  /-- The table of its factors over a block. -/
  pi : lanesE p.pi = tableL (facs p.factors.val)
  /-- Six factors. -/
  six : p.factors.val.length = 6
  /-- Its claims are claims with those low factors. -/
  low : ∀ c ∈ p.claims.val, c.val < cl.length ∧ (cl.getD c.val []).take 6 = facs p.factors.val
  /-- A flag per block. -/
  blocks : p.active.val.length = 2 ^ (lv - 6)
  /-- The blocks of its claims are active. -/
  active : ∀ c ∈ p.claims.val, ∀ (hk : c.val < claims.length) h,
    claims[c.val].range.start.val ≤ h → h < claims[c.val].range.end.val →
      p.active.val[h]? = some true

/-- **A Rust ring holds the ring claim with factors `fs`**: its weight over a block and over the
blocks, the fold against the first, and where its terms start. -/
structure RingIs (lv n : ℕ) (fs : List (E × E)) (r : ℕ) (ring : stack_open.basis.Ring) :
    Prop where
  /-- The weight over a block. -/
  e_lo : es ring.e_lo.val = tableL (fs.take 6)
  /-- The weight over the blocks. -/
  e_hi : es ring.e_hi.val = tableL ((fs.take lv).drop 6)
  /-- The fold of a block's bit rows against the weight over a block. -/
  fold : BitFoldIs ring.fold (es ring.e_lo.val)
  /-- Its first term. -/
  first : ring.first.val = n + 192 * r

/-- **A Rust `Terms` holds the terms of the point claims with factors `cl` and the ring claims
with factors `rg`, over lane blocks of `2^lv` positions.** -/
structure TermsIs (terms : stack_open.basis.Terms) (lv : ℕ) (cl rg : List (List (E × E))) :
    Prop where
  /-- The lane block. -/
  lane_vars : terms.lane_vars.val = lv
  /-- A lane block holds a block. -/
  low : 6 ≤ lv
  /-- Every claim has its factors on the bits of a lane block. -/
  full : ∀ fs ∈ cl ++ rg, lv ≤ fs.length
  /-- A `ClaimBlocks` per point claim. -/
  claims : terms.claims.val.length = cl.length
  /-- A claim's weight over the blocks. -/
  gamma : ∀ c (hc : c < terms.claims.val.length),
    es terms.claims.val[c].gamma.val = tableL (((cl.getD c []).take lv).drop 6)
  /-- A claim's range is of blocks. -/
  range : ∀ c (hc : c < terms.claims.val.length),
    terms.claims.val[c].range.start.val ≤ terms.claims.val[c].range.end.val ∧
      terms.claims.val[c].range.end.val ≤ 2 ^ (lv - 6)
  /-- A claim is zero outside its range. -/
  support : ∀ c (hc : c < terms.claims.val.length) h,
    (tableE terms.claims.val[c].gamma.val).getD h 0 ≠ 0 →
      terms.claims.val[c].range.start.val ≤ h ∧ h < terms.claims.val[c].range.end.val
  /-- The patterns. -/
  patterns : ∀ p ∈ terms.patterns.val, PatternIs lv cl terms.claims.val p
  /-- Every claim is in one pattern, once. -/
  cover : (terms.patterns.val.flatMap fun p ↦ nats p.claims.val).Perm (List.range cl.length)
  /-- No more patterns than claims. -/
  few : terms.patterns.val.length ≤ cl.length
  /-- A `Ring` per ring claim. -/
  rings : terms.rings.val.length = rg.length
  /-- The rings. -/
  ring : ∀ r (hr : r < terms.rings.val.length),
    RingIs lv cl.length (rg.getD r []) r terms.rings.val[r]

end PcsProofs.Basis
