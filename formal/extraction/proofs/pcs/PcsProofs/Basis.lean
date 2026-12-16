import PcsProofs.RingSwitch
import PcsProofs.Basis.Factors

/-!
# `stack_open/basis.rs`: the opening's weight as terms

The weight of the stacked opening, `W = Σ_k λ_k W_k` over the ring-switched claims, the column
claims and the out-of-domain claim, is never written out before level 0's rounds: it stays
`W(l, x) = Σ_t A(l, t)·K_t(x)`, a table `A` with a row per lane and terms `K_t` over a lane
block, and the rounds run on `A` and on the lanes' projections onto the terms. The statement's
prover holds `W` as a table (`basisTableA`, `formal/Statement/Prover/Whir.lean`).

`initial_basis` returns the terms and `A`, and its theorem is that they stand for `basisTableA`
of the claims (`BasisIs`, `Reps.lean`): the rounds `LaneRounds::new` builds from them on a stack
are the statement's six rounds on `basisTableA` and the stack's table, and `finish` returns the
folded tables. That is one statement about `initial_basis`, `Terms::project`, `Terms::lift`,
the `Projection` that feeds them, and `whir_lanes.rs`; the invariant that splits it between
them, what each term `K_t` is, belongs to this file's directory.

`table` and `point_factors`, the factors of a claim's weight on the bits of the stack index,
are stated on their own.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.Basis

/-- **`table` is the product of the factors over the bits of the index**: entry `x` is the
product over `i` of factor `i` at bit `i` of `x`. -/
theorem table_spec (factors : Slice (Array F192 2#usize)) (h : 2 ^ factors.length ≤ Usize.max) :
    ∃ v, stack_open.basis.table factors = ok v ∧ v.length = 2 ^ factors.length ∧
      ∀ x, x < 2 ^ factors.length → (tableE v.val).getD x 0 =
        ((List.range factors.length).map fun i ↦
          (es ((factors.val.map (·.val)).getD i [])).getD (if x.testBit i then 1 else 0) 0).prod := by
  obtain ⟨v, hv, hvv⟩ := table_eq factors h
  have hfl : (facs factors.val).length = factors.length := by simp [facs]
  refine ⟨v, hv, ?_, fun x hx ↦ ?_⟩
  · have := congrArg List.length hvv
    rw [tableL_length, hfl] at this
    simpa [es] using this
  · rw [tableE, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
      hvv, tableL_getD _ x (by rw [hfl]; exact hx), hfl]
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    have hi' : i < factors.val.length := List.mem_range.1 hi
    have h1 : (facs factors.val).getD i (0, 0) = fac factors.val[i] := by
      rw [facs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
      rfl
    have h2 : (factors.val.map (·.val)).getD i [] = factors.val[i].val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
      rfl
    rw [h1, h2]
    exact facAt_fac _ _

/-- **`point_factors` factors a placed claim's weight over the low `bits` bits of the stack
index**: on the point's coordinates `(1 + p_i, p_i)`, above them the offset's bit, `(1, 0)` or
`(0, 1)`. The Rust shifts the offset by a bit's index, so a `usize` has 64 bits. -/
theorem point_factors_spec (h64 : System.Platform.numBits = 64) (point : Slice F192)
    (offset bits : Std.Usize) (h : bits.val < 64) :
    ∃ v, stack_open.basis.point_factors point offset bits = ok v ∧
      v.val.map (fun f ↦ es f.val) = (List.range bits.val).map fun i ↦
        if i < point.length then [1 + (es point.val).getD i 0, (es point.val).getD i 0]
        else if offset.val.testBit i then [0, 1] else [1, 0] := by
  obtain ⟨v, hv, hvv⟩ := point_factors_eq h64 point offset bits (by omega)
  refine ⟨v, hv, ?_⟩
  have hmap : v.val.map (fun f ↦ es f.val) = (facs v.val).map fun f ↦ [f.1, f.2] := by
    rw [facs, List.map_map]
    exact List.map_congr_left fun a _ ↦ es_pair a
  rw [hmap, hvv, pointFactors, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  have hlen : (es point.val).length = point.length := by simp [es]
  simp only [Function.comp, pointFactor, hlen]
  split_ifs <;> rfl

/-- **`initial_basis` returns terms and a table that stand for the statement's weight table**
(`basisTableA`) of the claims: the ring-switched claims first, their images scaled, then the
point claims with their scales, the last of them the out-of-domain claim. -/
theorem initial_basis_spec (h64 : System.Platform.numBits = 64) (log_n lane_vars : Std.Usize)
    (point_claims : Slice stack_open.StackClaim) (point_lambdas : Slice F192)
    (ring_offset : Std.Usize) (rings : Slice ring_switch.RingWeight) (layout : Layout)
    (point : List E) (f g : List E) (target : E) (ringScale : E) (columns : List ColumnClaim)
    (z : List E) (value : E) (oodClaim : stack_open.StackClaim)
    (hμ : log_n.val = layout.stackLog) (hadm : Whir.minLogStack ≤ log_n.val)
    (hmax : log_n.val ≤ Whir.maxLogStack) (hlane : lane_vars.val = log_n.val - Whir.initialFold)
    (hlen : point_claims.length = point_lambdas.length)
    (hcols : ∃ cs, point_claims.val = cs ++ [oodClaim] ∧ List.Forall₂ (ColumnIs layout) cs columns)
    (hood : oodClaim.offset.val = 0 ∧ es oodClaim.low_point.val = z ∧ z.length = log_n.val)
    (hf : f.length = ringMapWidth) (hg : g.length = ringMapWidth)
    (hring : ∃ rw, rings.val = [rw] ∧ es rw.point.val = point ∧
      es rw.phi.val = (List.range 192).map fun w ↦
        ringScale * ringPhi f g (RingSwitch.unitE w))
    (hpoint : point.length = (layout.placement qkeccak).variableCount)
    (hinside : (layout.placement qkeccak).variableCount ≤ layout.stackLog)
    (hoffset : ring_offset.val = blockOff layout.stackLog (layout.placement qkeccak).variableCount
      (layout.placement qkeccak).index) :
    ∃ terms a, stack_open.basis.initial_basis log_n lane_vars point_claims point_lambdas
        ring_offset rings = ok (terms, a) ∧
      BasisIs log_n.val terms a (basisTableA log_n.val (ringScale :: es point_lambdas.val)
        (.ring layout target point f g :: restClaims layout columns z value)) := by
  sorry

end PcsProofs.Basis
