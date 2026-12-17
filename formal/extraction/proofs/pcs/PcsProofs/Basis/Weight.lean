import PcsProofs.Basis.Initial
import PcsProofs.Basis.Cube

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

/-- The column claims add the tables of their factors. -/
theorem adds_columns (layout : Layout) (cs : List stack_open.StackClaim)
    (columns : List ColumnClaim) (h : List.Forall₂ (ColumnIs layout) cs columns) :
    List.Forall₂ (Adds layout.stackLog) (columns.map (ClaimDesc.column layout))
      (cs.map fun c y ↦
        (tableL (pointFactors (es c.low_point.val) c.offset.val layout.stackLog)).getD y 0) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (adds_column _ _ _ h) ih

/-- The factors of a claim are on every bit. -/
theorem pointFactors_length (point : List E) (offset bits : ℕ) :
    (pointFactors point offset bits).length = bits := by
  simp [pointFactors]

/-- **A table's entry at lane `i` and position `x`** is the claim's term at the position times
its weight on the lane bits. -/
theorem table_lane (lv : ℕ) (fs : List (E × E)) (i x : ℕ) (hl : lv ≤ fs.length)
    (hx : x < 2 ^ lv) :
    (tableL fs).getD (2 ^ lv * i + x) 0 = claimTerm lv fs x * laneWeight lv fs i :=
  tableL_split fs lv x i hl hx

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
  intro i x hi hx
  subst hμ
  obtain ⟨cs, rfl, hcs⟩ := hcols
  obtain ⟨hoff, hz, hzl⟩ := hood
  have hss : (ringScale :: es lambdas).length =
      (ClaimDesc.ring layout target point f g :: restClaims layout columns z value).length := by
    have h1 := hcs.length_eq
    have h2 : cs.length + 1 = lambdas.length := by simpa using hlen
    simp only [List.length_cons, restClaims, List.length_append, List.length_map, es,
      List.length_nil]
    omega
  obtain ⟨n, hn⟩ : ∃ n, n = (cs ++ [oodClaim]).length := ⟨_, rfl⟩
  rw [← hn] at hA hR
  have hy : 2 ^ lv * i + x < 2 ^ layout.stackLog := by
    rw [← hlv, pow_add]
    calc 2 ^ lv * i + x < 2 ^ lv * i + 2 ^ lv := by omega
      _ = 2 ^ lv * (i + 1) := by ring
      _ ≤ 2 ^ lv * 2 ^ 6 := Nat.mul_le_mul_left _ (by omega)
  -- The statement's side: the claims' tables at the stack position.
  have hidx : x * 64 + i < 2 ^ layout.stackLog := by
    rw [← hlv, pow_add]
    calc x * 64 + i < x * 64 + 64 := by omega
      _ = (x + 1) * 2 ^ 6 := by ring
      _ ≤ 2 ^ lv * 2 ^ 6 := Nat.mul_le_mul_right _ hx
  have hpos : (x * 64 + i) / 2 ^ 6 + 2 ^ (layout.stackLog - 6) * ((x * 64 + i) % 2 ^ 6) =
      2 ^ lv * i + x := by
    rw [show layout.stackLog - 6 = lv by omega, show (2 : ℕ) ^ 6 = 64 from rfl,
      show (x * 64 + i) / 64 = x by omega, show (x * 64 + i) % 64 = i by omega, Nat.add_comm]
  have hadds : List.Forall₂ (Adds layout.stackLog)
      (.ring layout target point f g :: restClaims layout columns z value)
      ((fun y ↦ ringPhi f g ((tableL (pointFactors point ring_offset layout.stackLog)).getD y 0)) ::
        (cs ++ [oodClaim]).map fun c y ↦
          (tableL (pointFactors (es c.low_point.val) c.offset.val layout.stackLog)).getD y 0) := by
    refine .cons (hoffset ▸ adds_ring layout target point f g hpoint hinside hf hg) ?_
    rw [restClaims, List.map_append]
    refine List.rel_append (adds_columns layout cs columns hcs) (.cons ?_ .nil)
    show Adds layout.stackLog (ClaimDesc.ood z value) fun y ↦ (tableL (pointFactors
      (es oodClaim.low_point.val) oodClaim.offset.val layout.stackLog)).getD y 0
    rw [hoff, hz]
    exact adds_ood _ z value hzl
  have hN := fold_adds layout.stackLog _ _ hadds (ringScale :: es lambdas)
    (Array.replicate (2 ^ layout.stackLog) 0) hss Array.size_replicate _ hy
  have hlhs : (basisTableA layout.stackLog (ringScale :: es lambdas)
      (.ring layout target point f g :: restClaims layout columns z value)).getD (x * 64 + i) 0 =
      (basisNat layout.stackLog (ringScale :: es lambdas)
        (.ring layout target point f g :: restClaims layout columns z value)).getD
          (2 ^ lv * i + x) 0 := by
    unfold basisTableA
    rw [ite_eq_left (by omega)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hidx, ↓reduceDIte,
      Option.getD_some]
    rw [hpos]
  rw [hlhs, basisNat, hN, List.length_cons, List.length_map, ← hn, Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [show (Array.replicate (2 ^ layout.stackLog) (0 : E)).getD (2 ^ lv * i + x) 0 = 0 by
    simp [Array.getD_eq_getD_getElem?, hy], zero_add]
  -- The table's side: the point claims' terms, then the ring claim's 192.
  have hcl : (claimFactors (cs ++ [oodClaim]) layout.stackLog).length = n := by
    simp [claimFactors, hn]
  have hnT : nTerms (claimFactors (cs ++ [oodClaim]) layout.stackLog)
      (ringFactors [rw] ring_offset layout.stackLog) = n + 192 := by
    rw [nTerms, hcl]
    rfl
  rw [hnT, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc ↦ ?_) ?_
  · have hc' : c < n := Finset.mem_range.1 hc
    have hc'' : c < (cs ++ [oodClaim]).length := hn ▸ hc'
    have hfs : (claimFactors (cs ++ [oodClaim]) layout.stackLog).getD c [] =
        pointFactors (es ((cs ++ [oodClaim])[c]'hc'').low_point.val)
          ((cs ++ [oodClaim])[c]'hc'').offset.val layout.stackLog := by
      simp only [claimFactors, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hc'', Option.map_some, Option.getD_some]
    have hA' := hA i c hi hc'
    rw [hA', termAt, ite_eq_left (by rw [hcl]; exact hc'), mul_assoc,
      mul_comm (laneWeight _ _ _), ← table_lane lv _ i x (by
        rw [hfs, pointFactors_length]; omega) hx, hfs]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc'',
      Option.map_some, Option.getD_some]
  · have hrg : ∀ w, w < 192 →
        termAt lv (claimFactors (cs ++ [oodClaim]) layout.stackLog)
          (ringFactors [rw] ring_offset layout.stackLog) (n + w) x =
        if coordE (claimTerm lv (pointFactors point ring_offset layout.stackLog) x) w then 1
          else 0 := by
      intro w hw
      rw [termAt, ite_eq_right (by rw [hcl]; omega), hcl, Nat.add_sub_cancel_left,
        Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]
      simp [ringFactors, hrp]
    have hAw : ∀ w, w < 192 → (tableE a).getD (i * (n + 192) + (n + w)) 0 =
        ringScale * ringPhi f g (RingSwitch.unitE w *
          laneWeight lv (pointFactors point ring_offset layout.stackLog) i) := by
      intro w hw
      obtain ⟨h0, h1⟩ := hR i w hi hw
      by_cases hz0 : laneWeight lv (pointFactors point ring_offset layout.stackLog) i = 0
      · rw [h0 hz0, hz0, mul_zero, ringPhi_zero, mul_zero]
      · obtain ⟨v, y, hv, hy', hAy⟩ := h1 hz0
        obtain ⟨r, hr, hrv⟩ := RingSwitch.apply_phi_spec rw v ringScale f g hphi
        obtain rfl : y = r := RustM.ok_injective (hy'.symm.trans hr)
        rw [hAy, hrv, hv]
    rw [table_lane lv _ i x (by rw [pointFactors_length]; omega) hx, ringPhi_coords,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' : w < 192 := Finset.mem_range.1 hw
    rw [hrg w hw', hAw w hw']
    split_ifs <;> simp

end PcsProofs.Basis
