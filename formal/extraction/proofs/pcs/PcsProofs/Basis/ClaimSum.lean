import PcsProofs.Basis.ProjNew
import PcsProofs.Basis.LiftSum

/-!
# A point claim's entry of a projection

`finish` writes, for a claim, the dot of its weight over the blocks with its pattern's row of
`q`, over the blocks of its range that the projection covers. That is the sum, over the blocks
of the projection, of the block's words against the claim's term.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The blocks `b..e` against claim `c`'s term. -/
def claimSum (lv : ℕ) (cl : List (List (E × E))) (Wd : ℕ → Array F64 64#usize) (b e c : ℕ) : E :=
  ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64,
    ofK ((ks (Wd h).val).getD x 0) * claimTerm lv (cl.getD c []) (64 * h + x)

/-- **The dot `finish` writes for a claim is the blocks against the claim's term.** -/
theorem claim_value {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (pat : stack_open.basis.Pattern)
    (hpat : pat ∈ terms.patterns.val) (c : Std.Usize) (hc : c ∈ pat.claims.val)
    (hck : c.val < terms.claims.val.length) (Wd : ℕ → Array F64 64#usize) (b e : ℕ)
    (qp : List E)
    (hq : ∀ k, b ≤ k → k < e → pat.active.val[k]? = some true →
      qp.getD (k - b) 0 = dotP pat.pi (Wd k))
    (i2 i3 : ℕ) (hi2 : i2 = max terms.claims.val[c.val].range.start.val b)
    (hi3 : i3 = min terms.claims.val[c.val].range.«end».val e) :
    ∑ t ∈ Finset.range (i3 - i2),
        (es terms.claims.val[c.val].gamma.val).getD (i2 + t) 0 * qp.getD (i2 - b + t) 0 =
      claimSum lv cl Wd b e c.val := by
  have hP := hT.patterns pat hpat
  have hcl : c.val < cl.length := (hP.low c hc).1
  have hmem : cl.getD c.val [] ∈ cl ++ rg := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
    exact List.mem_append_left _ (List.getElem_mem hcl)
  let F : ℕ → E := fun h ↦
    (es terms.claims.val[c.val].gamma.val).getD h 0 * dotP pat.pi (Wd h)
  have h1 : ∑ t ∈ Finset.range (i3 - i2),
      (es terms.claims.val[c.val].gamma.val).getD (i2 + t) 0 * qp.getD (i2 - b + t) 0 =
      ∑ t ∈ Finset.range (i3 - i2), F (i2 + t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t < i3 - i2 := Finset.mem_range.1 ht
    have := hq (i2 + t) (by omega) (by omega)
      (hP.active c hc hck (i2 + t) (by omega) (by omega))
    rw [show i2 + t - b = i2 - b + t by omega] at this
    rw [this]
  rw [h1, ← Finset.sum_Ico_eq_sum_range]
  have h2 : ∑ h ∈ Finset.Ico i2 i3, F h = ∑ h ∈ Finset.Ico b e, F h := by
    refine Finset.sum_subset (fun h hh ↦ ?_) fun h hh hn ↦ ?_
    · rw [Finset.mem_Ico] at hh ⊢
      omega
    · by_contra hne
      have hg : (tableE terms.claims.val[c.val].gamma.val).getD h 0 ≠ 0 := by
        rw [tableE_es]
        exact fun h0 ↦ hne (by show _ * _ = _; rw [h0, zero_mul])
      have := hT.support c.val hck h hg
      rw [Finset.mem_Ico] at hh hn
      omega
  rw [h2]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  show (es terms.claims.val[c.val].gamma.val).getD h 0 * dotP pat.pi (Wd h) = _
  rw [dotP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [claimTerm_block hT _ hmem h x (Finset.mem_range.1 hx), hP.pi, ← (hP.low c hc).2,
    hT.gamma c.val hck]
  ring

end PcsProofs.Basis
