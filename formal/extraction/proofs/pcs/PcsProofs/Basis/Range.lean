import PcsProofs.Basis.ProjFinish

/-!
# `Terms::project_range`

The projection of a range of a lane's blocks onto the terms: entry `t` is the sum, over the
blocks of the range, of the block's words against term `t`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`project_range` is the blocks of its range against the terms.** The Rust indexes `q` by a
pattern's row plus the block before it takes the range's start off, which must fit a `usize`. -/
theorem project_range_spec {terms : stack_open.basis.Terms} {lv : ℕ}
    {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg)
    (hfits : nTerms cl rg ≤ Usize.max) (hq : (cl.length + 1) * 2 ^ (lv - 6) ≤ Usize.max)
    (blocks : Slice (Array F64 64#usize)) (range : core.ops.range.Range Std.Usize)
    (hbe : range.start.val < range.«end».val) (hen : range.«end».val ≤ 2 ^ (lv - 6))
    (hbl : range.«end».val ≤ blocks.length) :
    ∃ v, stack_open.basis.Terms.project_range terms blocks range = ok v ∧
      v.val.length = nTerms cl rg ∧
      ∀ t < nTerms cl rg, (es v.val).getD t 0 =
        ∑ h ∈ Finset.Ico range.start.val range.«end».val, ∑ x ∈ Finset.range 64,
          ofK ((ks (blocks.val[h]!).val).getD x 0) * termAt lv cl rg t (64 * h + x) := by
  have hlow := hT.low
  have hfit : (terms.patterns.val.length + 1) * 2 ^ (lv - 6) ≤ Usize.max :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hT.few)).trans hq
  have hsucc : (terms.patterns.val.length + 1) * 2 ^ (lv - 6) =
      terms.patterns.val.length * 2 ^ (lv - 6) + 2 ^ (lv - 6) := Nat.succ_mul _ _
  have hact : ∀ pat ∈ terms.patterns.val, pat.active.val.length = 2 ^ (lv - 6) :=
    fun pat hpat ↦ (hT.patterns pat hpat).blocks
  have hbf : ∀ ring ∈ terms.rings.val, BitFoldIs ring.fold (es ring.e_lo.val) ∧
      (es ring.e_lo.val).length = 64 ∧ ring.e_hi.val.length = 2 ^ (lv - 6) := by
    intro ring hring
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hring
    have hR := hT.ring r hr
    have hrg : r < rg.length := by rw [← hT.rings]; exact hr
    have hfull := hT.full (rg.getD r []) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrg, Option.getD_some]
      exact List.mem_append_right _ (List.getElem_mem hrg))
    refine ⟨hR.fold, ?_, ?_⟩
    · rw [hR.e_lo, tableL_length, List.length_take, show min 6 (rg.getD r []).length = 6 by omega]
      rfl
    · have h1 := congrArg List.length hR.e_hi
      rw [tableL_length, List.length_drop, List.length_take] at h1
      simp only [es, List.length_map] at h1
      rw [h1]
      congr 1
      omega
  obtain ⟨P, hP, hPinv⟩ := proj_new terms range (fun k ↦ blocks.val[k]!) hbe.le (by
    have : terms.patterns.val.length * (range.«end».val - range.start.val) ≤
        terms.patterns.val.length * 2 ^ (lv - 6) := Nat.mul_le_mul_left _ (by omega)
    omega)
  obtain ⟨P', hP', hPinv'⟩ := fed terms blocks range (2 ^ (lv - 6)) P hbe.le hen hbl hPinv hact
    hbf hfit
  obtain ⟨v, hv, hvl, hpts, hrings⟩ := finish_spec hT hfits range.start.val range.«end».val
    (fun k ↦ blocks.val[k]!) P' hPinv' hbe hen
  refine ⟨v, ?_, hvl, fun t ht ↦ ?_⟩
  · unfold stack_open.basis.Terms.project_range
    rust_run [range_clone range, hP, hP', hv]
  · by_cases hc : t < cl.length
    · rw [hpts t hc, claimSum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [termAt, ite_eq_left hc]
    · have hnt : nTerms cl rg = cl.length + 192 * rg.length := rfl
      have := hrings ((t - cl.length) / 192) (by omega) ((t - cl.length) % 192) (by omega)
      rw [show cl.length + 192 * ((t - cl.length) / 192) + (t - cl.length) % 192 = t by omega]
        at this
      rw [this, ringSum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [termAt, ite_eq_right hc]

end PcsProofs.Basis
