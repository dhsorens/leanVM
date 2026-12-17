import PcsProofs.Basis.LiftBlock

/-!
# The count of terms and a dot as a sum

`Terms::n_terms` against `nTerms`, and the statement's `dot` as a sum over a range.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`n_terms` is the number of terms.** -/
theorem n_terms_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (hfits : nTerms cl rg ≤ Usize.max) :
    ∃ nt, stack_open.basis.Terms.n_terms terms = ok nt ∧ nt.val = nTerms cl rg := by
  have hc : (Slice.len terms.claims).val = cl.length := hT.claims
  have hr : (Slice.len terms.rings).val = rg.length := hT.rings
  unfold nTerms at hfits ⊢
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 192#usize (Slice.len terms.rings)
    (by rw [hr]; show 192 * rg.length ≤ _; omega)
  obtain ⟨nt, hnt, hntv⟩ := VerifierProofs.Multilinear.usize_add (Slice.len terms.claims) i2 (by
    rw [hc, hi2v, hr]
    exact hfits)
  refine ⟨nt, ?_, by rw [hntv, hc, hi2v, hr]; rfl⟩
  unfold stack_open.basis.Terms.n_terms
  rw [DEGREE_E_eq]
  rust_run [VerifierProofs.Library.vec_len terms.claims, VerifierProofs.Library.vec_len terms.rings,
    hi2, hnt]

/-- The statement's `dot` of two lists of one length, as a sum. -/
theorem dot_eq_sum (a b : List E) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    LeanVM.Protocol.Verifier.dot a b = ∑ t ∈ Finset.range n, a.getD t 0 * b.getD t 0 := by
  have hz : (List.zipWith (· * ·) a b).length = n := by simp [ha, hb]
  show sumE (List.zipWith (· * ·) a b) = _
  rw [Multilinear.sumE_eq_sum, hz]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < n := Finset.mem_range.1 ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (ha ▸ ht'), List.getElem?_eq_getElem (hb ▸ ht')]
  rfl

end PcsProofs.Basis
