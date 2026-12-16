import PcsProofs.Basis.ClaimSum
import PcsProofs.Basis.Count
import PcsProofs.Basis.Blocks
import VerifierProofs.Walk.Library
import VerifierProofs.Layout.Library

/-!
# `Projection::finish`, the point claims

`finish` writes every point claim's entry of the row: per pattern, per claim of the pattern, the
dot of the claim's weight over the blocks with the pattern's row of `q`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `clone` of a range of indices. -/
theorem range_clone (r : core.ops.range.Range Std.Usize) :
    core.ops.range.Range.Insts.CoreCloneClone.clone core.Usize.Insts.CoreCloneClone r = ok r := by
  unfold core.ops.range.Range.Insts.CoreCloneClone.clone
  exact (Keccak256Proofs.bind_of_eq
    (rfl : core.Usize.Insts.CoreCloneClone.clone r.start = ok r.start) _).trans
    ((Keccak256Proofs.bind_of_eq
      (rfl : core.Usize.Insts.CoreCloneClone.clone r.«end» = ok r.«end») _).trans rfl)

/-- An entry of a part of a Rust table. -/
theorem es_slice_getD (l : List F192) (b e t : ℕ) (h : t < e - b) :
    (es (List.slice b e l)).getD t 0 = (es l).getD (b + t) 0 := by
  simp only [List.slice]
  rw [es_take_getD _ _ _ h, es_drop_getD]

/-- The length of a part of a list. -/
theorem slice_length {T : Type} (l : List T) (b e : ℕ) (h : e ≤ l.length) :
    (List.slice b e l).length = e - b := by
  simp only [List.slice, List.length_take, List.length_drop]
  omega

/-- Equal entries of two Rust tables stand for the same element. -/
theorem es_getD_congr (l l' : List F192) (t : ℕ) (h : l'[t]? = l[t]?) :
    (es l').getD t 0 = (es l).getD t 0 := by
  simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, h]

/-- **A row after some of `finish`'s writes**: an entry is as it was, or it is a point claim's
and holds the blocks against the claim's term. -/
def RowStep (lv : ℕ) (cl : List (List (E × E))) (Wd : ℕ → Array F64 64#usize) (b e : ℕ)
    (row row' : List F192) : Prop :=
  ∀ t, row'[t]? = row[t]? ∨ (t < cl.length ∧ (es row').getD t 0 = claimSum lv cl Wd b e t)

theorem RowStep.trans {lv : ℕ} {cl : List (List (E × E))} {Wd : ℕ → Array F64 64#usize}
    {b e : ℕ} {r r' r'' : List F192} (h1 : RowStep lv cl Wd b e r r')
    (h2 : RowStep lv cl Wd b e r' r'') : RowStep lv cl Wd b e r r'' := by
  intro t
  rcases h2 t with h | h
  · rcases h1 t with h' | h'
    · exact .inl (h.trans h')
    · exact .inr ⟨h'.1, (es_getD_congr _ _ t h).trans h'.2⟩
  · exact .inr h

/-- **`finish`'s loop over a pattern's claims**: every claim's entry written. -/
theorem finish_claims {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (pat : stack_open.basis.Pattern)
    (hpat : pat ∈ terms.patterns.val) (Wd : ℕ → Array F64 64#usize) (bU eU : Std.Usize)
    (hbe : bU.val < eU.val) (hen : eU.val ≤ 2 ^ (lv - 6)) (qp : Slice F192)
    (hql : qp.length = eU.val - bU.val)
    (hq : ∀ k, bU.val ≤ k → k < eU.val → pat.active.val[k]? = some true →
      (es qp.val).getD (k - bU.val) 0 = dotP pat.pi (Wd k))
    (row : alloc.vec.Vec F192) (hrow : cl.length ≤ row.val.length)
    (C : Slice Std.Usize) (hC : ∀ c ∈ C.val, c ∈ pat.claims.val) :
    ∃ row', stack_open.basis.Projection.finish_loop0_loop0 C bU eU terms.claims row qp =
        ok row' ∧ row'.val.length = row.val.length ∧
      RowStep lv cl Wd bU.val eU.val row.val row'.val ∧
      ∀ c ∈ C.val, ((es row.val).getD c.val 0 = claimSum lv cl Wd bU.val eU.val c.val ∨
          (es row.val).getD c.val 0 = 0) →
        (es row'.val).getD c.val 0 = claimSum lv cl Wd bU.val eU.val c.val := by
  unfold stack_open.basis.Projection.finish_loop0_loop0
  refine VerifierProofs.Loops.list_loop _ VerifierProofs.Library.sliceRep
    (fun l (acc : alloc.vec.Vec F192) ↦ ∃ j, l = C.val.drop j ∧
      acc.val.length = row.val.length ∧ RowStep lv cl Wd bU.val eU.val row.val acc.val ∧
      ∀ k < j, ∀ c, C.val[k]? = some c →
        ((es row.val).getD c.val 0 = claimSum lv cl Wd bU.val eU.val c.val ∨
          (es row.val).getD c.val 0 = 0) →
        (es acc.val).getD c.val 0 = claimSum lv cl Wd bU.val eU.val c.val) _ ?_ ?_ C.val C row rfl
    ⟨0, rfl, rfl, fun _ ↦ .inl rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  · rintro it acc hrep ⟨j, hl, hlen, hstep, hdone⟩
    have hj : C.val.length ≤ j := by
      have := congrArg List.length hl
      simp only [List.length_nil, List.length_drop] at this
      omega
    refine ⟨acc, ?_, hlen, hstep, fun c hc hinit ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop0_loop0.body
      rust_run [VerifierProofs.Library.sliceRep_nil it hrep]
    · obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
      exact hdone k (by omega) c (by rw [List.getElem?_eq_getElem hk, hkc]) hinit
  · rintro it c xs acc hrep ⟨j, hl, hlen, hstep, hdone⟩
    have hjl : j < C.val.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hl
      cases hl
    have hdrop := List.drop_eq_getElem_cons hjl
    rw [← hl] at hdrop
    obtain ⟨hcj, hxs⟩ := List.cons.inj hdrop
    have hCj : C.val[j]? = some c := by rw [List.getElem?_eq_getElem hjl, hcj]
    have hcm : c ∈ pat.claims.val := hC c (List.mem_of_getElem? hCj)
    have hP := hT.patterns pat hpat
    have hcl : c.val < cl.length := (hP.low c hcm).1
    have hck : c.val < terms.claims.val.length := by rw [hT.claims]; exact hcl
    obtain ⟨it', hnext, hrep'⟩ := VerifierProofs.Library.sliceRep_cons it c xs hrep
    obtain ⟨claim, hclaim, hclaimv⟩ := VerifierProofs.Library.vec_index terms.claims c hck
    obtain rfl : terms.claims.val[c.val] = claim := by
      rw [List.getElem?_eq_getElem hck] at hclaimv
      exact Option.some.inj hclaimv
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Layout.usize_max
      terms.claims.val[c.val].range.start bU
    obtain ⟨i3, hi3, hi3v⟩ := PcsProofs.Ntt.usize_min terms.claims.val[c.val].range.«end» eU
    have hval := claim_value hT pat hpat c hcm hck Wd bU.val eU.val (es qp.val) hq i2.val i3.val
      hi2v hi3v
    have hprev : ∀ k < j + 1, ∀ c', C.val[k]? = some c' → c'.val ≠ c.val →
        ((es row.val).getD c'.val 0 = claimSum lv cl Wd bU.val eU.val c'.val ∨
          (es row.val).getD c'.val 0 = 0) →
        (es acc.val).getD c'.val 0 = claimSum lv cl Wd bU.val eU.val c'.val := by
      intro k hk c' hc' hne hinit
      by_cases hkj : k = j
      · rw [hkj, hCj] at hc'
        cases Option.some.inj hc'
        exact absurd rfl hne
      · exact hdone k (by omega) c' hc' hinit
    by_cases hlt : i2.val < i3.val
    · have hlt' : i2 < i3 := by scalar_tac
      have hrange := hT.range c.val hck
      have hgl : terms.claims.val[c.val].gamma.val.length = 2 ^ (lv - 6) := by
        have h1 := congrArg List.length (hT.gamma c.val hck)
        have hfull := hT.full (cl.getD c.val []) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
          exact List.mem_append_left _ (List.getElem_mem hcl))
        have hlow := hT.low
        rw [tableL_length, List.length_drop, List.length_take] at h1
        simp only [es, List.length_map] at h1
        rw [h1]
        congr 1
        omega
      obtain ⟨s, hs, hsv⟩ := VerifierProofs.Walk.vec_index_range
        terms.claims.val[c.val].gamma i2 i3 hlt.le (by
          show i3.val ≤ terms.claims.val[c.val].gamma.val.length
          omega)
      obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_sub i2 bU (by omega)
      obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Multilinear.usize_sub i3 bU (by omega)
      replace hql : qp.val.length = eU.val - bU.val := hql
      obtain ⟨s1, hs1, hs1v⟩ := Keccak256Proofs.Hasher.slice_index_range qp i4 i5 (by omega) (by
        show i5.val ≤ qp.val.length
        omega)
      have hsl : s.val.length = i3.val - i2.val := by
        rw [hsv]
        exact slice_length _ _ _ (by omega)
      have hs1l : s1.val.length = i3.val - i2.val := by
        rw [hs1v, slice_length _ _ _ (by omega)]
        omega
      obtain ⟨f, hf, hfv⟩ := Field.dot_spec s s1 (hsl.trans hs1l.symm)
      have hfc : toE f = claimSum lv cl Wd bU.val eU.val c.val := by
        rw [hfv, dot_eq_sum _ _ (i3.val - i2.val) (by simp [es, hsl]) (by simp [es, hs1l]),
          ← hval]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht' : t < i3.val - i2.val := Finset.mem_range.1 ht
        rw [hsv, hs1v, es_slice_getD _ _ _ _ ht', es_slice_getD _ _ _ _ (by omega), hi4v]
      obtain ⟨x0, back, hidx, -, hback⟩ := VerifierProofs.Library.vec_index_mut acc c (by
        show c.val < acc.val.length
        omega)
      refine ⟨it', back f, ?_, hrep', j + 1, hxs, ?_, hstep.trans fun t ↦ ?_,
        fun k hk c' hc' hinit ↦ ?_⟩
      · unfold stack_open.basis.Projection.finish_loop0_loop0.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hclaim _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hi2 _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hi3 _).trans ?_
        rw [ite_eq_left hlt']
        rust_run [range_clone { start := i2, «end» := i3 }, hs, hi4, hi5, hs1, hf, hidx]
      · rw [hback, List.length_set, hlen]
      · rw [hback]
        by_cases htc : t = c.val
        · refine .inr ⟨by omega, ?_⟩
          rw [es_set_getD _ _ _ _ (by omega), ite_eq_left htc, htc]
          exact hfc
        · exact .inl (List.getElem?_set_ne (Ne.symm htc))
      · rw [hback, es_set_getD _ _ _ _ (by omega)]
        by_cases hcc : c'.val = c.val
        · rw [ite_eq_left hcc, hcc]
          exact hfc
        · rw [ite_eq_right hcc]
          exact hprev k hk c' hc' hcc hinit
    · have hlt' : ¬ i2 < i3 := by scalar_tac
      have hzero : claimSum lv cl Wd bU.val eU.val c.val = 0 := by
        rw [← hval, show i3.val - i2.val = 0 by omega, Finset.sum_range_zero]
      refine ⟨it', acc, ?_, hrep', j + 1, hxs, hlen, hstep, fun k hk c' hc' hinit ↦ ?_⟩
      · unfold stack_open.basis.Projection.finish_loop0_loop0.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hclaim _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hi2 _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hi3 _).trans ?_
        rw [ite_eq_right hlt']
      · by_cases hcc : c'.val = c.val
        · rw [hcc] at hinit ⊢
          rcases hstep c.val with h | h
          · rw [es_getD_congr _ _ _ h]
            rcases hinit with h' | h'
            · exact h'
            · rw [h', hzero]
          · exact h.2
        · exact hprev k hk c' hc' hcc hinit

end PcsProofs.Basis
