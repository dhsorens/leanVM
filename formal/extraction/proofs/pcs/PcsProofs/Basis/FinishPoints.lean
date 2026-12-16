import PcsProofs.Basis.FinishClaims

/-!
# `Projection::finish`, the patterns

`finish`'s loop over the patterns writes every point claim's entry: every claim is in a pattern.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`finish`'s loop over the patterns**: every point claim's entry is the blocks against the
claim's term, and the other entries are as they were. -/
theorem finish_points {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (Wd : ℕ → Array F64 64#usize) (bU eU : Std.Usize)
    (hbe : bU.val < eU.val) (hen : eU.val ≤ 2 ^ (lv - 6)) (Q : alloc.vec.Vec F192)
    (hQl : Q.val.length = terms.patterns.val.length * (eU.val - bU.val))
    (hqv : ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ),
      terms.patterns.val[p]? = some pat → bU.val ≤ k → k < eU.val →
      pat.active.val[k]? = some true →
      (es Q.val).getD (p * (eU.val - bU.val) + (k - bU.val)) 0 = dotP pat.pi (Wd k))
    (row : alloc.vec.Vec F192) (hrow : cl.length ≤ row.val.length)
    (hz : ∀ t, (es row.val).getD t 0 = 0) (nP : Std.Usize)
    (hnP : nP.val = terms.patterns.val.length) :
    ∃ row', stack_open.basis.Projection.finish_loop0 { start := 0#usize, «end» := nP } bU eU Q
        terms.claims terms.patterns row = ok row' ∧ row'.val.length = row.val.length ∧
      (∀ c < cl.length, (es row'.val).getD c 0 = claimSum lv cl Wd bU.val eU.val c) ∧
      ∀ t, cl.length ≤ t → row'.val[t]? = row.val[t]? := by
  unfold stack_open.basis.Projection.finish_loop0
  refine VerifierProofs.Loops.range_loop _ nP
    (fun p (acc : alloc.vec.Vec F192) ↦ acc.val.length = row.val.length ∧
      RowStep lv cl Wd bU.val eU.val row.val acc.val ∧
      ∀ p' < p, ∀ (pat : stack_open.basis.Pattern) (c : Std.Usize),
        terms.patterns.val[p']? = some pat → c ∈ pat.claims.val →
        (es acc.val).getD c.val 0 = claimSum lv cl Wd bU.val eU.val c.val) _ ?_ ?_
    0#usize row (by scalar_tac)
    ⟨rfl, fun _ ↦ .inl rfl, fun p' hp' ↦ absurd hp' (Nat.not_lt_zero _)⟩
  · rintro p acc hp ⟨hlen, hstep, hdone⟩
    refine ⟨acc, ?_, hlen, fun c hc ↦ ?_, fun t ht ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop0.body
      rust_run [Keccak256Proofs.range_next_ge p nP hp.ge]
    · have hmem : c ∈ terms.patterns.val.flatMap fun p ↦ nats p.claims.val :=
        hT.cover.mem_iff.mpr (List.mem_range.mpr hc)
      obtain ⟨pat, hpat, hcp⟩ := List.mem_flatMap.mp hmem
      obtain ⟨cU, hcU, rfl⟩ := List.mem_map.mp hcp
      obtain ⟨p', hp', hpp⟩ := List.getElem_of_mem hpat
      exact hdone p' (by omega) pat cU (by rw [List.getElem?_eq_getElem hp', hpp]) hcU
    · rcases hstep t with h | h
      · exact h
      · omega
  · rintro p acc hp ⟨hlen, hstep, hdone⟩
    obtain ⟨p1, hp1v, hnext⟩ := Keccak256Proofs.range_next_lt p nP hp
    have hpl : p.val < terms.patterns.val.length := by omega
    obtain ⟨pattern, hpattern, hpatv⟩ := VerifierProofs.Library.vec_index terms.patterns p hpl
    have hpmem : pattern ∈ terms.patterns.val := List.mem_of_getElem? hpatv
    obtain ⟨i2, hi2, hi2v⟩ := range_len { start := bU, «end» := eU } hbe.le
    replace hi2v : i2.val = eU.val - bU.val := hi2v
    have hQmax : Q.val.length ≤ Usize.max := by scalar_tac
    have hrowle : (p.val + 1) * (eU.val - bU.val) ≤
        terms.patterns.val.length * (eU.val - bU.val) := Nat.mul_le_mul_right _ (by omega)
    have hsucc : (p.val + 1) * (eU.val - bU.val) = p.val * (eU.val - bU.val) + (eU.val - bU.val) :=
      Nat.succ_mul _ _
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul p i2 (by rw [hi2v]; omega)
    rw [hi2v] at hi3v
    obtain ⟨s, hs, hsv⟩ := vec_range_from Q i3 (by omega)
    obtain ⟨q, hq, hqv'⟩ := PcsProofs.Ntt.slice_range_to s i2 (by
      show i2.val ≤ s.val.length
      rw [hsv, List.length_drop]
      omega)
    obtain ⟨row1, hrow1, hlen1, hstep1, hdone1⟩ := finish_claims hT pattern hpmem Wd bU eU hbe
      hen q (by
        show q.val.length = _
        rw [hqv', hsv, List.length_take, List.length_drop]
        omega)
      (fun k hk hk' hact ↦ by
        rw [hqv', hsv, es_take_getD _ _ _ (by omega), es_drop_getD, hi3v]
        exact hqv p.val pattern k hpatv hk hk' hact)
      acc (by omega) (pattern.claims : Slice Std.Usize) (fun _ h ↦ h)
    refine ⟨p1, row1, hp1v, ?_, hlen1.trans hlen, hstep.trans hstep1,
      fun p' hp' pat c hpat hc ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop0.body
      rust_run [hnext, hpattern, hi2, hi3, hs, hq, vec_ref_into_iter pattern.claims, hrow1]
    · by_cases hpp : p' = p.val
      · rw [hpp, hpatv] at hpat
        cases Option.some.inj hpat
        refine hdone1 c hc ?_
        rcases hstep c.val with h | h
        · exact .inr ((es_getD_congr _ _ _ h).trans (hz _))
        · exact .inl h.2
      · have hold := hdone p' (by omega) pat c hpat hc
        rcases hstep1 c.val with h | h
        · exact (es_getD_congr _ _ _ h).trans hold
        · exact h.2

end PcsProofs.Basis
