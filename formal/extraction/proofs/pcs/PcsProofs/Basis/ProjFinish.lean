import PcsProofs.Basis.FinishRings

/-!
# `Projection::finish`

With the blocks of its range fed, a `Projection` finishes to the row of the blocks against every
term: a point claim's weight, or a coordinate of a ring claim's.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`finish`'s loop over the rings** writes every ring claim's 192 entries and leaves the
point claims'. -/
theorem finish_rings {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (Wd : ℕ → Array F64 64#usize) (b e : ℕ)
    (S : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8 8#usize))
    (hSl : S.val.length = terms.rings.val.length)
    (hS : ∀ r (hr : r < terms.rings.val.length), ∀ i < 64, sigAt S.val r i =
      ∑ h ∈ Finset.Ico b e, (es terms.rings.val[r].e_hi.val).getD h 0 *
        foldR (es terms.rings.val[r].e_lo.val) (Wd h) i)
    (row : alloc.vec.Vec F192) (hrow : row.val.length = nTerms cl rg) (nR : Std.Usize)
    (hnR : nR.val = terms.rings.val.length) :
    ∃ row', stack_open.basis.Projection.finish_loop1 ⟨0#u64, 0#u64, 0#u64⟩
        { start := 0#usize, «end» := nR } S terms.rings row = ok row' ∧
      row'.val.length = row.val.length ∧ (∀ t < cl.length, row'.val[t]? = row.val[t]?) ∧
      ∀ r < rg.length, ∀ w < 192,
        (es row'.val).getD (cl.length + 192 * r + w) 0 = ringSum lv rg Wd b e r w := by
  have hrg := hT.rings
  unfold stack_open.basis.Projection.finish_loop1
  refine VerifierProofs.Loops.range_loop _ nR
    (fun r (acc : alloc.vec.Vec F192) ↦ acc.val.length = row.val.length ∧
      (∀ t < cl.length, acc.val[t]? = row.val[t]?) ∧
      ∀ r' < r, ∀ w < 192,
        (es acc.val).getD (cl.length + 192 * r' + w) 0 = ringSum lv rg Wd b e r' w) _ ?_ ?_
    0#usize row (by scalar_tac)
    ⟨rfl, fun _ _ ↦ rfl, fun r' hr' ↦ absurd hr' (Nat.not_lt_zero _)⟩
  · rintro r acc hr ⟨hlen, hlow, hdone⟩
    refine ⟨acc, ?_, hlen, hlow, fun r' hr' ↦ hdone r' (by omega)⟩
    unfold stack_open.basis.Projection.finish_loop1.body
    rust_run [Keccak256Proofs.range_next_ge r nR hr.ge]
  · rintro r acc hr ⟨hlen, hlow, hdone⟩
    obtain ⟨r', hr'v, hnext⟩ := Keccak256Proofs.range_next_lt r nR hr
    have hrl : r.val < terms.rings.val.length := by omega
    obtain ⟨slices, hslices, -⟩ := Keccak256Proofs.array_repeat 64#usize
      stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
      (⟨0#u64, 0#u64, 0#u64⟩ : F192)
    obtain ⟨sl, hsl, hslv⟩ := ring_slices S r S.val[r.val]
      (List.getElem?_eq_getElem (by omega)) slices
    obtain ⟨u, hu, huv⟩ := RingSwitch.transpose_s_hat_spec sl
    obtain ⟨ring, hring, hringv⟩ := VerifierProofs.Library.vec_index terms.rings r hrl
    obtain rfl : terms.rings.val[r.val] = ring := by
      rw [List.getElem?_eq_getElem hrl] at hringv
      exact Option.some.inj hringv
    have hfirst := (hT.ring r.val hrl).first
    have hnt : nTerms cl rg = cl.length + 192 * rg.length := rfl
    obtain ⟨row1, hrow1, hlen1, hnew, hrest⟩ := ring_write acc u terms.rings.val[r.val].first (by
      omega)
    refine ⟨r', row1, hr'v, ?_, hlen1.trans hlen,
      fun t ht ↦ (hrest t (by omega)).trans (hlow t ht), fun r2 hr2 w hw ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop1.body
      rust_run [hnext, hslices, LANES_eq, hsl, hu, hring, hrow1]
    · by_cases h2 : r2 = r.val
      · rw [h2, ← hfirst, hnew w hw]
        exact ring_entry hT Wd b e r.val hrl sl
          (fun i hi ↦ (hslv i hi).trans (hS r.val hrl i hi)) u huv w hw
      · rw [es_getD_congr _ _ _ (hrest _ (by omega))]
        exact hdone r2 (by omega) w hw

/-- **`finish` is the blocks against the terms.** -/
theorem finish_spec {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (hfits : nTerms cl rg ≤ Usize.max) (b e : ℕ)
    (Wd : ℕ → Array F64 64#usize) (P : stack_open.basis.Projection)
    (hP : ProjInv terms b e Wd e P) (hbe : b < e) (hen : e ≤ 2 ^ (lv - 6)) :
    ∃ v, stack_open.basis.Projection.finish P terms = ok v ∧ v.val.length = nTerms cl rg ∧
      (∀ c < cl.length, (es v.val).getD c 0 = claimSum lv cl Wd b e c) ∧
      ∀ r < rg.length, ∀ w < 192,
        (es v.val).getD (cl.length + 192 * r + w) 0 = ringSum lv rg Wd b e r w := by
  obtain ⟨P1, hP1, hbl, -, -, hq, -, -, -, hsl, hsig⟩ :=
    end_run_spec P terms.rings.val.length hP.folds hP.masses hP.sigmas
  have hb1 : P1.blocks.start.val = b := by rw [hbl]; exact hP.start
  have he1 : P1.blocks.«end».val = e := by rw [hbl]; exact hP.stop
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq hT hfits
  obtain ⟨row, hrow, hrowv⟩ := VerifierProofs.Library.from_elem
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    ⟨0#u64, 0#u64, 0#u64⟩ nt
  have hrl : row.val.length = nTerms cl rg := by rw [hrowv, List.length_replicate, hntv]
  have hcl : cl.length ≤ nTerms cl rg := Nat.le_add_right _ _
  obtain ⟨row1, hrow1, hlen1, hpts, -⟩ := finish_points hT Wd P1.blocks.start P1.blocks.«end»
    (by omega) (by omega) P1.q (by rw [hq, hb1, he1]; exact hP.q)
    (by rw [hq, hb1, he1]; exact fun p pat k hp hk hk' ↦ hP.qv p pat k hp hk hk')
    row (by show cl.length ≤ row.val.length; omega) (fun t ↦ by
      show (es row.val).getD t 0 = 0
      rw [hrowv]
      simp only [es, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl)
    (Slice.len terms.patterns) rfl
  rw [hb1, he1] at hpts
  obtain ⟨row2, hrow2, hlen2, hlow, hrings⟩ := finish_rings hT Wd b e P1.sigmas hsl
    (fun r hr i hi ↦ (hsig r hr i hi).trans
      (hP.sum r terms.rings.val[r] (List.getElem?_eq_getElem hr) i hi))
    row1 (hlen1.trans hrl) (Slice.len terms.rings) rfl
  refine ⟨row2, ?_, hlen2.trans (hlen1.trans hrl),
    fun c hc ↦ (es_getD_congr _ _ _ (hlow c hc)).trans (hpts c hc), hrings⟩
  unfold stack_open.basis.Projection.finish
  rust_run [hP1, hnt, Field.zero_eq, hrow,
    massert_true (P1.blocks.start < P1.blocks.«end») (by scalar_tac),
    VerifierProofs.Library.vec_len terms.patterns, hrow1,
    VerifierProofs.Library.vec_len terms.rings, hrow2]

end PcsProofs.Basis
