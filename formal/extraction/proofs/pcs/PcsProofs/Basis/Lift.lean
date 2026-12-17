import PcsProofs.Basis.LiftSum
import PcsProofs.PoolSpec

/-!
# `Terms::lift`

The weight over a lane block from the last row of the table `A`: the row against the terms.
`lift` builds a `BitFold` of each ring claim's 192 entries of the row, then writes the lane
block a block of 64 positions at a time (`lift_block`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`lift`'s first loop**: a `BitFold` of each ring claim's entries of the row. -/
theorem phis_loop {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : Slice F192) (ha : a.length = nTerms cl rg) :
    ∃ phis, stack_open.basis.Terms.lift_loop0
        (terms.rings : core.slice.iter.Iter stack_open.basis.Ring) a
        (Slice.new stable_primitives.bit_fold.BitFold) = ok phis ∧
      ∀ r, r < terms.rings.val.length → ∃ bf, phis.val[r]? = some bf ∧
        BitFoldIs bf (ringRow cl.length a.val r) ∧ (ringRow cl.length a.val r).length = 192 := by
  have hal : a.val.length = cl.length + 192 * rg.length := ha
  have hrow : ∀ r, r < terms.rings.val.length → (ringRow cl.length a.val r).length = 192 := by
    intro r hr
    have hr' : r < rg.length := hT.rings ▸ hr
    have : 192 * (r + 1) ≤ 192 * rg.length := Nat.mul_le_mul_left _ hr'
    simp only [ringRow, es, List.length_map, List.length_take, List.length_drop]
    omega
  unfold stack_open.basis.Terms.lift_loop0
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter stack_open.basis.Ring) xs ↦ it.val = xs)
    (fun xs (acc : alloc.vec.Vec stable_primitives.bit_fold.BitFold) ↦
      ∃ pre, pre ++ xs = terms.rings.val ∧ acc.val.length = pre.length ∧
        ∀ r, r < pre.length → ∃ bf, acc.val[r]? = some bf ∧
          BitFoldIs bf (ringRow cl.length a.val r))
    _ ?_ ?_ terms.rings.val _ _ rfl ⟨[], rfl, rfl, fun r hr ↦ absurd hr (by simp)⟩
  · rintro it acc hit ⟨pre, hpre, hlen, hacc⟩
    refine ⟨acc, ?_, fun r hr ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_loop0.body
      rust_run [VerifierProofs.Library.iter_next_nil it hit]
    · rw [List.append_nil] at hpre
      obtain ⟨bf, h1, h2⟩ := hacc r (hpre ▸ hr)
      exact ⟨bf, h1, h2, hrow r hr⟩
  · rintro it ring xs acc hit ⟨pre, hpre, hlen, hacc⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it ring xs hit
    have hplen : pre.length < terms.rings.val.length := by
      rw [← hpre]
      simp
    have hring : terms.rings.val[pre.length] = ring := by
      have h1 : terms.rings.val[pre.length]? = some ring := by
        rw [← hpre]
        simp
      rw [List.getElem?_eq_getElem hplen] at h1
      exact Option.some.inj h1
    have hRI := hT.ring pre.length hplen
    rw [hring] at hRI
    have hfirst := hRI.first
    have h192 := hrow pre.length hplen
    have hr' : pre.length < rg.length := hT.rings ▸ hplen
    have hfit : 192 * (pre.length + 1) ≤ 192 * rg.length := Nat.mul_le_mul_left _ hr'
    obtain ⟨s, hs, hsv⟩ := VerifierProofs.Library.slice_index_from a ring.first (by
      show _ ≤ a.val.length
      omega)
    obtain ⟨s1, hs1, hs1v⟩ := Keccak256Proofs.Hasher.slice_index_to s 192#usize (by
      show 192 ≤ s.val.length
      rw [hsv, List.length_drop]
      omega)
    have hs1row : es s1.val = ringRow cl.length a.val pre.length := by
      rw [hs1v, hsv, hfirst]
      rfl
    obtain ⟨bf, hbf, hbfI⟩ := bit_fold_new s1 (by
      have := congrArg List.length hs1row
      rw [h192] at this
      have h1 : s1.val.length = 192 := by simpa [es] using this
      show s1.val.length % 8 = 0
      omega)
    obtain ⟨acc', hacc', hacc'v⟩ := VerifierProofs.Loops.vec_push acc bf (by
      have := terms.rings.property
      show acc.val.length < _
      scalar_tac)
    refine ⟨it', acc', ?_, hit'v, pre ++ [ring], by rw [List.append_assoc]; exact hpre,
      by rw [hacc'v]; simp [hlen], fun r hr ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_loop0.body
      rw [DEGREE_E_eq]
      rust_run [hit', hs, hs1, hbf, hacc']
    · rw [hacc'v]
      by_cases hrp : r < pre.length
      · obtain ⟨bf0, h1, h2⟩ := hacc r hrp
        exact ⟨bf0, by rw [List.getElem?_append_left (by omega)]; exact h1, h2⟩
      · have hre : r = pre.length := by
          rw [List.length_append, List.length_singleton] at hr
          omega
        subst hre
        exact ⟨bf, by rw [List.getElem?_append_right (by omega), hlen]; simp, hs1row ▸ hbfI⟩

/-- An entry of a table of zeros. -/
theorem zeros_getD (n y : ℕ) :
    (tableE (List.replicate n ⟨0#u64, 0#u64, 0#u64⟩)).getD y 0 = 0 := by
  rw [tableE_es]
  simp only [es, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- **`lift`'s second loop**: the lane block, a block at a time. -/
theorem blocks_loop (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    {lv : ℕ} {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24)
    (a : Slice F192) (ha : a.length = nTerms cl rg)
    (phis : alloc.vec.Vec stable_primitives.bit_fold.BitFold)
    (hphis : ∀ r, r < terms.rings.val.length → ∃ bf, phis.val[r]? = some bf ∧
      BitFoldIs bf (ringRow cl.length a.val r) ∧ (ringRow cl.length a.val r).length = 192)
    (w : alloc.vec.Vec F192) (hw : w.val = List.replicate (2 ^ lv) ⟨0#u64, 0#u64, 0#u64⟩)
    (e : Std.Usize) (he : e.val = 2 ^ (lv - 6)) :
    ∃ w', stack_open.basis.Terms.lift_loop1 { start := 0#usize, «end» := e } terms.lane_vars
        terms.claims terms.patterns terms.rings a phis w = ok w' ∧ w'.val.length = 2 ^ lv ∧
      ∀ y, y < 2 ^ lv → (tableE w'.val).getD y 0 = ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD t 0 * termAt lv cl rg t y := by
  have hmax := usize_max h64
  have hlow := hT.low
  have hpow : 2 ^ lv ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hlv
  have hsplit : 2 ^ lv = 64 * 2 ^ (lv - 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]
    congr 1
    omega
  unfold stack_open.basis.Terms.lift_loop1
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (v : alloc.vec.Vec F192) ↦ v.val.length = 2 ^ lv ∧ ∀ y, y < 2 ^ lv →
      (tableE v.val).getD y 0 = if y < 64 * i then ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD t 0 * termAt lv cl rg t y else 0) (fun (v : alloc.vec.Vec F192) ↦ v.val.length = 2 ^ lv ∧
      ∀ y, y < 2 ^ lv → (tableE v.val).getD y 0 = ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD t 0 * termAt lv cl rg t y) ?_ ?_ 0#usize w (by scalar_tac)
    ⟨by rw [hw, List.length_replicate], fun y hy ↦ by rw [hw, zeros_getD]; simp⟩
  · rintro i v hi ⟨hlen, hinv⟩
    refine ⟨v, ?_, hlen, fun y hy ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_loop1.body
      rust_run [Keccak256Proofs.range_next_ge i e hi.ge]
    · rw [hinv y hy, hi, he, ← hsplit]
      simp only [hy, ↓reduceIte]
  · rintro h v hh ⟨hlen, hinv⟩
    obtain ⟨h', hh', hnext⟩ := Keccak256Proofs.range_next_lt h e hh
    have hh2 : h.val < 2 ^ (lv - 6) := he ▸ hh
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul h 64#usize (by scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add h 1#usize (by scalar_tac)
    have hi3v' : i3.val = h.val + 1 := hi3v
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_mul i3 64#usize (by scalar_tac)
    have hi2v' : i2.val = 64 * h.val := by
      rw [hi2v, Nat.mul_comm]
      rfl
    have hi4v' : i4.val = 64 * h.val + 64 := by
      rw [hi4v, hi3v', Nat.mul_comm]
      show 64 * (h.val + 1) = _
      omega
    obtain ⟨s1, back, hback, hs1v, hbl, hbackv⟩ := vec_range_mut v i2 i4 (by omega) (by
      show i4.val ≤ v.val.length
      omega)
    obtain ⟨s2, hs2, hs2l, hs2v⟩ := lift_block_eq hT a ha phis (ringRow cl.length a.val) hphis h
      hh2 s1 (by
        show s1.val.length = 64
        rw [hs1v, List.length_take, List.length_drop]
        omega)
    have hs2l' : s2.val.length = 64 := hs2l
    refine ⟨h', back s2, hh', ?_, (hbl s2).trans hlen, fun y hy ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_loop1.body
      rust_run [hnext, VerifierProofs.Library.vec_deref phis, BLOCK_eq, hi2, hi3, hi4, hback, hs2]
    · have hmin : min i2.val v.val.length = 64 * h.val := by omega
      rw [tableE_es, hbackv s2 (by
        show s2.val.length = _
        omega), es_three_getD, List.length_take, hmin, hs2l', hh']
      by_cases h1 : y < 64 * h.val
      · simp only [h1, ↓reduceIte]
        rw [es_take_getD _ _ _ (by omega), ← tableE_es, hinv y hy]
        simp only [h1, show y < 64 * (h.val + 1) by omega, ↓reduceIte]
      · by_cases h2 : y < 64 * h.val + 64
        · simp only [h1, h2, ↓reduceIte]
          obtain ⟨x, hxe⟩ : ∃ x, x = y - 64 * h.val := ⟨_, rfl⟩
          have hy' : y = 64 * h.val + x := by omega
          have hx : x < 64 := by omega
          rw [← hxe, ← tableE_es, hs2v x hx, hs1v, tableE_es, es_take_getD _ _ _ (by omega),
            es_drop_getD, hi2v', ← hy', ← tableE_es, hinv y hy]
          simp only [h1, show y < 64 * (h.val + 1) by omega, ↓reduceIte, zero_add]
          rw [hy']
          exact block_sum hT a.val h.val x hx
        · simp only [h1, h2, ↓reduceIte]
          rw [es_drop_getD, hi4v', show 64 * h.val + 64 + (y - 64 * h.val - 64) = y by omega,
            ← tableE_es, hinv y hy]
          simp only [h1, show ¬ y < 64 * (h.val + 1) by omega, ↓reduceIte]

/-- **`lift` is the row of `A` against the terms**, over the lane block. -/
theorem lift_spec (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    {lv : ℕ} {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24)
    (a : Slice F192) (ha : a.length = nTerms cl rg) :
    ∃ w, stack_open.basis.Terms.lift terms a = ok w ∧ w.val.length = 2 ^ lv ∧
      ∀ x, x < 2 ^ lv → (tableE w.val).getD x 0 = ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD t 0 * termAt lv cl rg t x := by
  have hmax := usize_max h64
  have hlow := hT.low
  have hpow : 2 ^ lv ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hlv
  have hpow' : 2 ^ (lv - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨phis, hphis, hphisv⟩ := phis_loop hT a ha
  obtain ⟨len, hlen, hlenv⟩ := VerifierProofs.Library.usize_shl_one terms.lane_vars (by
    rw [hT.lane_vars]
    omega)
  obtain ⟨w, hw, hwv⟩ := Pool.filled_spec stable_primitives.field.gf2_64x3.F192.Insts.CoreMarkerCopy
    len ⟨0#u64, 0#u64, 0#u64⟩
  obtain ⟨d, hd, hdv⟩ := VerifierProofs.Multilinear.usize_sub terms.lane_vars 6#usize (by
    rw [hT.lane_vars]
    exact hlow)
  have hdv' : d.val = lv - 6 := by
    rw [hdv, hT.lane_vars]
    rfl
  obtain ⟨e, he, hev⟩ := VerifierProofs.Library.usize_shl_one d (by
    rw [hdv']
    omega)
  obtain ⟨w', hw', hw'l, hw'v⟩ := blocks_loop h64 hT hlv a ha phis hphisv w
    (by rw [hwv, hlenv, hT.lane_vars]) e (by rw [hev, hdv'])
  refine ⟨w', ?_, hw'l, hw'v⟩
  have hnb : stack_open.basis.Terms.n_blocks terms = ok e := by
    unfold stack_open.basis.Terms.n_blocks
    rw [LOW_VARS_eq]
    rust_run [hd, he]
  unfold stack_open.basis.Terms.lift
  rust_run [VerifierProofs.Library.vec_len terms.rings,
    VerifierProofs.Whir.with_capacity_ok stable_primitives.bit_fold.BitFold _,
    vec_ref_into_iter terms.rings, hphis, hlen, Field.zero_eq, hw, hnb, hw']

end PcsProofs.Basis
