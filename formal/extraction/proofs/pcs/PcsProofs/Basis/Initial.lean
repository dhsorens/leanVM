import PcsProofs.Basis.Rows

/-!
# `initial_basis`: the terms and the table `A`

`initial_basis` returns the terms of its claims, the point claims' factors from
`point_factors` at their offsets and the ring claims' at the ring offset, and the table `A`, a
row per lane: a point claim's entry is its scale times its weight on the lane bits, and a ring
claim's 192 entries are what `RingWeight::apply` returns at the coordinate basis times the
ring claim's weight on the lane bits, zero where that weight is zero.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The factors of the point claims. -/
def claimFactors (claims : List stack_open.StackClaim) (bits : ℕ) : List (List (E × E)) :=
  claims.map fun c ↦ pointFactors (es c.low_point.val) c.offset.val bits

/-- The factors of the ring claims, all placed at one offset. -/
def ringFactors (rings : List ring_switch.RingWeight) (offset bits : ℕ) : List (List (E × E)) :=
  rings.map fun rw ↦ pointFactors (es rw.point.val) offset bits

/-- Patterns with the same claims list the same claims. -/
theorem pats_same_claims (ps3 ps4 : List stack_open.basis.Pattern)
    (hlen : ps4.length = ps3.length)
    (h : ∀ (q : ℕ) (p : stack_open.basis.Pattern), ps3[q]? = some p →
      ∃ p', ps4[q]? = some p' ∧ p'.claims = p.claims) :
    (ps4.flatMap fun p ↦ nats p.claims.val) = ps3.flatMap fun p ↦ nats p.claims.val := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem? fun q ↦ ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hq : ps3[q]? with
  | none =>
    have : ps4[q]? = none := List.getElem?_eq_none (by
      have := List.getElem?_eq_none_iff.mp hq
      omega)
    rw [this]
  | some p =>
    obtain ⟨p', hp', hc⟩ := h q p hq
    rw [hp']
    simp [hc]

/-- **`initial_basis` returns the terms of its claims and the table `A`.** The Rust asserts
that the ring claims are aligned, divides by the number of terms, and its tables fit a
`usize`. -/
theorem initial_basis_terms (h64 : System.Platform.numBits = 64) (log_n lane_vars : Std.Usize)
    (claims : Slice stack_open.StackClaim) (lambdas : Slice F192) (ring_offset : Std.Usize)
    (rings : Slice ring_switch.RingWeight) (hlog : log_n.val ≤ 30)
    (hlane : lane_vars.val + 6 = log_n.val) (hlow : 6 ≤ lane_vars.val)
    (hlen : claims.length = lambdas.length)
    (hpos : 0 < claims.length + 192 * rings.length)
    (hfits : 64 * (claims.length + 192 * rings.length) ≤ Usize.max)
    (halign : ∀ rw ∈ rings.val, rw.point.val.length < 64 ∧
      2 ^ rw.point.val.length ∣ ring_offset.val) :
    ∃ terms a, stack_open.basis.initial_basis log_n lane_vars claims lambdas ring_offset rings =
        ok (terms, a) ∧
      TermsIs terms lane_vars.val (claimFactors claims.val log_n.val)
        (ringFactors rings.val ring_offset.val log_n.val) ∧
      a.val.length = 64 * (claims.length + 192 * rings.length) ∧
      (∀ i c, i < 64 → c < claims.length →
        (tableE a.val).getD (i * (claims.length + 192 * rings.length) + c) 0 =
          (es lambdas.val).getD c 0 *
            laneWeight lane_vars.val ((claimFactors claims.val log_n.val).getD c []) i) ∧
      ∀ i r w (hr : r < rings.val.length), i < 64 → w < 192 →
        (laneWeight lane_vars.val
            ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i = 0 →
          (tableE a.val).getD
            (i * (claims.length + 192 * rings.length) + (claims.length + 192 * r + w)) 0 = 0) ∧
        (laneWeight lane_vars.val
            ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i ≠ 0 →
          ∃ value y, toE value = RingSwitch.unitE w * laneWeight lane_vars.val
              ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i ∧
            ring_switch.RingWeight.apply rings.val[r] value = ok y ∧
            (tableE a.val).getD
              (i * (claims.length + 192 * rings.length) + (claims.length + 192 * r + w)) 0 =
                toE y) := by
  have hmax := usize_max h64
  have hlen' : claims.val.length = lambdas.val.length := hlen
  have hpos' : 0 < claims.val.length + 192 * rings.val.length := hpos
  have hfits' : 64 * (claims.val.length + 192 * rings.val.length) ≤ Usize.max := hfits
  have hcll : (claimFactors claims.val log_n.val).length = claims.val.length := by
    simp [claimFactors]
  have hrgl : (ringFactors rings.val ring_offset.val log_n.val).length = rings.val.length := by
    simp [ringFactors]
  have pointFactors_length : ∀ (p : List E) (o b : ℕ), (pointFactors p o b).length = b :=
    fun p o b ↦ by simp [pointFactors]
  have hcfl : ∀ c, c < claims.val.length →
      ((claimFactors claims.val log_n.val).getD c []).length = log_n.val := by
    intro c hc
    simp [claimFactors, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
      pointFactors_length]
  have hd6 : log_n.val - lane_vars.val = 6 := by omega
  -- The factors.
  obtain ⟨fs, hfs, hfsv⟩ := factors_loop h64 claims log_n hlog
  have hfsv' : facss fs.val = claimFactors claims.val log_n.val := hfsv
  have hfl : fs.val.length = claims.val.length := by
    have := congrArg List.length hfsv
    simpa [facss] using this
  have hfv : ∀ (c : ℕ) (v1 : alloc.vec.Vec (Array F192 2#usize)), fs.val[c]? = some v1 →
      facs v1.val = (claimFactors claims.val log_n.val).getD c [] ∧
        v1.val.length = log_n.val := by
    intro c v1 h
    have hc := (List.getElem?_eq_some_iff.mp h).1
    have h1 : (facss fs.val).getD c [] = facs v1.val := by
      simp [facss, List.getD_eq_getElem?_getD, h]
    have h2 : facs v1.val = (claimFactors claims.val log_n.val).getD c [] := by
      rw [← h1, hfsv']
    refine ⟨h2, ?_⟩
    rw [← facs_length, h2]
    exact hcfl c (by omega)
  have hfsall : ∀ v1 ∈ fs.val, v1.val.length = log_n.val := by
    intro v1 hv1
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hv1
    exact (hfv c v1 hc).2
  -- A point claim's blocks.
  have hinh : Inhabited stack_open.basis.ClaimBlocks :=
    ⟨⟨Slice.new F192, ⟨0#usize, 0#usize⟩⟩⟩
  obtain ⟨v, hv, hvl, hvP⟩ := Multilinear.map_collect_rel
    stack_open.basis.initial_basis.closure.Insts.CoreOpsFunctionFnTupleUsizeClaimBlocks
    (Slice.len claims) (fs, lane_vars)
    (fun k (cb : stack_open.basis.ClaimBlocks) ↦
      es cb.gamma.val = tableL
        ((((claimFactors claims.val log_n.val).getD k []).take lane_vars.val).drop 6) ∧
      cb.range.start.val ≤ cb.range.end.val ∧ cb.range.end.val ≤ 2 ^ (lane_vars.val - 6) ∧
      ∀ h, (tableE cb.gamma.val).getD h 0 ≠ 0 →
        cb.range.start.val ≤ h ∧ h < cb.range.end.val)
    (fun i hi ↦ by
      have hi' : i.val < fs.val.length := by
        rw [hfl]
        exact hi
      obtain ⟨g1, g2⟩ := hfv i.val _ (List.getElem?_eq_getElem hi')
      obtain ⟨cb, hcb, k1, k2, k3, k4⟩ := claims_call fs lane_vars i _
        (List.getElem?_eq_getElem hi') hlow (by omega) (by omega)
      exact ⟨cb, hcb, by rw [k1, g1], k2, k3, k4⟩)
  have hvl' : v.val.length = claims.val.length := hvl
  -- The patterns.
  obtain ⟨ps3, hps3, hpat, hperm, hfew⟩ := patterns_build fs (fun v1 hv1 ↦ by
    have := hfsall v1 hv1
    omega)
  obtain ⟨ps4, hps4, hps4l, hps4v⟩ := active_build lane_vars v ps3 hlow (by omega)
    (fun p hp k hk ↦ by
      obtain ⟨-, -, -, h4⟩ := hpat p hp
      obtain ⟨y, hy, hP⟩ := hvP k.val (by
        have := (h4 k hk).1
        show k.val < claims.val.length
        omega)
      exact ⟨y, hy, hP.2.1, hP.2.2.1⟩)
  -- The rings and the tables on the lane bits.
  obtain ⟨v5, rls, hrings, hv5l, hrlsl, hrv⟩ := rings_build h64 log_n lane_vars claims
    ring_offset rings hlog hlow (by omega) (by omega)
  obtain ⟨cls, hcls, hclsl, hclsv⟩ := lanes_loop fs lane_vars (fun v1 hv1 ↦ by
    have := hfsall v1 hv1
    omega)
  have hclsl' : cls.val.length = claims.val.length := hclsl.trans hfl
  -- The terms.
  have hT : TermsIs { lane_vars := lane_vars, claims := v, patterns := ps4, rings := v5 }
      lane_vars.val (claimFactors claims.val log_n.val)
      (ringFactors rings.val ring_offset.val log_n.val) := by
    refine ⟨rfl, hlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro fs' hfs'
      rw [List.mem_append] at hfs'
      rcases hfs' with h | h
      · unfold claimFactors at h
        obtain ⟨cl, -, rfl⟩ := List.mem_map.mp h
        rw [pointFactors_length]
        omega
      · unfold ringFactors at h
        obtain ⟨rw, -, rfl⟩ := List.mem_map.mp h
        rw [pointFactors_length]
        omega
    · show v.val.length = _
      rw [hvl', hcll]
    · intro c hc
      have hc' : c < v.val.length := hc
      obtain ⟨y, hy, hP⟩ := hvP c (by
        show c < claims.val.length
        omega)
      obtain rfl : y = v.val[c] := by
        rw [List.getElem?_eq_getElem hc'] at hy
        exact (Option.some.inj hy).symm
      exact hP.1
    · intro c hc
      have hc' : c < v.val.length := hc
      obtain ⟨y, hy, hP⟩ := hvP c (by
        show c < claims.val.length
        omega)
      obtain rfl : y = v.val[c] := by
        rw [List.getElem?_eq_getElem hc'] at hy
        exact (Option.some.inj hy).symm
      exact ⟨hP.2.1, hP.2.2.1⟩
    · intro c hc h
      have hc' : c < v.val.length := hc
      obtain ⟨y, hy, hP⟩ := hvP c (by
        show c < claims.val.length
        omega)
      obtain rfl : y = v.val[c] := by
        rw [List.getElem?_eq_getElem hc'] at hy
        exact (Option.some.inj hy).symm
      exact hP.2.2.2 h
    · intro p hp
      have hp' : p ∈ ps4.val := hp
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hp'
      have hq3 : q < ps3.val.length := by
        rw [← hps4l]
        exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨A, hA, hAl, hAv⟩ := hps4v q _ (List.getElem?_eq_getElem hq3)
      obtain rfl : p = { ps3.val[q] with active := A } := Option.some.inj (hq.symm.trans hA)
      obtain ⟨g1, g2, -, g4⟩ := hpat _ (List.getElem_mem hq3)
      refine ⟨g1, g2, fun c hc ↦ ?_, hAl, fun c hc hk h h1 h2 ↦ ?_⟩
      · obtain ⟨k1, k2⟩ := g4 c hc
        exact ⟨by rw [hcll, ← hfl]; exact k1, by rw [← hfsv']; exact k2⟩
      · exact hAv c hc _ (List.getElem?_eq_getElem hk) h h1 h2
    · show (ps4.val.flatMap fun p ↦ nats p.claims.val).Perm _
      rw [pats_same_claims ps3.val ps4.val hps4l (fun q p hq ↦ by
        obtain ⟨A, hA, -⟩ := hps4v q p hq
        exact ⟨_, hA, rfl⟩), hcll, ← hfl]
      exact hperm
    · show ps4.val.length ≤ _
      rw [hps4l, hcll, ← hfl]
      exact hfew
    · show v5.val.length = _
      rw [hv5l, hrgl]
    · intro r hr
      have hr' : r < v5.val.length := hr
      obtain ⟨R, t, hR, -, hRI, -⟩ := hrv r (by omega)
      obtain rfl : R = v5.val[r] := by
        rw [List.getElem?_eq_getElem hr'] at hR
        exact (Option.some.inj hR).symm
      rw [hcll]
      exact hRI
  -- The table.
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 192#usize (Slice.len v5) (by
    show 192 * v5.val.length ≤ _
    omega)
  obtain ⟨n, hn', hnv'⟩ := VerifierProofs.Multilinear.usize_add (Slice.len v) i2 (by
    rw [hi2v]
    show v.val.length + 192 * v5.val.length ≤ _
    omega)
  have hnv : n.val = claims.val.length + 192 * rings.val.length := by
    rw [hnv', hi2v, ← hvl', ← hv5l]
    rfl
  have hn : stack_open.basis.Terms.n_terms
      { lane_vars := lane_vars, claims := v, patterns := ps4, rings := v5 } = ok n := by
    unfold stack_open.basis.Terms.n_terms
    rw [DEGREE_E_eq]
    rust_run [VerifierProofs.Library.vec_len v, VerifierProofs.Library.vec_len v5, hi2, hn']
  obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Multilinear.usize_sub log_n lane_vars (by omega)
  have hi6v' : i6.val = 6 := by omega
  obtain ⟨i7, hi7, hi7v⟩ := PcsProofs.Ntt.usize_shl n i6 (by
    rw [hi6v', hnv]
    omega) (by
    rw [h64, hi6v']
    decide)
  obtain ⟨a0, ha0, ha0v⟩ := VerifierProofs.Library.from_elem
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    ⟨0#u64, 0#u64, 0#u64⟩ i7
  have ha0l : a0.val.length = 64 * n.val := by
    rw [ha0v, List.length_replicate, hi7v, hi6v']
    omega
  obtain ⟨i9, hi9, hi9v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len a0) n (by omega)
  have hi9v' : i9.val = 64 := by
    rw [hi9v]
    show a0.val.length / n.val = 64
    rw [ha0l]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨a1, ha1, ha1l, hrow⟩ := rows_build lambdas rings v5 rls cls n i9 a0
    (hclsl'.trans hlen')
    (fun c hc ↦ by
      obtain ⟨t, ht, htv⟩ := hclsv c (by omega)
      refine ⟨t, ht, ?_⟩
      have := congrArg List.length htv
      rw [tableL_length, List.length_drop, hfsv', hcfl c (by omega), hd6] at this
      rw [hi9v']
      simpa [es] using this.ge)
    (fun r hr ↦ by
      obtain ⟨R, t, hR, ht, hRI, htv⟩ := hrv r hr
      refine ⟨R, t, hR, by rw [hRI.first, hclsl'], ht, ?_⟩
      have hl : ((rings.val.map fun rw ↦
          pointFactors (es rw.point.val) ring_offset.val log_n.val).getD r []).length =
            log_n.val := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, pointFactors_length]
      have := congrArg List.length htv
      rw [tableL_length, List.length_drop, hl, hd6] at this
      rw [hi9v']
      simpa [es] using this.ge)
    (by rw [hnv, hclsl'])
    (by rw [ha0l, hi9v'])
    (fun x hx ↦ by
      rw [ha0v] at hx
      exact List.eq_of_mem_replicate hx)
  refine ⟨_, a1, ?_, hT, ?_, fun i c hi hc ↦ ?_, fun i r w hr hi hw ↦ ?_⟩
  · unfold stack_open.basis.initial_basis
    rw [LOW_VARS_eq]
    rust_run [VerifierProofs.Library.slice_len claims, VerifierProofs.Library.slice_len lambdas,
      massert_true _ ((UScalar.eq_equiv (Slice.len claims) (Slice.len lambdas)).2 hlen'), massert_true _ (by scalar_tac),
      VerifierProofs.Library.slice_into_iter rings, aligned_loop h64 rings ring_offset halign,
      massert_true _ rfl, VerifierProofs.Library.slice_len claims,
      VerifierProofs.Whir.with_capacity_ok _ _, VerifierProofs.Library.slice_into_iter claims,
      hfs, VerifierProofs.Library.slice_len claims, hv, vec_new_ok stack_open.basis.Pattern,
      vec_new_ok stack_open.basis.Ring, VerifierProofs.Library.vec_len fs, hps3,
      VerifierProofs.Library.vec_len ps3, hps4, vec_new_ok (alloc.vec.Vec F192),
      VerifierProofs.Library.slice_len rings, hrings, VerifierProofs.Library.vec_len fs,
      VerifierProofs.Whir.with_capacity_ok _ _, hcls, hn, hi6, hi7, Field.zero_eq, ha0,
      VerifierProofs.Library.vec_len a0, hi9, ha1]
  · show a1.val.length = 64 * (claims.val.length + 192 * rings.val.length)
    rw [ha1l, ha0l, hnv]
  · have hc' : c < claims.val.length := hc
    obtain ⟨t, ht, htv⟩ := hclsv c (by omega)
    obtain ⟨x, hx, hxv⟩ := (hrow i (by omega)).1 c t ht
    rw [hnv] at hx
    refine ((tableE_es _ _).trans (es_getD_of _ _ _ hx)).trans ?_
    rw [hxv, htv, hfsv']
    rfl
  · obtain ⟨R, t, hR, ht, -, htv⟩ := hrv r hr
    have hrow2 := (hrow i (by omega)).2 r rings.val[r] t (List.getElem?_eq_getElem hr) ht w hw
    rw [hnv, hclsl'] at hrow2
    have hLW : laneWeight lane_vars.val
        ((ringFactors rings.val ring_offset.val log_n.val).getD r []) i =
          (es t.val).getD i 0 := by
      rw [htv]
      rfl
    rw [hLW]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · exact (tableE_es _ _).trans (es_getD_of _ _ _ (hrow2.1 h0))
    · obtain ⟨value, y, g1, g2, g3⟩ := hrow2.2 h1
      exact ⟨value, y, g1, g2, (tableE_es _ _).trans (es_getD_of _ _ _ g3)⟩

end PcsProofs.Basis
