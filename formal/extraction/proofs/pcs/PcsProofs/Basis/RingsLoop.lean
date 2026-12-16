import PcsProofs.Basis.Setup

/-!
# `initial_basis`: the ring claims

A ring claim's `Ring`: its weight over a block with the `BitFold` of it, its weight over the
blocks, and where its terms start. Beside it, its table on the lane bits.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `<&[T; N]>::try_from` on a slice of `N` elements: the elements. -/
theorem try_from_ok {T : Type} (N : Std.Usize) (s : Slice T) (h : s.val.length = N.val) :
    core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from N s =
      ok (core.result.Result.Ok (Std.Array.make N s.val h)) := by
  unfold core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
  exact dite_eq_left h

/-- The elements of an array made of a list. -/
theorem make_val {T : Type} (N : Std.Usize) (l : List T) (h : l.length = N.val) :
    (Std.Array.make N l h).val = l := by
  simp [Std.Array.make]

/-- A `Vec` as a slice. -/
theorem vec_as_slice {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.as_slice v = ok v := rfl

/-- The factors of a list of factors are as many. -/
theorem facs_length (l : List (Array F192 2#usize)) : (facs l).length = l.length := by
  simp [facs]

/-- **`initial_basis`'s loop over the ring claims**: a `Ring` and a table on the lane bits for
each. -/
theorem rings_build (h64 : System.Platform.numBits = 64) (log_n lane_vars : Std.Usize)
    (claims : Slice stack_open.StackClaim) (ring_offset : Std.Usize)
    (rings : Slice ring_switch.RingWeight) (hlog : log_n.val ≤ 30) (hl : 6 ≤ lane_vars.val)
    (hle : lane_vars.val ≤ log_n.val)
    (hfits : claims.val.length + 192 * rings.val.length ≤ Usize.max) :
    ∃ v ls, stack_open.basis.initial_basis_loop4 { start := 0#usize, «end» := Slice.len rings }
        log_n lane_vars claims ring_offset rings (Slice.new stack_open.basis.Ring)
        (Slice.new (alloc.vec.Vec F192)) = ok (v, ls) ∧
      v.val.length = rings.val.length ∧ ls.val.length = rings.val.length ∧
      ∀ r, r < rings.val.length → ∃ R t, v.val[r]? = some R ∧ ls.val[r]? = some t ∧
        RingIs lane_vars.val claims.val.length
          ((rings.val.map fun rw ↦
            pointFactors (es rw.point.val) ring_offset.val log_n.val).getD r []) r R ∧
        es t.val = tableL (((rings.val.map fun rw ↦
          pointFactors (es rw.point.val) ring_offset.val log_n.val).getD r []).drop
            lane_vars.val) := by
  have hmax := usize_max h64
  suffices hs : ∃ r : alloc.vec.Vec stack_open.basis.Ring × alloc.vec.Vec (alloc.vec.Vec F192),
      loop (fun x ↦ match x with
        | (iter1, v1, ring_lanes1) => stack_open.basis.initial_basis_loop4.body log_n lane_vars
            claims ring_offset rings iter1 v1 ring_lanes1)
        (({ start := 0#usize, «end» := Slice.len rings } : core.ops.range.Range Std.Usize),
          Slice.new stack_open.basis.Ring, Slice.new (alloc.vec.Vec F192)) = ok r ∧
      (r.1.val.length = rings.val.length ∧ r.2.val.length = rings.val.length ∧
      ∀ k, k < rings.val.length → ∃ R t, r.1.val[k]? = some R ∧ r.2.val[k]? = some t ∧
        RingIs lane_vars.val claims.val.length
          ((rings.val.map fun rw ↦
            pointFactors (es rw.point.val) ring_offset.val log_n.val).getD k []) k R ∧
        es t.val = tableL (((rings.val.map fun rw ↦
          pointFactors (es rw.point.val) ring_offset.val log_n.val).getD k []).drop
            lane_vars.val)) by
    obtain ⟨⟨v, ls⟩, hrun, h⟩ := hs
    exact ⟨v, ls, hrun, h⟩
  refine VerifierProofs.Loops.range_loop _ (Slice.len rings)
    (fun i (s : alloc.vec.Vec stack_open.basis.Ring × alloc.vec.Vec (alloc.vec.Vec F192)) ↦
      s.1.val.length = i ∧ s.2.val.length = i ∧
      ∀ k, k < i → ∃ R t, s.1.val[k]? = some R ∧ s.2.val[k]? = some t ∧
        RingIs lane_vars.val claims.val.length
          ((rings.val.map fun rw ↦
            pointFactors (es rw.point.val) ring_offset.val log_n.val).getD k []) k R ∧
        es t.val = tableL (((rings.val.map fun rw ↦
          pointFactors (es rw.point.val) ring_offset.val log_n.val).getD k []).drop
            lane_vars.val)) _ ?_ ?_
    0#usize _ (by scalar_tac) ⟨rfl, rfl, fun k hk ↦ absurd hk (by simp)⟩
  · rintro i ⟨v, ls⟩ hi ⟨h1, h2, h3⟩
    have hi' : i.val = rings.val.length := hi
    refine ⟨(v, ls), ?_, h1.trans hi', h2.trans hi', fun k hk ↦ h3 k (by omega)⟩
    unfold stack_open.basis.initial_basis_loop4.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro i ⟨v, ls⟩ hi ⟨h1, h2, h3⟩
    have h1' : v.val.length = i.val := h1
    have h2' : ls.val.length = i.val := h2
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hi2 : i.val < rings.val.length := hi
    obtain ⟨rw, hrw, hrwv⟩ := VerifierProofs.Library.slice_index rings i hi2
    obtain ⟨factors, hfactors, hfv⟩ := point_factors_eq h64 rw.point ring_offset log_n (by omega)
    have hF : (rings.val.map fun rw ↦
        pointFactors (es rw.point.val) ring_offset.val log_n.val).getD i.val [] =
        facs factors.val := by
      rw [hfv]
      simp [List.getD_eq_getElem?_getD, hrwv]
    have hfl : factors.val.length = log_n.val := by
      have := congrArg List.length hfv
      simpa [facs, pointFactors] using this
    have h6 : (6#usize : Std.Usize).val = 6 := rfl
    obtain ⟨s1, hs1, hs1v⟩ := vec_range_to factors 6#usize (by omega)
    have hs1l : s1.val.length = 6 := by
      rw [hs1v, List.length_take]
      omega
    obtain ⟨low, hlow, hlowv⟩ := table_eq s1 (by
      show 2 ^ s1.val.length ≤ _
      rw [hs1l]
      omega)
    have hlowl : low.val.length = (64#usize : Std.Usize).val := by
      have := congrArg List.length hlowv
      rw [tableL_length, facs_length, hs1l] at this
      simpa [es] using this
    obtain ⟨s3, hs3, hs3v⟩ := Keccak256Proofs.array_as_slice (Std.Array.make 64#usize low.val hlowl)
    have hs3v' : s3.val = low.val := by
      rw [hs3v, make_val]
    obtain ⟨bf, hbf, hbfI⟩ := bit_fold_new s3 (by
      show s3.val.length % 8 = 0
      rw [hs3v', hlowl]
      rfl)
    obtain ⟨s4, hs4, hs4v⟩ := vec_range factors 6#usize lane_vars (by omega) (by omega)
    have hs4l : s4.val.length = lane_vars.val - 6 := by
      rw [hs4v, List.length_take, List.length_drop]
      omega
    have hp24 : 2 ^ (lane_vars.val - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨hi_t, hhi_t, hhi_tv⟩ := table_eq s4 (by
      show 2 ^ s4.val.length ≤ _
      rw [hs4l]
      omega)
    have h192 : (192#usize : Std.Usize).val = 192 := rfl
    have hfit' : 192 * (i.val + 1) ≤ 192 * rings.val.length := Nat.mul_le_mul_left _ hi2
    obtain ⟨i2, hi2', hi2v⟩ := VerifierProofs.Multilinear.usize_mul 192#usize i (by
      rw [h192]
      omega)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add (Slice.len claims) i2 (by
      rw [hi2v, h192]
      show claims.val.length + 192 * i.val ≤ _
      omega)
    have hi3v' : i3.val = claims.val.length + 192 * i.val := by
      rw [hi3v, hi2v]
      rfl
    obtain ⟨R0, hR0⟩ : ∃ R0 : stack_open.basis.Ring, R0 =
      ({ e_lo := Std.Array.make 64#usize low.val hlowl, fold := bf, e_hi := hi_t, first := i3 } :
        stack_open.basis.Ring) := ⟨_, rfl⟩
    obtain ⟨v', hv', hv'v⟩ := VerifierProofs.Loops.vec_push v R0 (by
      show v.val.length < _
      omega)
    obtain ⟨s5, hs5, hs5v⟩ := vec_range_from factors lane_vars (by omega)
    obtain ⟨t, ht, htv⟩ := table_eq s5 (by
      show 2 ^ s5.val.length ≤ _
      have : 2 ^ s5.val.length ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by
        rw [hs5v, List.length_drop]
        omega)
      omega)
    obtain ⟨ls', hls', hls'v⟩ := VerifierProofs.Loops.vec_push ls t (by
      show ls.val.length < _
      omega)
    refine ⟨i', (v', ls'), hi', ?_, by show v'.val.length = _; rw [hv'v, List.length_append, h1', hi']; rfl,
      by show ls'.val.length = _; rw [hls'v, List.length_append, h2', hi']; rfl, fun k hk ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop4.body
      rw [hR0] at hv'
      rw [LOW_VARS_eq, DEGREE_E_eq]
      rust_run [hnext, hrw, VerifierProofs.Library.vec_deref rw.point, hfactors, hs1, hlow,
        vec_as_slice low, try_from_ok 64#usize low hlowl, expect_ok _ _, hs3, hbf, hs4, hhi_t,
        VerifierProofs.Library.slice_len claims, hi2', hi3, hv', hs5, ht, hls']
    · show ∃ R t, v'.val[k]? = some R ∧ ls'.val[k]? = some t ∧ _
      rw [hv'v, hls'v]
      by_cases hki : k < i.val
      · obtain ⟨R, t0, h4, h5, h6', h7⟩ := h3 k hki
        exact ⟨R, t0, by rw [List.getElem?_append_left (by omega)]; exact h4,
          by rw [List.getElem?_append_left (by omega)]; exact h5, h6', h7⟩
      · obtain rfl : k = i.val := by omega
        refine ⟨R0, t, by rw [List.getElem?_append_right (by omega), h1']; simp,
          by rw [List.getElem?_append_right (by omega), h2']; simp, ?_, ?_⟩
        · rw [hF, hR0]
          refine ⟨?_, ?_, ?_, hi3v'⟩
          · show es (Std.Array.make 64#usize low.val hlowl).val = _
            rw [make_val, hlowv, hs1v, facs, List.map_take, ← facs]
            rfl
          · show es hi_t.val = _
            rw [hhi_tv, hs4v, facs, List.map_take, List.map_drop, ← facs, List.drop_take]
            rfl
          · show BitFoldIs bf (es (Std.Array.make 64#usize low.val hlowl).val)
            rw [← hs3v]
            exact hbfI
        · rw [hF, htv, hs5v, facs, List.map_drop]
          rfl

end PcsProofs.Basis
