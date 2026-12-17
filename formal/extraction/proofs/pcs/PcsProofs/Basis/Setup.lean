import PcsProofs.Basis.Blocks

/-!
# `initial_basis`: the claims' factors and their tables

The first loops of `initial_basis`: the check that the ring claims are aligned, the point
claims' factors, a claim's `ClaimBlocks` from its factors, and the claims' tables on the lane
bits.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The factors a Rust list of factor lists stands for. -/
def facss (l : List (alloc.vec.Vec (Array F192 2#usize))) : List (List (E × E)) :=
  l.map fun v ↦ facs v.val

/-- **`initial_basis`'s check that the ring claims are aligned** passes. -/
theorem aligned_loop (h64 : System.Platform.numBits = 64) (rings : Slice ring_switch.RingWeight)
    (ring_offset : Std.Usize)
    (halign : ∀ rw ∈ rings.val, rw.point.val.length < 64 ∧
      2 ^ rw.point.val.length ∣ ring_offset.val) :
    stack_open.basis.initial_basis_loop0
      (rings : core.slice.iter.Iter ring_switch.RingWeight) ring_offset true = ok true := by
  have hmax := usize_max h64
  suffices hs : ∃ r, stack_open.basis.initial_basis_loop0
      (rings : core.slice.iter.Iter ring_switch.RingWeight) ring_offset true = ok r ∧ r = true by
    obtain ⟨r, hr, rfl⟩ := hs
    exact hr
  unfold stack_open.basis.initial_basis_loop0
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter ring_switch.RingWeight) xs ↦ it.val = xs)
    (fun xs (acc : Bool) ↦ acc = true ∧ ∀ rw ∈ xs, rw.point.val.length < 64 ∧
      2 ^ rw.point.val.length ∣ ring_offset.val) _ ?_ ?_ rings.val _ _ rfl ⟨rfl, halign⟩
  · rintro it acc hit ⟨rfl, -⟩
    refine ⟨true, ?_, rfl⟩
    unfold stack_open.basis.initial_basis_loop0.body
    rust_run [VerifierProofs.Library.iter_next_nil it hit]
  · rintro it rw xs acc hit ⟨rfl, hall⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it rw xs hit
    obtain ⟨h1, h2⟩ := hall rw (List.mem_cons_self ..)
    have hp : 2 ^ rw.point.val.length ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Library.usize_shl_one (Slice.len rw.point) (by
      show 2 ^ rw.point.val.length ≤ _
      omega)
    have hi1v' : i1.val = 2 ^ rw.point.val.length := hi1v
    refine ⟨it', true, ?_, hit'v, rfl, fun rw' hrw' ↦ hall rw' (List.mem_cons_of_mem _ hrw')⟩
    unfold stack_open.basis.initial_basis_loop0.body
    refine (Keccak256Proofs.bind_of_eq hit' _).trans ?_
    simp only [↓reduceIte]
    rust_run [VerifierProofs.Library.vec_len rw.point, hi1,
      Multilinear.is_multiple_of_dvd ring_offset i1 (by rw [hi1v']; exact Nat.two_pow_pos _)
        (by rw [hi1v']; exact h2)]

/-- **`initial_basis`'s loop over the point claims**: each claim's factors. -/
theorem factors_loop (h64 : System.Platform.numBits = 64) (claims : Slice stack_open.StackClaim)
    (log_n : Std.Usize) (hlog : log_n.val ≤ 30) :
    ∃ fs, stack_open.basis.initial_basis_loop1
        (claims : core.slice.iter.Iter stack_open.StackClaim) log_n
        (Slice.new (alloc.vec.Vec (Array F192 2#usize))) = ok fs ∧
      facss fs.val =
        claims.val.map fun c ↦ pointFactors (es c.low_point.val) c.offset.val log_n.val := by
  have hmax := claims.property
  unfold stack_open.basis.initial_basis_loop1
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter stack_open.StackClaim) xs ↦ it.val = xs)
    (fun xs (acc : alloc.vec.Vec (alloc.vec.Vec (Array F192 2#usize))) ↦
      ∃ pre, pre ++ xs = claims.val ∧ facss acc.val =
        pre.map fun c ↦ pointFactors (es c.low_point.val) c.offset.val log_n.val)
    _ ?_ ?_ claims.val _ _ rfl ⟨[], rfl, rfl⟩
  · rintro it acc hit ⟨pre, hpre, hacc⟩
    refine ⟨acc, ?_, ?_⟩
    · unfold stack_open.basis.initial_basis_loop1.body
      rust_run [VerifierProofs.Library.iter_next_nil it hit]
    · rw [hacc, ← hpre, List.append_nil]
  · rintro it c xs acc hit ⟨pre, hpre, hacc⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it c xs hit
    obtain ⟨v, hv, hvv⟩ := point_factors_eq h64 c.low_point c.offset log_n (by omega)
    have hlen : acc.val.length = pre.length := by
      have := congrArg List.length hacc
      simpa [facss] using this
    have hpl : pre.length < claims.val.length := by
      rw [← hpre]
      simp
    obtain ⟨acc', hacc', hacc'v⟩ := VerifierProofs.Loops.vec_push acc v (by
      show acc.val.length < _
      scalar_tac)
    refine ⟨it', acc', ?_, hit'v, pre ++ [c], by rw [List.append_assoc]; exact hpre, ?_⟩
    · unfold stack_open.basis.initial_basis_loop1.body
      rust_run [hit', VerifierProofs.Library.vec_deref c.low_point, hv, hacc']
    · rw [hacc'v, facss, List.map_append, List.map_append, ← facss, hacc]
      simp [hvv]

/-- **`initial_basis`'s task for a point claim**: its weight over the blocks, with the blocks
where it is not zero. -/
theorem claims_call (factors : alloc.vec.Vec (alloc.vec.Vec (Array F192 2#usize)))
    (lane_vars c : Std.Usize) (v1 : alloc.vec.Vec (Array F192 2#usize))
    (hv1 : factors.val[c.val]? = some v1) (hl : 6 ≤ lane_vars.val)
    (hle : lane_vars.val ≤ v1.val.length) (hlv : lane_vars.val ≤ 30) :
    ∃ cb, stack_open.basis.initial_basis.closure.Insts.CoreOpsFunctionFnTupleUsizeClaimBlocks.call
        (factors, lane_vars) c = ok cb ∧
      es cb.gamma.val = tableL (((facs v1.val).take lane_vars.val).drop 6) ∧
      cb.range.start.val ≤ cb.range.end.val ∧ cb.range.end.val ≤ 2 ^ (lane_vars.val - 6) ∧
      ∀ h, (tableE cb.gamma.val).getD h 0 ≠ 0 → cb.range.start.val ≤ h ∧ h < cb.range.end.val := by
  obtain ⟨v1', hv1', hv1'v⟩ := VerifierProofs.Library.vec_index factors c
    (List.getElem?_eq_some_iff.mp hv1).1
  obtain rfl : v1' = v1 := Option.some.inj (hv1'v.symm.trans hv1)
  have h6 : (6#usize : Std.Usize).val = 6 := rfl
  obtain ⟨s, hs, hsv⟩ := vec_range v1' 6#usize lane_vars (by omega) hle
  have hsl : s.val.length = lane_vars.val - 6 := by
    rw [hsv, List.length_take, List.length_drop]
    omega
  obtain ⟨v2, hv2, hv2v⟩ := table_eq s (by
    show 2 ^ s.val.length ≤ _
    rw [hsl]
    have : 2 ^ (lane_vars.val - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
    scalar_tac)
  obtain ⟨cb, hcb, hg, h1, h2, h3⟩ := claim_blocks_eq v2
  have hfac : facs s.val = ((facs v1'.val).take lane_vars.val).drop 6 := by
    rw [hsv, facs, List.map_take, List.map_drop, ← facs, List.drop_take]
    rfl
  have hv2l : v2.val.length = 2 ^ (lane_vars.val - 6) := by
    have := congrArg List.length hv2v
    rw [tableL_length] at this
    simpa [es, facs, hsl] using this
  refine ⟨cb, ?_, by rw [hg, hv2v, hfac], h1, by rw [← hv2l]; exact h2, by rw [hg]; exact h3⟩
  unfold stack_open.basis.initial_basis.closure.Insts.CoreOpsFunctionFnTupleUsizeClaimBlocks.call
  rw [LOW_VARS_eq]
  rust_run [hv1', hs, hv2, hcb]

/-- **`initial_basis`'s loop over the claims' tables on the lane bits.** -/
theorem lanes_loop (factors : alloc.vec.Vec (alloc.vec.Vec (Array F192 2#usize)))
    (lane_vars : Std.Usize) (hall : ∀ v ∈ factors.val, lane_vars.val ≤ v.val.length ∧
      v.val.length ≤ 30) :
    ∃ cls, stack_open.basis.initial_basis_loop5
        { start := 0#usize, «end» := Slice.len factors } lane_vars factors
        (Slice.new (alloc.vec.Vec F192)) = ok cls ∧ cls.val.length = factors.val.length ∧
      ∀ c, c < factors.val.length → ∃ v, cls.val[c]? = some v ∧
        es v.val = tableL (((facss factors.val).getD c []).drop lane_vars.val) := by
  have hmax := factors.property
  unfold stack_open.basis.initial_basis_loop5
  refine VerifierProofs.Loops.range_loop _ (Slice.len factors)
    (fun i (cls : alloc.vec.Vec (alloc.vec.Vec F192)) ↦ cls.val.length = i ∧
      ∀ c, c < i → ∃ v, cls.val[c]? = some v ∧
        es v.val = tableL (((facss factors.val).getD c []).drop lane_vars.val)) _ ?_ ?_
    0#usize _ (by scalar_tac) ⟨rfl, fun c hc ↦ absurd hc (by simp)⟩
  · rintro i cls hi ⟨hlen, hinv⟩
    have hi' : i.val = factors.val.length := hi
    refine ⟨cls, ?_, by rw [hlen, hi'], fun c hc ↦ hinv c (by omega)⟩
    unfold stack_open.basis.initial_basis_loop5.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro c cls hc ⟨hlen, hinv⟩
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    have hc2 : c.val < factors.val.length := hc
    obtain ⟨v, hv, hvv⟩ := VerifierProofs.Library.vec_index factors c hc2
    obtain ⟨h1, h2⟩ := hall v (List.mem_of_getElem? hvv)
    obtain ⟨s, hs, hsv⟩ := vec_range_from v lane_vars h1
    obtain ⟨t, ht, htv⟩ := table_eq s (by
      show 2 ^ s.val.length ≤ _
      have : 2 ^ s.val.length ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by
        rw [hsv, List.length_drop]
        omega)
      scalar_tac)
    obtain ⟨cls', hcls', hcls'v⟩ := VerifierProofs.Loops.vec_push cls t (by
      show cls.val.length < _
      scalar_tac)
    refine ⟨c', cls', hc', ?_, by rw [hcls'v, List.length_append, hlen, hc']; rfl, fun k hk ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop5.body
      rust_run [hnext, hv, hs, ht, hcls']
    · rw [hcls'v]
      by_cases hkc : k < c.val
      · obtain ⟨v0, h3, h4⟩ := hinv k hkc
        exact ⟨v0, by rw [List.getElem?_append_left (by omega)]; exact h3, h4⟩
      · obtain rfl : k = c.val := by omega
        refine ⟨t, by rw [List.getElem?_append_right (by omega), hlen]; simp, ?_⟩
        rw [htv, hsv, facs, List.map_drop, ← facs]
        simp [facss, List.getD_eq_getElem?_getD, hvv]

end PcsProofs.Basis
