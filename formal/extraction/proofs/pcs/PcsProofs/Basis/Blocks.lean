import PcsProofs.Basis.LiftBlock

/-!
# `initial_basis`: a claim's weight over the blocks

`claim_blocks` keeps a claim's weight over the blocks with the range of blocks where it is not
zero: the first block and one past the last.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Ranges of a `Vec` -/

/-- `&v[b..e]` of a `Vec`. -/
theorem vec_range {T : Type} (v : alloc.vec.Vec T) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ v.val.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v
        { start := b, «end» := e } = ok r ∧ r.val = (v.val.drop b.val).take (e.val - b.val) := by
  obtain ⟨r, hr, hrv⟩ := PcsProofs.Ntt.slice_range (v : Slice T) b e h he
  refine ⟨r, ?_, hrv⟩
  have hd : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  exact (Keccak256Proofs.bind_of_eq hd _).trans hr

/-- `&v[..e]` of a `Vec`. -/
theorem vec_range_to {T : Type} (v : alloc.vec.Vec T) (e : Std.Usize)
    (he : e.val ≤ v.val.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v
        { «end» := e } = ok r ∧ r.val = v.val.take e.val := by
  obtain ⟨r, hr, hrv⟩ := PcsProofs.Ntt.slice_range_to (v : Slice T) e he
  refine ⟨r, ?_, hrv⟩
  have hd : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  exact (Keccak256Proofs.bind_of_eq hd _).trans hr

/-- `&v[b..]` of a `Vec`. -/
theorem vec_range_from {T : Type} (v : alloc.vec.Vec T) (b : Std.Usize)
    (hb : b.val ≤ v.val.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v
        { start := b } = ok r ∧ r.val = v.val.drop b.val := by
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.Library.slice_index_from (v : Slice T) b hb
  refine ⟨r, ?_, hrv⟩
  have hd : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  exact (Keccak256Proofs.bind_of_eq hd _).trans hr

/-! ## `claim_blocks` -/

/-- **`claim_blocks` keeps the table and a range that holds every block where it is not
zero.** -/
theorem claim_blocks_eq (gamma : alloc.vec.Vec F192) :
    ∃ cb, stack_open.basis.claim_blocks gamma = ok cb ∧ cb.gamma = gamma ∧
      cb.range.start.val ≤ cb.range.end.val ∧ cb.range.end.val ≤ gamma.val.length ∧
      ∀ h, (tableE gamma.val).getD h 0 ≠ 0 → cb.range.start.val ≤ h ∧ h < cb.range.end.val := by
  have hmax := gamma.property
  obtain ⟨r, hrun, h1, h2, h3⟩ : ∃ r : Std.Usize × Std.Usize,
      stack_open.basis.claim_blocks_loop { start := 0#usize, «end» := Slice.len gamma } gamma
        0#usize 0#usize false = ok r ∧ r.1.val ≤ r.2.val ∧ r.2.val ≤ gamma.val.length ∧
      ∀ h, h < gamma.val.length → (tableE gamma.val).getD h 0 ≠ 0 →
        r.1.val ≤ h ∧ h < r.2.val := by
    unfold stack_open.basis.claim_blocks_loop
    refine VerifierProofs.Loops.range_loop _ (Slice.len gamma)
      (fun i (s : Std.Usize × Std.Usize × Bool) ↦ s.1.val ≤ s.2.1.val ∧ s.2.1.val ≤ i ∧
        (s.2.2 = false → ∀ h, h < i → (tableE gamma.val).getD h 0 = 0) ∧
        ∀ h, h < i → (tableE gamma.val).getD h 0 ≠ 0 → s.1.val ≤ h ∧ h < s.2.1.val) _ ?_ ?_
      0#usize (0#usize, 0#usize, false) (by scalar_tac)
      ⟨le_refl _, le_refl _, fun _ h hh ↦ absurd hh (by simp), fun h hh ↦ absurd hh (by simp)⟩
    · rintro i ⟨first, e, seen⟩ hi ⟨h1, h2, -, h4⟩
      have hi' : i.val = gamma.val.length := hi
      have h2' : e.val ≤ i.val := h2
      refine ⟨(first, e), ?_, h1, by show e.val ≤ gamma.val.length; omega,
        fun h hh ↦ h4 h (by omega)⟩
      unfold stack_open.basis.claim_blocks_loop.body
      rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
    · rintro h ⟨first, e, seen⟩ hh ⟨h1, h2, h3, h4⟩
      have h1' : first.val ≤ e.val := h1
      have h2' : e.val ≤ h.val := h2
      have h4' : ∀ k, k < h.val → (tableE gamma.val).getD k 0 ≠ 0 → first.val ≤ k ∧ k < e.val :=
        h4
      obtain ⟨h', hh', hnext⟩ := Keccak256Proofs.range_next_lt h _ hh
      have hh2 : h.val < gamma.val.length := hh
      obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index gamma h hh2
      have hfe := Multilinear.tableE_getD _ _ _ hfv
      by_cases hne : toE f ≠ 0
      · obtain ⟨e1, he1, he1v⟩ := VerifierProofs.Multilinear.usize_add h 1#usize (by scalar_tac)
        have he1v' : e1.val = h.val + 1 := he1v
        have hpre : stack_open.basis.claim_blocks_loop.body gamma
            { start := h, «end» := Slice.len gamma } first e seen =
            (do
              let (first1, seen1) ← if seen then ok (first, seen) else ok (h, true)
              let end1 ← h + 1#usize
              ok (ControlFlow.cont
                (({ start := h', «end» := Slice.len gamma } : core.ops.range.Range Std.Usize),
                  first1, end1, seen1))) := by
          unfold stack_open.basis.claim_blocks_loop.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hf _).trans ?_
          refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
          refine (Keccak256Proofs.bind_of_eq (ne_zero f) _).trans ?_
          rw [decide_eq_true hne]
          simp only [↓reduceIte]
        cases seen with
        | true =>
          refine ⟨h', (first, e1, true), hh', ?_, by show first.val ≤ e1.val; omega,
            by show e1.val ≤ h'.val; omega, fun hc ↦ absurd hc (by simp), fun k hk hkz ↦ ?_⟩
          · refine hpre.trans ?_
            simp only [↓reduceIte]
            exact (Aeneas.Std.bind_ok _ _).trans ((Keccak256Proofs.bind_of_eq he1 _).trans rfl)
          · show first.val ≤ k ∧ k < e1.val
            by_cases hkh : k < h.val
            · have := h4' k hkh hkz
              omega
            · omega
        | false =>
          refine ⟨h', (h, e1, true), hh', ?_, by show h.val ≤ e1.val; omega,
            by show e1.val ≤ h'.val; omega, fun hc ↦ absurd hc (by simp), fun k hk hkz ↦ ?_⟩
          · refine hpre.trans ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (Aeneas.Std.bind_ok _ _).trans ((Keccak256Proofs.bind_of_eq he1 _).trans rfl)
          · show h.val ≤ k ∧ k < e1.val
            by_cases hkh : k < h.val
            · exact absurd (h3 rfl k hkh) hkz
            · omega
      · refine ⟨h', (first, e, seen), hh', ?_, h1, by show e.val ≤ h'.val; omega,
          fun hs k hk ↦ ?_, fun k hk hkz ↦ ?_⟩
        · unfold stack_open.basis.claim_blocks_loop.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hf _).trans ?_
          refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
          refine (Keccak256Proofs.bind_of_eq (ne_zero f) _).trans ?_
          rw [decide_eq_false hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases hkh : k < h.val
          · exact h3 hs k hkh
          · obtain rfl : k = h.val := by omega
            rw [hfe]
            exact not_not.mp hne
        · by_cases hkh : k < h.val
          · exact h4 k hkh hkz
          · obtain rfl : k = h.val := by omega
            rw [hfe] at hkz
            exact absurd hkz hne
  obtain ⟨first, e⟩ := r
  refine ⟨{ gamma, range := { start := first, «end» := e } }, ?_, rfl, h1, h2, fun h hz ↦ ?_⟩
  · unfold stack_open.basis.claim_blocks
    rust_run [VerifierProofs.Library.vec_len gamma, hrun]
  · by_cases hh : h < gamma.val.length
    · exact h3 h hh hz
    · exact absurd (Multilinear.tableE_getD_none _ _ (by omega)) hz

end PcsProofs.Basis
