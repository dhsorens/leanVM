import VerifierProofs.Layout.Stack
import VerifierProofs.Layout.Slot

/-!
# The columns' placements

`placed_at` and `build_layout`'s loop, which places every column: a column with a slot of
`q_keccak` at `q_keccak`'s offset plus its slot's words, every other column at its own offset, if
it has one.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

/-! ## What `stackOffsets` gives: blocks within the total -/

/-- `stackOffsets`' fold keeps a block within the total, and puts each block it places there. -/
theorem stackOffsets_fold_fits (size : ℕ → ℕ) (order : List ℕ) (offsets : List ℕ) (total i : ℕ)
    (h : offsets.getD i 0 + 2 ^ size i ≤ total ∨ (i ∈ order ∧ i < offsets.length)) :
    (order.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i))
        (offsets, total)).1.getD i 0 + 2 ^ size i ≤
      (order.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i))
        (offsets, total)).2 := by
  induction order generalizing offsets total with
  | nil =>
    rcases h with h | ⟨h, -⟩
    · exact h
    · cases h
  | cons j order ih =>
    rw [List.foldl_cons]
    refine ih _ _ ?_
    dsimp only
    by_cases hji : j = i
    · subst hji
      by_cases hlt : j < offsets.length
      · left
        simp [List.getD_eq_getElem?_getD, hlt]
      · rcases h with h | ⟨-, h⟩
        · left
          rw [List.set_eq_of_length_le (by omega)]
          exact Nat.le_trans h (Nat.le_add_right _ _)
        · omega
    · rcases h with h | ⟨hmem, hlen⟩
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hji, ← List.getD_eq_getElem?_getD]
        exact Nat.le_trans h (Nat.le_add_right _ _)
      · right
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact absurd rfl hji
        · exact ⟨hmem, by rw [List.length_set]; exact hlen⟩

/-- **A block `stackOffsets` places ends within the blocks' total.** -/
theorem stackOffsets_fits (sizes : List ℕ) (i : ℕ) (hi : i < sizes.length) :
    (stackOffsets sizes).1.getD i 0 + 2 ^ sizes.getD i 0 ≤ (sizes.map (2 ^ ·)).sum := by
  have hfit := stackOffsets_fold_fits (fun i ↦ sizes.getD i 0)
    ((List.range sizes.length).mergeSort fun i j ↦
      decide (sizes.getD j 0 < sizes.getD i 0) ||
        (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j)))
    (List.replicate sizes.length 0) 0 i
    (Or.inr ⟨(List.mergeSort_perm _ _).mem_iff.mpr (List.mem_range.mpr hi), by simpa using hi⟩)
  rw [(Bus.stackOffsets_fold _ _ _ _).2, Nat.zero_add,
    ((List.mergeSort_perm (List.range sizes.length) _).map _).sum_eq] at hfit
  have hsum : ((List.range sizes.length).map fun i ↦ 2 ^ sizes.getD i 0) = sizes.map (2 ^ ·) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi : i < sizes.length := by simpa using h2
    simp [hi]
  rw [hsum] at hfit
  exact hfit

/-! ## The loop -/

theorem u64_shl (x : Std.U64) (s : Std.Usize) (h : x.val * 2 ^ s.val < 2 ^ 64) (hs : s.val < 64) :
    ∃ z, x <<< s = ok z ∧ z.val = x.val * 2 ^ s.val := by
  have hlt : s.val < UScalarTy.U64.numBits := hs
  refine ⟨⟨x.bv <<< s.val⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hlt, ↓reduceIte]
  · show (x.bv <<< s.val).toNat = x.bv.toNat * 2 ^ s.val
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt h

theorem slotOf_lt {c s : ℕ} (h : slotOf c = some s) : s < 64 := by
  unfold slotOf at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- **`placed_at`**: the placement of a column of `2^variables` words at `index`, if it has one. -/
theorem placed_at_spec (kappa : Std.Usize) (index : Option Std.U64) :
    ∃ p, layout.placed_at kappa index = ok p ∧
      Option.map Multilinear.toPlacement p = Option.map
        (fun o : Std.U64 ↦ ({ variableCount := kappa.val, index := o.val } : Placement)) index := by
  cases index with
  | none => exact ⟨none, rfl, rfl⟩
  | some o =>
    exact ⟨some { «variables» := kappa, index := o },
      bind_of_eq (v := ({ «variables» := kappa, index := o } : multilinear.Placement)) rfl _, rfl⟩

/-- The placement of a column the statement's `placementsOf` gives, from the offset `O` of each
column with a block of its own and `q_keccak`'s offset `q`. -/
def placementAt (O : ℕ → Option ℕ) (q : ℕ) (kc : ℕ × ℕ) : Option Placement :=
  match slotOf kc.2 with
  | some slot => some { variableCount := kc.1, index := q + slot * 2 ^ kc.1 }
  | none => (O kc.2).map fun o ↦ { variableCount := kc.1, index := o }

/-- **`build_layout`'s loop**: every column's placement. The Rust shifts a slot by its column's
log-size and adds `q_keccak`'s offset in a `u64`. -/
theorem placements_spec (kappas : alloc.vec.Vec Std.Usize)
    (offsets : alloc.vec.Vec (Option Std.U64))
    (init : alloc.vec.Vec (Option multilinear.Placement)) (hinit : init.val = [])
    (O : ℕ → Option ℕ)
    (hoff : offsets.val.map (Option.map fun x : Std.U64 ↦ x.val) =
      (List.range kappas.length).map O)
    (q : ℕ) (hq : 5 < kappas.length) (hO : O 5 = some q) (hk : ∀ k ∈ kappas.val, k.val < 64)
    (hfit : ∀ c slot, c < kappas.length → slotOf c = some slot →
      q + slot * 2 ^ (kappas.val.map (·.val)).getD c 0 < 2 ^ 64) :
    ∃ r, layout.build_layout_loop { start := 0#usize, «end» := Slice.len kappas } kappas offsets
        init = ok r ∧
      r.val.map (Option.map Multilinear.toPlacement) =
        (kappas.val.map (·.val)).zipIdx.map (placementAt O q) := by
  have hofflen : offsets.val.length = kappas.val.length := by
    have := congrArg List.length hoff
    simpa using this
  have hat : ∀ (c : ℕ) (x : Option Std.U64), offsets.val[c]? = some x →
      Option.map (fun x : Std.U64 ↦ x.val) x = O c := by
    intro c x hx
    have hc : c < kappas.length := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      show c < kappas.val.length
      omega
    have := congrArg (·[c]?) hoff
    simpa [hx, hc] using this
  unfold layout.build_layout_loop
  refine Loops.range_loop _ (Slice.len kappas)
    (fun i (acc : alloc.vec.Vec (Option multilinear.Placement)) ↦
      acc.val.map (Option.map Multilinear.toPlacement) =
        ((kappas.val.map (·.val)).zipIdx.take i).map (placementAt O q)) _ ?_ ?_
    0#usize init (by scalar_tac) (by simp [hinit])
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simpa using hi.ge)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len kappas) hi
    have hi_lt : i.val < kappas.val.length := by simpa using hi
    obtain ⟨kappa, hkappa, hkappav⟩ := Library.vec_index kappas i hi_lt
    obtain ⟨o, hslot, hov⟩ := qkeccak_slot_spec i
    have hzip : (kappas.val.map (·.val)).zipIdx[i.val]? = some (kappa.val, i.val) := by
      rw [List.getElem?_zipIdx, List.getElem?_map, hkappav]
      simp
    have hgetD : (kappas.val.map (·.val)).getD i.val 0 = kappa.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hkappav]
      rfl
    have hlen : acc.val.length = i.val := by
      have := congrArg List.length hinv
      rw [List.length_map, List.length_map, List.length_take, List.length_zipIdx,
        List.length_map] at this
      omega
    have hroom : acc.length < Usize.max := by
      show acc.val.length < _
      scalar_tac
    suffices hindex : ∃ index p, (match o with
        | core.option.Option.None =>
          alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
            (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (core.option.Option Std.U64))
            offsets i
        | core.option.Option.Some slot => do
          let o2 ←
            alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
              (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (core.option.Option Std.U64))
              offsets layout.QKECCAK
          let i ← core.option.Option.expect o2 (toStr "q_keccak has a block")
          let i1 ← lift (UScalar.cast .U64 slot)
          let i2 ← i1 <<< kappa
          let i3 ← i + i2
          ok (core.option.Option.Some i3)) = ok index ∧
        layout.placed_at kappa index = ok p ∧
        Option.map Multilinear.toPlacement p = placementAt O q (kappa.val, i.val) by
      obtain ⟨index, p, hidx, hp, hpv⟩ := hindex
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc p hroom
      refine ⟨i', acc', hi', ?_, ?_⟩
      · unfold layout.build_layout_loop.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hkappa _).trans ((bind_of_eq hslot _).trans
          ((bind_of_eq hidx _).trans ((bind_of_eq hp _).trans ((bind_of_eq hpush _).trans rfl)))))
      · rw [hacc', hi', take_succ_of_getElem? _ _ _ hzip, List.map_append, List.map_append, hinv,
          List.map_singleton, List.map_singleton, hpv]
    cases o with
    | none =>
      obtain ⟨x, hx, hxv⟩ := Library.vec_index offsets i (by
        show i.val < offsets.val.length
        omega)
      obtain ⟨p, hp, hpv⟩ := placed_at_spec kappa x
      refine ⟨x, p, hx, hp, ?_⟩
      have hs : slotOf i.val = none := hov.symm
      rw [hpv, placementAt, hs, ← hat _ _ hxv]
      cases x <;> rfl
    | some slot =>
      have hs : slotOf i.val = some slot.val := hov.symm
      have hslot64 := slotOf_lt hs
      obtain ⟨x, hx, hxv⟩ := Library.vec_index offsets 5#usize (by
        show (5#usize : Std.Usize).val < offsets.val.length
        have : (5#usize : Std.Usize).val = 5 := rfl
        have hq' : 5 < kappas.val.length := hq
        omega)
      have hx5 := hat _ _ hxv
      rw [show (5#usize : Std.Usize).val = 5 from rfl, hO] at hx5
      obtain ⟨off, rfl, hoffv⟩ : ∃ off : Std.U64, x = some off ∧ off.val = q := by
        cases x with
        | none => cases hx5
        | some off => exact ⟨off, rfl, Option.some.inj hx5⟩
      have hfit' := hfit i.val slot.val hi_lt hs
      rw [hgetD] at hfit'
      have hcast : (UScalar.cast .U64 slot).val = slot.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U64 slot (by scalar_tac)
      obtain ⟨sh, hsh, hshv⟩ := u64_shl (UScalar.cast .U64 slot) kappa (by rw [hcast]; omega)
        (hk kappa (List.mem_of_getElem? hkappav))
      obtain ⟨sum, hsum, hsumv⟩ := Multilinear.u64_add off sh (by rw [hshv, hcast, hoffv]; omega)
      obtain ⟨p, hp, hpv⟩ := placed_at_spec kappa (some sum)
      refine ⟨some sum, p, ?_, hp, ?_⟩
      · rw [QKECCAK_eq]
        exact (bind_of_eq hx _).trans ((bind_of_eq (v := off) rfl _).trans
          ((bind_of_eq (v := UScalar.cast .U64 slot) rfl _).trans ((bind_of_eq hsh _).trans
          ((bind_of_eq hsum _).trans rfl))))
      · rw [hpv, placementAt, hs, Option.map_some, hsumv, hshv, hcast, hoffv]

end VerifierProofs.Layout
