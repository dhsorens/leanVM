import PcsProofs.Basis.Chunk
import PcsProofs.Ntt.Written

/-!
# `LaneRounds::finish`: the folded stack

After the six rounds `finish` folds the stack's lanes at the challenges: a lane's weight eight
times over (`finish`'s loop), then the lane block on the pool, eight positions a task
(`lane_chunk`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`finish`'s loop**: each lane's weight, eight times over. -/
theorem weights_loop (eq : alloc.vec.Vec F192) (e : Std.Usize) (he : e.val = eq.val.length) :
    ∃ ws, whir_lanes.LaneRounds.finish_loop { start := 0#usize, «end» := e } eq
        (Slice.new stable_primitives.field.lanes.portable.F192x8) = ok ws ∧
      ws.val.length = eq.val.length ∧ ∀ l, l < ws.val.length →
        ∃ fx, ws.val[l]? = some fx ∧ es fx.val = List.replicate 8 ((es eq.val).getD l 0) := by
  have hmax := eq.property
  unfold whir_lanes.LaneRounds.finish_loop
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (ws : alloc.vec.Vec stable_primitives.field.lanes.portable.F192x8) ↦
      ws.val.length = i ∧ ∀ l, l < ws.val.length →
        ∃ fx, ws.val[l]? = some fx ∧ es fx.val = List.replicate 8 ((es eq.val).getD l 0)) _ ?_ ?_
    0#usize _ (by scalar_tac) ⟨rfl, fun l hl ↦ absurd hl (by simp)⟩
  · rintro i ws hi ⟨hlen, hinv⟩
    refine ⟨ws, ?_, by rw [hlen, hi, he], hinv⟩
    unfold whir_lanes.LaneRounds.finish_loop.body
    rust_run [Keccak256Proofs.range_next_ge i e hi.ge]
  · rintro l ws hl ⟨hlen, hinv⟩
    obtain ⟨l', hl', hnext⟩ := Keccak256Proofs.range_next_lt l e hl
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index eq l (by
      show l.val < eq.val.length
      omega)
    obtain ⟨fx, hfx, hfxv⟩ := Lanes.splat_spec f
    obtain ⟨ws', hws', hws'v⟩ := VerifierProofs.Loops.vec_push ws fx (by
      show ws.val.length < _
      scalar_tac)
    refine ⟨l', ws', hl', ?_, by rw [hws'v, List.length_append, hlen, hl']; rfl, fun m hm ↦ ?_⟩
    · unfold whir_lanes.LaneRounds.finish_loop.body
      rust_run [hnext, hf, hfx, hws']
    · rw [hws'v] at hm ⊢
      by_cases hml : m < ws.val.length
      · obtain ⟨fx0, h1, h2⟩ := hinv m hml
        exact ⟨fx0, by rw [List.getElem?_append_left hml]; exact h1, h2⟩
      · have hme : m = ws.val.length := by
          rw [List.length_append, List.length_singleton] at hm
          omega
        refine ⟨fx, by rw [hme, List.getElem?_append_right (le_refl _)]; simp, ?_⟩
        rw [hfxv, hme, hlen, ← tableE_es, Multilinear.tableE_getD _ _ _ hfv]

/-- `&v[..]` of a `Vec` is its slice. -/
theorem vec_range_full {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice T) v () =
        ok (v : Slice T) := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  rfl

/-- **The stack's lanes folded at the weights**, the lane block built on the pool. -/
theorem folded_stack (stack : Slice F64)
    (weights : Slice stable_primitives.field.lanes.portable.F192x8) (eqs : List E)
    (hW : ∀ l, l < weights.val.length →
      ∃ fx, weights.val[l]? = some fx ∧ es fx.val = List.replicate 8 (eqs.getD l 0))
    (len : Std.Usize) (h8 : 8 ∣ len.val) (hlen : 0 < len.val) (hfit : len.val + 8 ≤ Usize.max)
    (lanes : ℕ) (hst : stack.val.length = lanes * len.val) (hlw : lanes ≤ weights.val.length) :
    ∃ v, collect_chunks
        whir_lanes.LaneRounds.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF1928 len
        (stack, weights, len) = ok v ∧ v.val.length = len.val ∧
      ∀ x, x < len.val → (tableE v.val).getD x 0 = ∑ l ∈ Finset.range lanes,
        eqs.getD l 0 * ofK ((tableK stack.val).getD (l * len.val + x) 0) := by
  obtain ⟨m, hm⟩ := h8
  have hchunk : ∀ k : Std.Usize, k.val * 8 < len.val →
      ∃ arr, whir_lanes.lane_chunk stack weights len k = ok arr ∧
        ∀ j, j < 8 → (es arr.val).getD j 0 = ∑ l ∈ Finset.range lanes,
          eqs.getD l 0 * ofK ((tableK stack.val).getD (l * len.val + 8 * k.val + j) 0) :=
    fun k hk ↦ lane_chunk_spec stack weights eqs hW len k (by omega) lanes hst hlw
  obtain ⟨k0, hk0⟩ := Multilinear.usize_of_lt len 0 hlen
  obtain ⟨arr0, -, -⟩ := hchunk k0 (by omega)
  have : Nonempty (Array F192 8#usize) := ⟨arr0⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Array F192 8#usize, g = fun n ↦ Classical.epsilon fun arr ↦
      ∃ i : Std.Usize, i.val = n ∧ whir_lanes.lane_chunk stack weights len i = ok arr := ⟨_, rfl⟩
  have hgk : ∀ k : Std.Usize, k.val * 8 < len.val →
      whir_lanes.lane_chunk stack weights len k = ok (g k.val) := by
    intro k hk
    obtain ⟨arr, harr, -⟩ := hchunk k hk
    have := Classical.epsilon_spec (p := fun arr ↦
      ∃ i : Std.Usize, i.val = k.val ∧ whir_lanes.lane_chunk stack weights len i = ok arr)
      ⟨arr, k, rfl, harr⟩
    obtain ⟨i, hi, hrun⟩ := this
    obtain rfl : i = k := UScalar.eq_of_val_eq hi
    rw [hg]
    exact hrun
  obtain ⟨v, hv, hvl, hvv⟩ := PcsProofs.Ntt.collect_chunks_spec
    whir_lanes.LaneRounds.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF1928 len
    (stack, weights, len) g (by decide) hfit (fun i hi ↦ hgk i hi)
  refine ⟨v, hv, hvl, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := Multilinear.usize_of_lt len (x / 8) (by omega)
  have hkm : k.val * 8 < len.val := by omega
  obtain ⟨arr, harr, harrv⟩ := hchunk k hkm
  obtain rfl : arr = g k.val := RustM.ok_injective (harr.symm.trans (hgk k hkm))
  have h8v : (8#usize : Std.Usize).val = 8 := rfl
  have hentry := hvv x hx
  rw [h8v, ← hk] at hentry
  have hsum := harrv (x % 8) (Nat.mod_lt _ (by omega))
  have hpos : ∀ l, l * len.val + 8 * k.val + x % 8 = l * len.val + x := fun l ↦ by omega
  simp only [hpos] at hsum
  rw [tableE_es, ← hsum]
  simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, hentry]

end PcsProofs.Basis
