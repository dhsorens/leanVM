import PcsProofs.Basis.Terms
import PcsProofs.Lanes
import PcsProofs.Ntt.Lib

/-!
# Eight elements at a time

What `basis.rs` does with an `F192x8`: load it from eight elements of a slice, store it back,
multiply and add. And its test that an element is not zero.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `expect` on an `Ok` is its value. -/
theorem expect_ok {T : Type} (a : T) (msg : Str) :
    core.result.Result.expect core.array.TryFromSliceError.Insts.CoreFmtDebug
      (core.result.Result.Ok a) msg = ok a := rfl

/-- `F192x8::load` on eight elements: the elements. -/
theorem load_eq (s : Slice F192) (h : s.length = 8) :
    ∃ a, stable_primitives.field.lanes.F192x8.load s = ok a ∧ a.val = s.val := by
  have h' : s.val.length = (8#usize : Std.Usize).val := h
  refine ⟨Std.Array.make 8#usize s.val h', ?_, by simp [Std.Array.make]⟩
  unfold stable_primitives.field.lanes.F192x8.load
  have ht : core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
      8#usize s = ok (core.result.Result.Ok (Std.Array.make 8#usize s.val h')) := by
    unfold core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
    exact dite_eq_left h'
  exact (Keccak256Proofs.bind_of_eq ht _).trans
    ((Keccak256Proofs.bind_of_eq (expect_ok _ _) _).trans rfl)

/-- `F192x8::store` on eight elements: the lane's. -/
theorem store_eq (a : stable_primitives.field.lanes.portable.F192x8) (d : Slice F192)
    (h : d.length = 8) :
    ∃ s, stable_primitives.field.lanes.F192x8.store a d = ok s ∧ s.val = a.val := by
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice a
  refine ⟨s, ?_, hsv⟩
  unfold stable_primitives.field.lanes.F192x8.store
  have hc := PcsProofs.Ntt.copy_from_slice stable_primitives.field.gf2_64x3.F192.Insts.CoreMarkerCopy
    (fun _ ↦ rfl) d s (by
      have : s.length = a.val.length := congrArg List.length hsv
      have := a.property
      scalar_tac)
  rust_run [(rfl : stable_primitives.field.lanes.portable.F192x8.to_array a = ok a), hs, hc]

/-- `F192x8`'s product is `E`'s, entry by entry. -/
theorem lane_mul (a b : stable_primitives.field.lanes.portable.F192x8) :
    ∃ c, stable_primitives.field.lanes.portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul a b =
        ok c ∧ es c.val = List.zipWith (· * ·) (es a.val) (es b.val) := by
  obtain ⟨u, c, hu, hc, hcv⟩ := Lanes.mul_reduce_spec a b
  refine ⟨c, ?_, hcv⟩
  unfold stable_primitives.field.lanes.portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul
  rust_run [hu, hc]

/-- `g != ZERO` tests the element it stands for. -/
theorem ne_zero (g : F192) :
    core.cmp.PartialEq.ne.default stable_primitives.field.gf2_64x3.F192.Insts.CoreCmpPartialEqF192
      g ⟨0#u64, 0#u64, 0#u64⟩ = ok (decide (toE g ≠ 0)) := by
  obtain ⟨g0, g1, g2⟩ := g
  have hz : toE ⟨g0, g1, g2⟩ = 0 ↔ g0 = 0#u64 ∧ g1 = 0#u64 ∧ g2 = 0#u64 := by
    constructor
    · intro h
      have hzero : toE ⟨0#u64, 0#u64, 0#u64⟩ = 0 := rfl
      have := Multilinear.toE_inj (h.trans hzero.symm)
      simpa using this
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [core.cmp.PartialEq.ne.default,
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCmpPartialEqF192.eq, ne_eq, hz]
  by_cases h0 : g0 = 0#u64 <;> by_cases h1 : g1 = 0#u64 <;> by_cases h2 : g2 = 0#u64 <;>
    simp [h0, h1, h2]

/-- `&mut v[b..e]` of a `Vec`, and the `Vec` with a run of that length written back. -/
theorem vec_range_mut {T : Type} (v : alloc.vec.Vec T) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ v.length) :
    ∃ (r : Slice T) (back : Slice T → alloc.vec.Vec T),
      alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v
        { start := b, «end» := e } = ok (r, back) ∧
      r.val = (v.val.drop b.val).take (e.val - b.val) ∧
      (∀ t : Slice T, (back t).length = v.length) ∧
      ∀ t : Slice T, t.length = e.val - b.val →
        (back t).val = v.val.take b.val ++ t.val ++ v.val.drop e.val := by
  obtain ⟨r, back, hrun, hr, hlen, hback⟩ := PcsProofs.Ntt.slice_range_mut (v : Slice T) b e h he
  refine ⟨r, back, ?_, hr, hlen, hback⟩
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
  exact (Keccak256Proofs.bind_of_eq
    (rfl : rust_primitives.sequence.seq_to_slice_mut v = ok (v, fun s' ↦ s')) _).trans
      ((Keccak256Proofs.bind_of_eq hrun _).trans rfl)

/-- An entry of three runs. -/
theorem getD_three (A B C : List E) (x : ℕ) :
    (A ++ B ++ C).getD x 0 = if x < A.length then A.getD x 0
      else if x < A.length + B.length then B.getD (x - A.length) 0
      else C.getD (x - A.length - B.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]

end PcsProofs.Basis
