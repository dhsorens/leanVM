import VerifierProofs.Defs
import Keccak256Proofs.Library
import Keccak256Proofs.Bind

/-!
# The library models `Scaled` calls

`usize` arithmetic and shifts that stay in range, indexing a `Vec`, `vec![x; n]` and the iterator
of an array, each as the value it returns.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open Keccak256Proofs (bind_of_eq mapM_ok_id)

namespace VerifierProofs.Field
open verifier

theorem usize_add (x y : Std.Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have hs : (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by step*
  exact WP.spec_imp_exists hs

theorem usize_mul (x y : Std.Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  have hs : (x * y) ⦃ z => z.val = x.val * y.val ⦄ := by step*
  exact WP.spec_imp_exists hs

theorem usize_sub (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have hs : (x - y) ⦃ z => z.val = x.val - y.val ⦄ := by step*
  exact WP.spec_imp_exists hs

theorem numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  show 32 ≤ System.Platform.numBits
  exact Keccak256Proofs.numBits_ge

/-- A left shift of a `usize` that stays below `2^32`. -/
theorem usize_shl (x s : Std.Usize) (h : x.val * 2 ^ s.val < 2 ^ 32) (hs : s.val < 32) :
    ∃ z, x <<< s = ok z ∧ z.val = x.val * 2 ^ s.val := by
  have hn := numBits_ge
  have hlt : s.val < UScalarTy.Usize.numBits := by omega
  refine ⟨⟨x.bv <<< s.val⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hlt, ↓reduceIte]
  · show (x.bv <<< s.val).toNat = x.bv.toNat * 2 ^ s.val
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hn))

theorem u64_shr_usize (x : Std.U64) (s : Std.Usize) (hs : s.val < 64) :
    ∃ z, x >>> s = ok z ∧ z.val = x.val / 2 ^ s.val := by
  have hlt : s.val < UScalarTy.U64.numBits := hs
  refine ⟨⟨x.bv >>> s.val⟩, ?_, ?_⟩
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hlt,
      ↓reduceIte]
  · show (x.bv >>> s.val).toNat = x.bv.toNat / 2 ^ s.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem cast_and (x : Std.U64) (m : Std.Usize) (hm : m.val = 63) :
    (UScalar.cast .Usize x &&& m).val = x.val % 64 := by
  have hn := numBits_ge
  rw [show (UScalar.cast .Usize x &&& m).val = (UScalar.cast .Usize x &&& m).bv.toNat from rfl,
    UScalar.bv_and, UScalar.cast_bv_eq, BitVec.toNat_and, BitVec.toNat_setWidth,
    show m.bv.toNat = 2 ^ 6 - 1 from hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 6 ≤ _))]
  rfl

theorem usize_or (x y : Std.Usize) (k : ℕ) (hx : 2 ^ k ∣ x.val) (hy : y.val < 2 ^ k) :
    (x ||| y).val = x.val + y.val := by
  obtain ⟨q, hq⟩ := hx
  show (x.bv ||| y.bv).toNat = x.bv.toNat + y.bv.toNat
  rw [BitVec.toNat_or, show x.bv.toNat = 2 ^ k * q from hq]
  exact (Nat.two_pow_add_eq_or_of_lt hy q).symm

theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    s.index_usize i = ok s.val[i.val] := by
  have hs : s.index_usize i ⦃ x => x = s.val[i.val] ⦄ := by
    step*
  obtain ⟨x, hx, rfl⟩ := WP.spec_imp_exists hs
  exact hx

/-- `v[i]`. -/
theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT α) v i = ok v.val[i.val] := by
  have hlt : i < Slice.len v := by scalar_tac
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.sequence.seq_to_slice, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index]
  erw [Aeneas.Std.bind_ok]
  simp only [Aeneas.Std.bind_ok, hlt, ↓reduceIte, slice_index v i h]

theorem slice_index_mut {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT α) s i = ok (s.val[i.val], s.set i) := by
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut, Slice.index_mut_usize, slice_index s i h]
  exact bind_of_eq rfl _

theorem slice_set_val {α : Type} (s : Slice α) (i : Std.Usize) (x : α) :
    (s.set i x).val = s.val.set i.val x := by
  simp

/-- `&mut v[i]`: the element, and writing it back. -/
theorem vec_index_mut {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    ∃ back, alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT α) v i = ok (v.val[i.val], back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  refine ⟨Slice.set (v : Slice α) i, ?_, fun x ↦ slice_set_val v i x⟩
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
  exact (bind_of_eq (rfl : rust_primitives.sequence.seq_to_slice_mut v = ok (v, fun s' ↦ s')) _).trans
    ((bind_of_eq (slice_index_mut v i h) _).trans rfl)

/-- `vec![x; n]` for a type whose `clone` returns its argument. -/
theorem vec_from_elem {α : Type} (inst : core.clone.Clone α) (hclone : ∀ y, inst.clone y = ok y)
    (x : α) (n : Std.Usize) :
    ∃ v, alloc.vec.from_elem inst x n = ok v ∧ v.val = List.replicate n.val x := by
  have hm : ∀ l : List α, List.mapM inst.clone l = ok l := mapM_ok_id _ hclone
  simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create]
  split_ifs with h0
  · exact ⟨Slice.new α, by erw [Aeneas.Std.bind_ok], by simp [h0]⟩
  · rw [hm, RustM.match.ok]
    have hn : List.replicate (n.val - 1) x ++ [x] = List.replicate n.val x := by
      rw [← List.replicate_succ', Nat.sub_add_cancel (by omega)]
    have hb : (List.replicate (n.val - 1) x ++ [x]).length ≤ Usize.max := by
      rw [hn, List.length_replicate]; scalar_tac
    simp only [dite_eq_left hb]
    exact ⟨Slice.from _ hb, by erw [Aeneas.Std.bind_ok], by simp [hn]⟩

/-- The iterator of an array gives its first element and keeps the rest. -/
theorem array_iter_next_cons {α : Type} (N : Std.Usize) (x : α) (l : List α)
    (it : core.array.iter.IntoIter α N) (h : it.val = x :: l) :
    ∃ it' : core.array.iter.IntoIter α N,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it = ok (some x, it') ∧
        it'.val = l := by
  have hl : l.length ≤ Usize.max := by
    have := it.property
    rw [h] at this
    simp at this
    scalar_tac
  refine ⟨Slice.from l hl, ?_, by simp⟩
  unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, h]
  rfl

theorem array_iter_next_nil {α : Type} (N : Std.Usize) (it : core.array.iter.IntoIter α N)
    (h : it.val = []) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it = ok (none, it) := by
  unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, h]

/-! ## Loops over a range -/

/-- A loop over `s..e` whose body, below the end, steps to the next index keeping `inv`, and at
the end returns `f` of its state: it returns `f` of a state satisfying `inv e`. -/
theorem range_loop_of {β γ : Type}
    (body : core.ops.range.Range Std.Usize × β →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × β) γ))
    (e : Std.Usize) (f : β → γ) (inv : ℕ → β → Prop)
    (hdone : ∀ (i : Std.Usize) acc, e.val ≤ i.val →
      body ({ start := i, «end» := e }, acc) = ok (.done (f acc)))
    (hstep : ∀ (i : Std.Usize) acc, i.val < e.val → inv i.val acc →
      ∃ (i' : Std.Usize) (acc' : β), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, acc) = ok (.cont ({ start := i', «end» := e }, acc')) ∧
        inv i'.val acc')
    (s : Std.Usize) (init : β) (hs : s.val ≤ e.val) (hinit : inv s.val init) :
    ∃ acc, loop body ({ start := s, «end» := e }, init) = ok (f acc) ∧ inv e.val acc := by
  suffices gen : ∀ (n : ℕ) (i : Std.Usize) acc, e.val - i.val = n → i.val ≤ e.val →
      inv i.val acc →
        ∃ acc', loop body ({ start := i, «end» := e }, acc) = ok (f acc') ∧ inv e.val acc' from
    gen _ s init rfl hs hinit
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hinv
    have hie : i.val = e.val := by omega
    refine ⟨acc, ?_, hie ▸ hinv⟩
    rw [loop.eq_def, hdone i acc (by omega), Aeneas.Std.bind_ok]
  | succ n ih =>
    intro i acc hn hle hinv
    obtain ⟨i', acc', hi', hbody, hinv'⟩ := hstep i acc (by omega) hinv
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
    exact ih i' acc' (by omega) (by omega) hinv'

/-! ## The constants -/

theorem WINDOW_val : field.WINDOW.val = 6 := by
  unfold field.WINDOW
  rfl

theorem windows_per_limb : ∃ r, field.WINDOWS_PER_LIMB = ok r ∧ r.val = 11 := by
  unfold field.WINDOWS_PER_LIMB core.num.Usize.div_ceil
  have hs : (do
      let d ← 64#usize / field.WINDOW
      let r ← 64#usize % field.WINDOW
      if r > 0#usize then d + 1#usize else ok d) ⦃ z => z.val = 11 ⦄ := by
    have := WINDOW_val
    step*
  exact WP.spec_imp_exists hs

end VerifierProofs.Field
