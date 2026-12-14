import VerifierProofs.Merkle

/-!
# The library models `Transcript::merkle` steps through

What the Rust library models under the extracted `merkle` compute, as specifications the `step`
tactic applies: `Vec` (a sequence in the models), slices, their iterator, `?`, and the conversions
of bytes.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Keccak256Proofs (bytes spec_of_exists)
open verifier

namespace VerifierProofs.Transcript.Opening

/-! ## `Vec` and the slice iterator -/

theorem vec_push_spec' {T : Type} (v : Slice T) (x : T) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ v' => v'.val = v.val ++ [x] ⦄ := by
  have hl : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine spec_of_exists ⟨Slice.from (v.val ++ [x]) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hl, ↓reduceDIte]
  exact Aeneas.Std.bind_ok _ _

theorem vec_len_spec' {T : Type} (v : Slice T) :
    alloc.vec.Vec.len v ⦃ n => n.val = v.val.length ⦄ :=
  spec_of_exists ⟨_, rfl, by simp⟩

theorem slice_len_spec {T : Type} (s : Slice T) :
    core.slice.Slice.len s ⦃ n => n.val = s.val.length ⦄ :=
  spec_of_exists ⟨_, rfl, by simp⟩

theorem with_capacity_spec (T : Type) (c : Std.Usize) :
    alloc.vec.Vec.with_capacity T c ⦃ v => v.val = [] ⦄ := by
  refine spec_of_exists ⟨Slice.new T, ?_, rfl⟩
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact Aeneas.Std.bind_ok _ _

theorem deref_spec' {T : Type} (v : Slice T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v ⦃ s => s.val = v.val ⦄ :=
  spec_of_exists ⟨_, rfl, rfl⟩

theorem vec_index_spec' {T : Type} (v : Slice T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T)
      v i ⦃ x => v.val[i.val]? = some x ⦄ := by
  have hlt : i < Slice.len v := by scalar_tac
  obtain ⟨x, hx⟩ : ∃ x, v.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem h⟩
  have hidx : Slice.index_usize v i = ok x := by
    unfold Slice.index_usize
    have : v[i]? = some x := hx
    rw [this]
  refine spec_of_exists ⟨x, ?_, hx⟩
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
    rust_primitives.sequence.seq_to_slice]
  erw [Aeneas.Std.bind_ok]
  simp only [hlt, ↓reduceIte, hidx, Aeneas.Std.bind_ok]

theorem from_elem_spec (x : field.K) (n : Std.Usize) :
    alloc.vec.from_elem field.K.Insts.CoreCloneClone x n ⦃ v => v.val = List.replicate n.val x ⦄ := by
  have hm : ∀ l : List field.K, List.mapM field.K.Insts.CoreCloneClone.clone l = ok l :=
    Keccak256Proofs.mapM_ok_id _ (fun _ => rfl)
  simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create, hm, RustM.match.ok]
  by_cases h0 : n.val = 0
  · simp only [h0, ↓reduceIte, List.replicate_zero]
    exact spec_of_exists ⟨Slice.new _, Aeneas.Std.bind_ok _ _, rfl⟩
  · have hl : (List.replicate (n.val - 1) x ++ [x]).length ≤ Usize.max := by
      simp; scalar_tac
    simp only [h0, ↓reduceIte, hl, ↓reduceDIte]
    refine spec_of_exists ⟨_, Aeneas.Std.bind_ok _ _, ?_⟩
    rw [Keccak256Proofs.slice_from_val, ← List.replicate_succ']
    congr 1
    omega

theorem into_iter_spec {T : Type} (s : Slice T) :
    core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s
      ⦃ it => it.val = s.val ⦄ := by
  refine spec_of_exists ⟨s, ?_, rfl⟩
  simp [core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]

/-- The slice iterator's next element, and what is left. -/
theorem iter_next_eq {T : Type} (it : core.slice.iter.Iter T) :
    ∃ r, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it = ok r ∧
      match it.val with
      | [] => r = (none, it)
      | x :: xs => r.1 = some x ∧ r.2.val = xs := by
  cases hit : it.val with
  | nil =>
    have h0 : Slice.len it = 0#usize := by
      rw [UScalar.eq_equiv]
      simp [hit]
    exact ⟨_, by simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      rust_primitives.sequence.seq_len, h0], rfl⟩
  | cons x xs =>
    have hne : ¬ (Slice.len it = 0#usize) := by
      intro h
      have : (Slice.len it).val = 0 := by rw [h]; rfl
      simp [hit] at this
    simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hit]
    exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

theorem vec_clone_spec' (v : Slice field.K) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone field.K.Insts.CoreCloneClone v ⦃ r => r = v ⦄ :=
  spec_of_exists ⟨v, Merkle.vec_clone _ (fun _ ↦ rfl) v, rfl⟩

/-! ### The same, on `Vec`s as the `step` tactic meets them -/

theorem vec_push_spec {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ v' => v'.val = v.val ++ [x] ⦄ := vec_push_spec' v x h

theorem vec_len_spec {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.len v ⦃ n => n.val = v.val.length ⦄ := vec_len_spec' v

theorem deref_spec {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v ⦃ s => s.val = v.val ⦄ := deref_spec' v

theorem vec_index_spec {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T)
      v i ⦃ x => v.val[i.val]? = some x ⦄ := vec_index_spec' v i h

theorem vec_clone_spec (v : alloc.vec.Vec field.K) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone field.K.Insts.CoreCloneClone v ⦃ r => r = v ⦄ :=
  vec_clone_spec' v

/-! ## Slices -/

theorem as_slice_spec {T : Type} {N : Std.Usize} (a : Array T N) :
    core.array.Array.as_slice a ⦃ s => s = a.to_slice ⦄ :=
  spec_of_exists ⟨_, rfl, rfl⟩

theorem slice_index_range_spec {α : Type} (s : Slice α) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ s.length) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α) s
      { start := b, «end» := e } ⦃ t => t.val = List.slice b.val e.val s.val ⦄ :=
  spec_of_exists (Keccak256Proofs.Hasher.slice_index_range s b e h he)

theorem try_from_spec (N : Std.Usize) (s : Slice Std.U8) (h : s.val.length = N.val) :
    core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from N
      core.U8.Insts.CoreMarkerCopy s ⦃ r => ∃ a, r = .Ok a ∧ a.val = s.val ⦄ :=
  spec_of_exists (by
    obtain ⟨a, h1, h2⟩ := Keccak256Proofs.Hasher.try_from_len N s h
    exact ⟨_, h1, a, rfl, h2⟩)

theorem unwrap_spec {α : Type} (r : core.result.Result α core.array.TryFromSliceError) (a : α)
    (h : r = .Ok a) :
    core.result.Result.unwrap core.array.TryFromSliceError.Insts.CoreFmtDebug r ⦃ x => x = a ⦄ := by
  subst h
  exact spec_of_exists ⟨a, rfl, rfl⟩

/-- `u64::from_le_bytes`: the statement's little-endian lane of the eight bytes. -/
theorem from_le_bytes_spec (a : Std.Array Std.U8 8#usize) :
    core.num.U64.from_le_bytes a ⦃ w => toK w = K.ofLane (littleEndianLane (bytes a.val) 0) ⦄ := by
  refine spec_of_exists ⟨_, rfl, ?_⟩
  unfold toK
  congr 1
  apply UInt64.toNat_inj.mp
  rw [Keccak256Proofs.Hasher.lane_toNat _ _ (by simp [bytes]), List.drop_zero,
    List.take_of_length_le (by simp [bytes])]
  exact Keccak256Proofs.Hasher.from_le_bytes_toNat a

/-! ## `?` -/

@[simp] theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

@[simp] theorem from_residual_err (T : Type) (e : VerifierError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket VerifierError) (.Err e) = ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, Aeneas.Std.bind_ok]

attribute [scoped step] vec_push_spec vec_len_spec slice_len_spec with_capacity_spec deref_spec
  vec_index_spec from_elem_spec vec_clone_spec into_iter_spec as_slice_spec slice_index_range_spec
  try_from_spec unwrap_spec from_le_bytes_spec

end VerifierProofs.Transcript.Opening
