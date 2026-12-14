import VerifierProofs.Transcript.Defs

/-!
# The verifier's Merkle hashing

`crates/verifier/src/merkle.rs`, as extracted, against the statement's Merkle hashes
(`formal/Statement/Verifier/Transcript.lean`): `hash_pair` is the Keccak-256 of the two nodes'
bytes, as `climbLevels` hashes a pair, and `hash_leaf` is `merkleLeafDigestWith`, the Keccak-256 of
the leaf's words' bytes.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

namespace Merkle

/-- A slice's iterator gives its next element. -/
theorem iter_next_cons {T : Type} (s : core.slice.iter.Iter T) (x : T) (xs : List T)
    (hs : s.val = x :: xs) :
    ∃ s' : core.slice.iter.Iter T,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (some x, s') ∧
        s'.val = xs := by
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    simp [hs] at this
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hs]
  exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

/-- A slice's iterator, once every element is taken, gives none. -/
theorem iter_next_nil {T : Type} (s : core.slice.iter.Iter T) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, h0]

/-- The closure of `to_le_bytes`: byte `n` of the word. -/
theorem to_le_bytes_closure (word : Std.U64) (n : Std.Usize) (hn : n.val < 8) :
    ∃ x, core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut word n =
        ok (x, word) ∧ Keccak256Proofs.b8 x = (lane word >>> (8 * n.val).toUInt64).toUInt8 := by
  have h : core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut word n
      ⦃ r => r.2 = word ∧ Keccak256Proofs.b8 r.1 = (lane word >>> (8 * n.val).toUInt64).toUInt8 ⦄ := by
    unfold core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    step*
    have hiv : i.val = n.val := by
      rw [i_post]; simp [UScalar.cast_val_eq]; scalar_tac
    apply UInt8.toNat_inj.mp
    have h4 : i4.val = i3.val % 256 := by rw [i4_post]; simp [UScalar.cast_val_eq]
    have hb : (Keccak256Proofs.b8 i4).toNat = i4.val := rfl
    have hl : (lane word).toNat = word.val := rfl
    rw [hb, h4, i3_post, i2_post, i1_post, hiv]
    simp [hl, UInt64.toNat_shiftRight]
  obtain ⟨⟨x, w⟩, hx, rfl, hb⟩ := Keccak256Proofs.Permutation.exists_of_spec h
  exact ⟨x, hx, hb⟩

/-- `K::to_bytes`: the statement's `K.toBytes`, the word's eight bytes, little endian. -/
theorem to_bytes_eq (word : field.K) :
    ∃ a, field.K.to_bytes word = ok a ∧ bytes a.val = K.toBytes (toK word) := by
  obtain ⟨a, ha, hv⟩ := Keccak256Proofs.from_fn_pred 8#usize
    core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 word
    (fun i x ↦ Keccak256Proofs.b8 x = (lane word >>> (8 * i).toUInt64).toUInt8)
    (fun i hi ↦ to_le_bytes_closure word i hi)
  refine ⟨a, ha, List.ext_getElem (by simp [bytes, K.toBytes, wordBytes]) fun k h1 h2 ↦ ?_⟩
  have hk : k < 8 := by simpa [bytes] using h1
  have hl : k < a.val.length := by simpa [bytes] using h1
  have := hv k hk
  rw [getElem!_pos a.val k hl] at this
  simp only [bytes, List.getElem_map, this, K.toBytes, wordBytes, List.getElem_range]
  rfl

/-- `extend_from_slice` on bytes appends them. -/
theorem extend_from_slice_u8 (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.U8.Insts.CoreCloneClone v s = ok r ∧
      r.val = v.val ++ s.val := by
  have hm : List.mapM core.U8.Insts.CoreCloneClone.clone s.val = ok s.val :=
    Keccak256Proofs.mapM_ok_id _ (fun _ => rfl) _
  have hlen : (v.val ++ s.val).length ≤ Usize.max := by simpa using h
  refine ⟨Slice.from (v.val ++ s.val) hlen, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [alloc.vec.Vec.extend_from_slice, rust_primitives.sequence.seq_extend]
  split
  · rename_i cloned heq
    rw [hm, RustM.match.ok] at heq
    cases heq
    simp only [hlen, ↓reduceDIte]
    exact Aeneas.Std.bind_ok _ _
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq

/-- `keccak256With` over Keccak-f[1600], in `Id`, is `keccak256`. -/
theorem keccak256With_perm (data : List UInt8) :
    Id.run (keccak256With perm data) = keccak256 data := rfl

/-- **`hash_pair`**: the Keccak-256 of the left node's bytes then the right's, two nodes of 32
bytes each (the Rust panics on another length). -/
theorem hash_pair_spec (left right : Slice Std.U8) (hl : left.length = 32)
    (hr : right.length = 32) :
    ∃ d, merkle.hash_pair left right = ok d ∧
      toDigest d = keccak256 (bytes left.val ++ bytes right.val) := by
  obtain ⟨pair, hpair, hpv⟩ := Keccak256Proofs.array_repeat 64#usize core.U8.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u8
  obtain ⟨s, back, hs, hsv, hback⟩ := Keccak256Proofs.array_index_mut_range_to pair 32#usize
    (by decide)
  have hslen : s.length = left.length := by
    rw [hl]; show s.val.length = 32; rw [hsv, hpv]; simp
  have hc1 := Keccak256Proofs.copy_from_slice_u8 s left hslen
  obtain ⟨s2, back1, hs2, hs2v, hback1⟩ := Keccak256Proofs.array_index_mut_range_from (back left)
    32#usize (by decide)
  have hs2len : s2.length = right.length := by
    rw [hr]; show s2.val.length = 32; rw [hs2v]; simp
  have hc2 := Keccak256Proofs.copy_from_slice_u8 s2 right hs2len
  have hll : left.val.length = 32 := hl
  have hrl : right.val.length = 32 := hr
  have hfinal : (back1 right).val = left.val ++ right.val := by
    rw [hback1, hback, hpv]
    simp [List.setSlice!, hll, hrl, List.take_of_length_le]
  obtain ⟨d, hd, hdv⟩ := Hash.keccak_hash_eq (back1 right).to_slice
  refine ⟨d, ?_, by rw [hdv]; simp [hfinal]⟩
  unfold merkle.hash_pair
  refine (Keccak256Proofs.bind_of_eq hpair _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hs _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hc1 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hs2 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hc2 _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (v := (back1 right).to_slice) rfl _).trans hd

/-- `hash_pair` on two digests: the parent `climbLevels` computes. -/
theorem hash_pair_digests (left right : hash.Digest) :
    ∃ d, merkle.hash_pair left.to_slice right.to_slice = ok d ∧
      toDigest d = Id.run (keccak256With perm
        (digestBytes (toDigest left) ++ digestBytes (toDigest right))) := by
  obtain ⟨d, hd, hv⟩ := hash_pair_spec left.to_slice right.to_slice (by simp) (by simp)
  refine ⟨d, hd, ?_⟩
  rw [hv, keccak256With_perm, Hash.digestBytes_toDigest, Hash.digestBytes_toDigest]
  simp

/-- A new `Vec` is empty. -/
theorem vec_new (T : Type) : alloc.vec.Vec.new T = ok (Slice.new T) := by
  simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  rfl

/-- `iter` of a slice holds the slice. -/
theorem slice_iter {T : Type} (s : Slice T) : core.slice.Slice.iter s = ok s := by
  simp [core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]
  rfl

/-- A slice's iterator holds the slice. -/
theorem slice_into_iter {T : Type} (s : Slice T) :
    core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s = ok s := by
  simp [core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]
  rfl

/-- A `Vec` as a slice. -/
theorem vec_deref {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := by
  rfl

/-- One turn of `hash_leaf`'s loop on a word: its bytes appended. -/
theorem hash_leaf_body (iter iter' : core.slice.iter.Iter field.K) (word : field.K)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter =
      ok (some word, iter')) (acc : alloc.vec.Vec Std.U8) (h : acc.length + 8 ≤ Usize.max) :
    ∃ acc', merkle.hash_leaf_loop.body iter acc = ok (.cont (iter', acc')) ∧
      bytes acc'.val = bytes acc.val ++ K.toBytes (toK word) := by
  obtain ⟨a, ha, hav⟩ := to_bytes_eq word
  obtain ⟨acc', hacc', hv⟩ := extend_from_slice_u8 acc a.to_slice (by simpa using h)
  refine ⟨acc', ?_, by rw [hv, Keccak256Proofs.bytes_append, ← hav]; simp⟩
  unfold merkle.hash_leaf_loop.body
  refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
  refine (Keccak256Proofs.bind_of_eq ha _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (v := a.to_slice) rfl _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hacc' _).trans rfl

/-- `hash_leaf`'s loop: the bytes of the words still to come, appended. -/
theorem hash_leaf_loop_spec : ∀ (l : List field.K) (iter : core.slice.iter.Iter field.K)
    (acc : alloc.vec.Vec Std.U8), iter.val = l → acc.length + 8 * l.length ≤ Usize.max →
    ∃ acc', merkle.hash_leaf_loop iter acc = ok acc' ∧
      bytes acc'.val = bytes acc.val ++ (l.map toK).flatMap K.toBytes := by
  intro l
  induction l with
  | nil =>
    intro iter acc hl _
    refine ⟨acc, ?_, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show merkle.hash_leaf_loop.body iter acc = _
    unfold merkle.hash_leaf_loop.body
    exact (Keccak256Proofs.bind_of_eq (iter_next_nil iter hl) _).trans rfl
  | cons word l ih =>
    intro iter acc hl hlen
    obtain ⟨iter', hnext, hl'⟩ := iter_next_cons iter word l hl
    obtain ⟨acc1, hbody, hv1⟩ := hash_leaf_body iter iter' word hnext acc
      (by simp only [List.length_cons] at hlen; omega)
    have hlen1 : acc1.length = acc.length + 8 := by
      have := congrArg List.length hv1
      simpa [bytes, K.toBytes, wordBytes] using this
    obtain ⟨acc', hacc', hv⟩ := ih iter' acc1 hl'
      (by simp only [List.length_cons] at hlen; omega)
    refine ⟨acc', ?_, by rw [hv, hv1]; simp⟩
    exact (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) hbody).trans hacc'

/-- **`hash_leaf`** is the statement's `merkleLeafDigestWith`. The Rust panics where the leaf's
bytes do not fit a `usize`: the hypothesis. -/
theorem hash_leaf_spec (image : Slice field.K) (h : 8 * image.length ≤ Usize.max) :
    ∃ d, merkle.hash_leaf image = ok d ∧
      toDigest d = Id.run (merkleLeafDigestWith perm (image.val.map toK)) := by
  have hmul : 8#usize * image.len ⦃ r => r.val = 8 * image.length ⦄ := by step*
  obtain ⟨i1, hi1, -⟩ := Keccak256Proofs.Permutation.exists_of_spec hmul
  obtain ⟨acc, hacc, hv⟩ := hash_leaf_loop_spec image.val image (Slice.new Std.U8) rfl
    (by simpa using h)
  obtain ⟨d, hd, hdv⟩ := Hash.keccak_hash_eq acc
  refine ⟨d, ?_, ?_⟩
  · unfold merkle.hash_leaf
    refine (Keccak256Proofs.bind_of_eq (v := image.len) rfl _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hi1 _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (vec_new Std.U8) _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (slice_into_iter image) _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hacc _).trans ?_
    exact (Keccak256Proofs.bind_of_eq (vec_deref acc) _).trans hd
  · rw [hdv, hv]
    simp [bytes]
    rfl

/-! ## The derived `Clone` and `PartialEq` of `MerklePath` -/

/-- `push` on a `Vec` with room. -/
theorem seq_push_eq {T : Type} (v : rust_primitives.sequence.Seq T) (x : T)
    (h : v.length + 1 ≤ Usize.max) :
    ∃ r, rust_primitives.sequence.seq_push v x = ok r ∧ r.val = v.val ++ [x] := by
  have hlen : (v.val ++ [x]).length ≤ Usize.max := by simpa using h
  refine ⟨Slice.from (v.val ++ [x]) hlen, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [rust_primitives.sequence.seq_push, hlen, ↓reduceDIte]

/-- The loop of `Vec::clone`: the elements still to come, appended. -/
theorem vec_clone_loop {T : Type} (inst : core.clone.Clone T) (hclone : ∀ y, inst.clone y = ok y) :
    ∀ (l : List T) (iter : core.slice.iter.Iter T) (acc : rust_primitives.sequence.Seq T),
      iter.val = l → acc.length + l.length ≤ Usize.max →
      ∃ r, alloc.vec.Vec.Insts.CoreCloneClone.clone_loop inst iter acc = ok r ∧
        r.val = acc.val ++ l := by
  intro l
  induction l with
  | nil =>
    intro iter acc hl _
    refine ⟨acc, ?_, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    exact (Keccak256Proofs.bind_of_eq (iter_next_nil iter hl) _).trans rfl
  | cons x l ih =>
    intro iter acc hl hlen
    simp only [List.length_cons] at hlen
    obtain ⟨iter', hnext, hl'⟩ := iter_next_cons iter x l hl
    obtain ⟨acc1, hpush, hv1⟩ := seq_push_eq acc x (by omega)
    have hlen1 : acc1.length = acc.length + 1 := by
      show acc1.val.length = _; rw [hv1]; simp
    obtain ⟨r, hr, hv⟩ := ih iter' acc1 hl' (by omega)
    refine ⟨r, ?_, by rw [hv, hv1]; simp⟩
    refine (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) ?_).trans hr
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (hclone x) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hpush _).trans rfl

/-- **`Vec::clone`**, of elements whose `clone` returns them, returns the `Vec`. -/
theorem vec_clone {T : Type} (inst : core.clone.Clone T) (hclone : ∀ y, inst.clone y = ok y)
    (v : alloc.vec.Vec T) : alloc.vec.Vec.Insts.CoreCloneClone.clone inst v = ok v := by
  obtain ⟨r, hr, hv⟩ := vec_clone_loop inst hclone v.val v (Slice.new T) rfl
    (by have := v.property; simpa using this)
  have hrv : r = v := Slice.ext r v (hv.trans (by simp))
  subst hrv
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  refine (Keccak256Proofs.bind_of_eq (v := Slice.new T) rfl _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (vec_deref r) _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (slice_iter r) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hr _).trans rfl

/-- `MerklePath::clone` returns the path. -/
theorem path_clone_spec (p : merkle.MerklePath) :
    merkle.MerklePath.Insts.CoreCloneClone.clone p = ok p := by
  unfold merkle.MerklePath.Insts.CoreCloneClone.clone
  refine (Keccak256Proofs.bind_of_eq (v := p.leaf_index) rfl _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (vec_clone _ (fun _ ↦ rfl) p.leaf) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (vec_clone _
    (Keccak256Proofs.array_clone _ (fun _ ↦ rfl)) p.siblings) _).trans rfl

/-- An element of a slice. -/
theorem slice_index_usize {T : Type} [Inhabited T] (s : Slice T) (i : Std.Usize)
    (h : i.val < s.length) : Slice.index_usize s i = ok s.val[i.val]! := by
  have hs : Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by
    step*
    rw [x_post1, getElem!_pos s.val i.val x_post]
  obtain ⟨x, hx, rfl⟩ := Keccak256Proofs.Permutation.exists_of_spec hs
  exact hx

/-- An element of a `Vec`. -/
theorem vec_index {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i = ok v.val[i.val]! := by
  have hx := slice_index_usize v i h
  have hlt : i < Slice.len v := by scalar_tac
  have hget : core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get i v =
      ok (some v.val[i.val]!) := by
    unfold core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
    refine (Keccak256Proofs.bind_of_eq (v := Slice.len v) rfl _).trans ?_
    rw [ite_eq_left hlt]
    exact (Keccak256Proofs.bind_of_eq hx _).trans rfl
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  refine (Keccak256Proofs.bind_of_eq (vec_deref v) _).trans ?_
  unfold core.Slice.Insts.CoreOpsIndexIndex.index
  exact (Keccak256Proofs.bind_of_eq hget _).trans rfl

/-- One turn of the loop of `Vec::eq`. -/
theorem vec_eq_body {T : Type} [Inhabited T] (inst : core.cmp.PartialEq T T)
    (heq : ∀ x y, ∃ r, inst.eq x y = ok r ∧ (r = true ↔ x = y)) (a b : alloc.vec.Vec T)
    (i e : Std.Usize) (res : Bool) (he : e.val ≤ a.length) (heb : e.val ≤ b.length) :
    ∃ r, alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop.body inst a b
        { start := i, «end» := e } res = ok r ∧
      match r with
      | .cont (rg, res') => rg.«end» = e ∧ rg.start.val = i.val + 1 ∧ i.val < e.val ∧
          (res' = true ↔ res = true ∧ a.val[i.val]! = b.val[i.val]!)
      | .done r => e.val ≤ i.val ∧ r = res := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop.body
  by_cases hlt : i.val < e.val
  · obtain ⟨s, hs, hnext⟩ := Keccak256Proofs.range_next_lt i e hlt
    refine (?_ : ∃ r, _ ∧ _)
    cases res with
    | false =>
      refine ⟨.cont ({ start := s, «end» := e }, false), ?_, rfl, hs, hlt, by simp⟩
      exact (Keccak256Proofs.bind_of_eq hnext _).trans rfl
    | true =>
      obtain ⟨r, hr, hrv⟩ := heq a.val[i.val]! b.val[i.val]!
      refine ⟨.cont ({ start := s, «end» := e }, r), ?_, rfl, hs, hlt, by simpa using hrv⟩
      refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      show (if true = true then _ else _) = _
      rw [ite_eq_left rfl]
      refine (Keccak256Proofs.bind_of_eq (vec_index a i (by omega)) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (vec_index b i (by omega)) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
      cases r <;> rfl
  · refine ⟨.done res, ?_, by omega, rfl⟩
    exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.range_next_ge i e (by omega)) _).trans rfl

/-- **`Vec::eq`**, of elements whose `eq` is equality, is equality. -/
theorem vec_eq {T : Type} [Inhabited T] (inst : core.cmp.PartialEq T T)
    (heq : ∀ x y, ∃ r, inst.eq x y = ok r ∧ (r = true ↔ x = y)) (a b : alloc.vec.Vec T) :
    ∃ r, alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq inst a b = ok r ∧ (r = true ↔ a = b) := by
  have hla : alloc.vec.Vec.len a = ok (Slice.len a) := rfl
  have hlb : alloc.vec.Vec.len b = ok (Slice.len b) := rfl
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq
  by_cases hlen : Slice.len a = Slice.len b
  · have hlen' : a.val.length = b.val.length := by
      have := congrArg UScalar.val hlen
      simpa using this
    obtain ⟨r, hr, hrv⟩ := Keccak256Proofs.Permutation.loop_induct
      (fun x : core.ops.range.Range Std.Usize × Bool ↦
        alloc.vec.Vec.Insts.CoreCmpPartialEqVec.eq_loop.body inst a b x.1 x.2)
      (fun x ↦ x.1.«end» = Slice.len a ∧ x.1.start.val ≤ a.val.length ∧
        (x.2 = true ↔ ∀ k < x.1.start.val, a.val[k]! = b.val[k]!))
      (fun r ↦ r = true ↔ a = b) (fun x ↦ a.val.length - x.1.start.val)
      (by
        rintro ⟨⟨i, e⟩, res⟩ ⟨he, hi, hres⟩
        simp only at he hi hres
        subst he
        obtain ⟨r, hr, hpost⟩ := vec_eq_body inst heq a b i (Slice.len a) res (by simp)
          (by rw [hlen]; simp)
        refine ⟨r, hr, ?_⟩
        cases r with
        | cont x' =>
          obtain ⟨rg, res'⟩ := x'
          obtain ⟨he', hs, hlt, hr'⟩ := hpost
          have hlt' : i.val < a.val.length := by simpa using hlt
          refine ⟨⟨he', by show rg.start.val ≤ a.val.length; omega, ?_⟩, by
            show a.val.length - rg.start.val < a.val.length - i.val; omega⟩
          simp only
          rw [hr', hres, hs]
          refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ h k (by omega), h _ (by omega)⟩⟩
          by_cases hki : k = i.val
          · rw [hki, h2]
          · exact h1 k (by omega)
        | done y =>
          obtain ⟨hge, rfl⟩ := hpost
          have hge' : a.val.length ≤ i.val := by simpa using hge
          simp only
          rw [hres]
          refine ⟨fun h ↦ Slice.ext a b (List.ext_getElem hlen' fun k h1 h2 ↦ ?_),
            fun h k _ ↦ by rw [h]⟩
          have := h k (by omega)
          rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at this)
      ({ start := 0#usize, «end» := Slice.len a }, true) ⟨rfl, by simp, by simp⟩
    refine ⟨r, ?_, hrv⟩
    refine (Keccak256Proofs.bind_of_eq hla _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hlb _).trans ?_
    rw [ite_eq_left hlen]
    exact hr
  · refine ⟨false, ?_, by simp only [Bool.false_eq_true, false_iff]; rintro rfl; exact hlen rfl⟩
    refine (Keccak256Proofs.bind_of_eq hla _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hlb _).trans ?_
    rw [ite_eq_right hlen]

/-- `MerklePath::eq` is equality. -/
theorem path_eq_spec (a b : merkle.MerklePath) :
    ∃ r, merkle.MerklePath.Insts.CoreCmpPartialEqMerklePath.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  have hab : a = b ↔ a.leaf_index = b.leaf_index ∧ a.leaf = b.leaf ∧ a.siblings = b.siblings := by
    cases a; cases b; simp
  unfold merkle.MerklePath.Insts.CoreCmpPartialEqMerklePath.eq
  by_cases hi : a.leaf_index = b.leaf_index
  · rw [ite_eq_left hi]
    obtain ⟨r1, hr1, hv1⟩ := vec_eq field.K.Insts.CoreCmpPartialEqK
      (fun x y ↦ ⟨decide (x = y), rfl, by simp⟩) a.leaf b.leaf
    cases r1 with
    | false =>
      refine ⟨false, (Keccak256Proofs.bind_of_eq hr1 _).trans rfl, ?_⟩
      rw [hab]
      simp only [Bool.false_eq_true, false_iff] at hv1 ⊢
      exact fun h ↦ hv1 h.2.1
    | true =>
      obtain ⟨r2, hr2, hv2⟩ := vec_eq (core.Array.Insts.CoreCmpPartialEqArray 32#usize
        core.U8.Insts.CoreCmpPartialEqU8) (fun x y ↦ Hash.Digest.array_eq x y) a.siblings b.siblings
      refine ⟨r2, (Keccak256Proofs.bind_of_eq hr1 _).trans hr2, ?_⟩
      rw [hab, hv2]
      exact ⟨fun h ↦ ⟨hi, hv1.mp rfl, h⟩, fun h ↦ h.2.2⟩
  · rw [ite_eq_right hi]
    refine ⟨false, rfl, ?_⟩
    rw [hab]
    simp only [Bool.false_eq_true, false_iff]
    exact fun h ↦ hi h.1

end Merkle

end VerifierProofs
