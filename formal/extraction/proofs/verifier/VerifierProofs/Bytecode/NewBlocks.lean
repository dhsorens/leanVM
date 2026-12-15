import VerifierProofs.Bytecode.NewValid
import VerifierProofs.Bytecode.EvalLoops
import VerifierProofs.Transcript

/-!
# The blocks `Bytecode::new` builds

`blocks_of` (`crates/verifier/src/bytecode.rs`) cuts the words into blocks of `2^14` and, for each
block, `block_members` lists every distinct nonzero word with the positions where it occurs. What
`Bytecode::evaluate` and `wordsOf` need of a block is `Members`: each position of a nonzero word is
listed once, under its word.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Keccak256Proofs (bind_of_eq spec_of_exists)
open verifier

namespace VerifierProofs.Bytecode

attribute [local step] range_next_usize

/-! ## Library steps -/

@[local step] private theorem push_step {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) : alloc.vec.Vec.push v x ⦃ v' => v'.val = v.val ++ [x] ⦄ :=
  Transcript.Opening.vec_push_spec v x h

@[local step] private theorem len_step {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.len v ⦃ n => n.val = v.val.length ⦄ := Transcript.Opening.vec_len_spec v

@[local step] private theorem index_step {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T)
      v i ⦃ x => v.val[i.val]? = some x ⦄ := Transcript.Opening.vec_index_spec v i h

/-- A step that returns a value, then its continuation on the value. -/
theorem spec_bind_eq {α β : Type} {x : RustM α} {a : α} {f : α → RustM β} {P : β → Prop}
    (hx : x = ok a) (hf : f a ⦃ r => P r ⦄) : (x >>= f) ⦃ r => P r ⦄ := by
  subst hx
  simpa using hf

/-- `next` on a slice's iterator: nothing at the end, else the first item and the rest. -/
theorem iter_next_spec {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it ⦃ r =>
      (it.val = [] ∧ r = (none, it)) ∨
      ∃ x xs, it.val = x :: xs ∧ r.1 = some x ∧ r.2.val = xs ⦄ := by
  apply spec_of_exists
  cases h : it.val with
  | nil => exact ⟨_, Library.iter_next_nil it h, Or.inl ⟨rfl, rfl⟩⟩
  | cons x xs =>
    obtain ⟨s', hs', hv⟩ := Library.iter_next_cons it x xs h
    exact ⟨_, hs', Or.inr ⟨x, xs, rfl, rfl, hv⟩⟩

/-- `Vec::insert` on a vector with room. -/
theorem vec_insert_spec {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T)
    (hi : i.val ≤ v.val.length) (h : v.val.length + 1 ≤ Usize.max) :
    alloc.vec.Vec.insert v i x ⦃ r => r.val = v.val.take i.val ++ x :: v.val.drop i.val ⦄ :=
  spec_of_exists (Transcript.Distinct.vec_insert v i x hi h)

attribute [local step] vec_insert_spec

/-! ## `block_words` -/

/-- `block_words`' scan for a word's place stays within the words. -/
theorem block_words_scan (words : alloc.vec.Vec Std.U64) (word : Std.U64) (start : Std.Usize)
    (h : start.val ≤ words.val.length) :
    bytecode.block_words_loop0_loop0 words word start ⦃ r => r.val ≤ words.val.length ⦄ := by
  unfold bytecode.block_words_loop0_loop0
  apply loop.spec_decr_nat (fun a => words.val.length - a.val) (fun a => a.val ≤ words.val.length)
  · intro a ha
    unfold bytecode.block_words_loop0_loop0.body
    step*
  · exact h

attribute [local step] block_words_scan iter_next_spec

/-- **`block_words`** returns words among which is every nonzero word of the block, no more of
them than the block has. -/
theorem block_words_spec (block : Slice Std.U64) :
    bytecode.block_words block ⦃ words =>
      (∀ w ∈ block.val, w ≠ 0#u64 → w ∈ words.val) ∧ words.val.length ≤ block.val.length ⦄ := by
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new Std.U64
  have hrun : bytecode.block_words block =
      loop (fun p : core.slice.iter.Iter Std.U64 × alloc.vec.Vec Std.U64 ↦
        bytecode.block_words_loop0.body p.1 p.2) (block, v0) := by
    unfold bytecode.block_words bytecode.block_words_loop0
    exact (bind_of_eq hv0 _).trans ((bind_of_eq (Library.slice_into_iter block) _).trans rfl)
  rw [hrun]
  have hmax := block.property
  apply loop.spec_decr_nat
    (fun p : core.slice.iter.Iter Std.U64 × alloc.vec.Vec Std.U64 => p.1.val.length)
    (fun p => (∀ w ∈ block.val, w ≠ 0#u64 → w ∈ p.2.val ∨ w ∈ p.1.val) ∧
      p.2.val.length + p.1.val.length ≤ block.val.length)
  · rintro ⟨iter, words⟩ ⟨hmem, hlen⟩
    simp only at hmem hlen
    unfold bytecode.block_words_loop0.body
    step as ⟨r, it, hnext⟩
    rcases hnext with ⟨hnil, rfl, rfl⟩ | ⟨word, rest, hcons, rfl, hrest⟩
    · simp only [WP.spec_ok]
      exact ⟨fun w hw h0 ↦ (hmem w hw h0).resolve_right (by simp [hnil]), by omega⟩
    · simp only
      have hlen' : words.val.length + 1 + rest.length ≤ block.val.length := by
        rw [hcons] at hlen
        simpa [Nat.add_assoc, Nat.add_comm 1] using hlen
      have key : ∀ words1 : alloc.vec.Vec Std.U64,
          (∀ w, w ∈ words.val ∨ (w = word ∧ w ≠ 0#u64) → w ∈ words1.val) →
          words1.val.length ≤ words.val.length + 1 →
          (∀ w ∈ block.val, w ≠ 0#u64 → w ∈ words1.val ∨ w ∈ it.val) ∧
            words1.val.length + it.val.length ≤ block.val.length ∧
            it.val.length < iter.val.length := by
        intro words1 hsub hl
        refine ⟨fun w hw h0 ↦ ?_, by rw [hrest]; omega, by rw [hrest, hcons]; simp⟩
        rcases hmem w hw h0 with h | h
        · exact Or.inl (hsub w (Or.inl h))
        · rw [hcons, List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inl (hsub w (Or.inr ⟨rfl, h0⟩))
          · exact Or.inr (hrest ▸ h)
      split
      · rename_i hne
        have hne' : word ≠ 0#u64 := by simpa using hne
        step as ⟨place, hplace⟩
        step as ⟨i, hi⟩
        split
        · step as ⟨words1, hw1⟩
          exact key words1 (fun w h ↦ by rw [hw1, Transcript.Distinct.mem_insert]; tauto)
            (by rw [hw1]; simp; omega)
        · step as ⟨held, hheld⟩
          split
          · step as ⟨words1, hw1⟩
            exact key words1 (fun w h ↦ by rw [hw1, Transcript.Distinct.mem_insert]; tauto)
              (by rw [hw1]; simp; omega)
          · rename_i heq
            simp only [WP.spec_ok]
            refine key words (fun w h ↦ ?_) (by omega)
            rcases h with h | ⟨rfl, -⟩
            · exact h
            · have : held = w := by
                by_contra hc
                exact heq (by simpa using hc)
              exact this ▸ List.mem_of_getElem? hheld
      · rename_i hz
        simp only [WP.spec_ok]
        exact key words (fun w h ↦ h.elim id fun h ↦ absurd (h.1 ▸ h.2) (by simpa using hz))
          (by omega)
  · exact ⟨fun w hw _ ↦ Or.inr hw, by simp [hv0v]⟩

/-! ## The positions of each word -/

/-- The positions each vector of `block_members` lists. -/
def positionsOf (positions : List (alloc.vec.Vec Std.U16)) : List (List ℕ) :=
  positions.map fun v ↦ v.val.map (·.val)

/-- **What `block_members`' position lists hold once the block's first `k` positions are read**:
one list for each word; each of those positions whose word is not zero is in exactly one list;
and a list holds positions of its word alone. -/
structure Listed (block words : List Std.U64) (k : ℕ) (P : List (List ℕ)) : Prop where
  length : P.length = words.length
  perm : P.flatten.Perm ((List.range k).filter fun p ↦ block.getD p 0#u64 != 0#u64)
  word : ∀ (a : ℕ) (l : List ℕ), P[a]? = some l → ∀ p ∈ l, ∃ w, words[a]? = some w ∧ block[p]? = some w

/-- Before any position is read, every list is empty. -/
theorem Listed.init (block words : List Std.U64) (P : List (List ℕ))
    (hP : P = List.replicate words.length []) : Listed block words 0 P := by
  subst hP
  refine ⟨by simp, by simp, fun a l hl p hp ↦ ?_⟩
  rw [List.getElem?_replicate] at hl
  split at hl
  · cases hl
    cases hp
  · cases hl

/-- A position whose word is zero is listed nowhere. -/
theorem Listed.skip {block words : List Std.U64} {k : ℕ} {P : List (List ℕ)}
    (h : Listed block words k P) (hk : block[k]? = some 0#u64) : Listed block words (k + 1) P := by
  refine ⟨h.length, ?_, h.word⟩
  rw [List.range_succ, List.filter_append]
  have : ([k].filter fun p ↦ block.getD p 0#u64 != 0#u64) = [] := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [this, List.append_nil]
  exact h.perm

/-- One list of several grown by an item: the lists' items, and that one. -/
theorem flatten_set_perm (P : List (List ℕ)) (a : ℕ) (l : List ℕ) (hl : P[a]? = some l) (k : ℕ) :
    (P.set a (l ++ [k])).flatten.Perm (P.flatten ++ [k]) := by
  induction P generalizing a with
  | nil => simp at hl
  | cons x P ih =>
    cases a with
    | zero =>
      obtain rfl : x = l := by simpa using hl
      simp only [List.set_cons_zero, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left x List.perm_append_comm
    | succ a =>
      simp only [List.set_cons_succ, List.flatten_cons, List.append_assoc]
      exact (ih a (by simpa using hl)).append_left x

/-- A position whose word is not zero goes to the end of its word's list. -/
theorem Listed.push {block words : List Std.U64} {k : ℕ} {P : List (List ℕ)}
    (h : Listed block words k P) {w : Std.U64} (hk : block[k]? = some w) (hw : w ≠ 0#u64)
    {a : ℕ} (ha : words[a]? = some w) {l : List ℕ} (hl : P[a]? = some l) :
    Listed block words (k + 1) (P.set a (l ++ [k])) := by
  refine ⟨by rw [List.length_set]; exact h.length, ?_, fun b l' hl' p hp ↦ ?_⟩
  · rw [List.range_succ, List.filter_append]
    have hlast : ([k].filter fun p ↦ block.getD p 0#u64 != 0#u64) = [k] := by
      simp [List.getD_eq_getElem?_getD, hk, hw]
    rw [hlast]
    exact (flatten_set_perm P a l hl k).trans (h.perm.append_right [k])
  · rw [List.getElem?_set] at hl'
    split at hl'
    · rename_i hab
      subst hab
      split at hl'
      · obtain rfl : l ++ [k] = l' := by simpa using hl'
        rcases List.mem_append.mp hp with hp | hp
        · exact h.word a l hl p hp
        · obtain rfl : p = k := by simpa using hp
          exact ⟨w, ha, hk⟩
      · cases hl'
    · exact h.word b l' hl' p hp

/-! ## `block_members` -/

/-- `block_members`' search for a word of the block among the words finds it: the word is
there. -/
theorem block_members_find (block : Slice Std.U64) (words : alloc.vec.Vec Std.U64)
    (position start : Std.Usize) (target : Std.U64) (hpos : block.val[position.val]? = some target)
    (h : ∃ j, start.val ≤ j ∧ words.val[j]? = some target) :
    bytecode.block_members_loop0_loop0 block words position start ⦃ r =>
      words.val[r.val]? = some target ⦄ := by
  unfold bytecode.block_members_loop0_loop0
  apply loop.spec_decr_nat (fun a => words.val.length - a.val)
    (fun a => ∃ j, a.val ≤ j ∧ words.val[j]? = some target)
  · rintro a ⟨j, haj, hj⟩
    unfold bytecode.block_members_loop0_loop0.body
    have hjlt : j < words.val.length := (List.getElem?_eq_some_iff.mp hj).1
    have hplt : position.val < block.length := (List.getElem?_eq_some_iff.mp hpos).1
    step as ⟨held, hheld⟩
    step as ⟨read, hread, hreadv⟩
    have hread' : read = target := by
      rw [List.getElem?_eq_getElem hplt] at hpos
      exact hreadv.trans (Option.some.inj hpos)
    subst hread'
    have hmax := words.property
    split
    · rename_i hne
      have hja : j ≠ a.val := by
        rintro rfl
        rw [hj] at hheld
        simp [Option.some.inj hheld] at hne
      step as ⟨next, hnext⟩
      exact ⟨⟨j, by omega, hj⟩, by omega⟩
    · rename_i heq
      simp only [WP.spec_ok]
      have : held = read := by
        by_contra hc
        exact heq (by simpa using hc)
      rw [hheld, this]
  · exact h

@[local step] private theorem index_mut_step {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i ⦃ r =>
      v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y ⦄ := by
  obtain ⟨x, back, hr, hx, hback⟩ := Library.vec_index_mut v i h
  exact spec_of_exists ⟨_, hr, hx, hback⟩

/-- `block_members`' first loop: every position of the block is read, and listed under its word
unless its word is zero. A position is cast to a `u16`, which the block's length fits. -/
theorem block_members_positions (block : Slice Std.U64) (words : alloc.vec.Vec Std.U64)
    (positions : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (last : Std.Usize)
    (hbl : last.val = block.val.length)
    (hwords : ∀ w ∈ block.val, w ≠ 0#u64 → w ∈ words.val) (h16 : block.val.length ≤ 2 ^ 16)
    (hinit : Listed block.val words.val 0 (positionsOf positions.val)) :
    bytecode.block_members_loop0 { start := 0#usize, «end» := last } block words positions
      ⦃ r => Listed block.val words.val block.val.length (positionsOf r.val) ⦄ := by
  unfold bytecode.block_members_loop0
  have hmax := block.property
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × alloc.vec.Vec (alloc.vec.Vec Std.U16) =>
      p.1.«end».val - p.1.start.val)
    (fun p => p.1.«end» = last ∧ p.1.start.val ≤ block.val.length ∧
      Listed block.val words.val p.1.start.val (positionsOf p.2.val))
  · rintro ⟨⟨i, en⟩, positions⟩ ⟨hen, hi, hinv⟩
    simp only at hen hi hinv
    obtain rfl : last = en := hen.symm
    unfold bytecode.block_members_loop0.body
    step as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      have hlt' : i.val < block.val.length := by omega
      step as ⟨word, hword, hwordv⟩
      have hget : block.val[i.val]? = some word := by
        rw [List.getElem?_eq_getElem hlt', hwordv]
      split
      · rename_i hne
        have hne' : word ≠ 0#u64 := by simpa using hne
        obtain ⟨j, hj⟩ := List.getElem?_of_mem (hwords word (List.mem_of_getElem? hget) hne')
        step with block_members_find block words i 0#usize word hget ⟨j, by simp, hj⟩
          as ⟨place, hplace⟩
        have hP : (positionsOf positions.val).length = positions.val.length := by
          simp [positionsOf]
        have hplt : place.val < positions.val.length := by
          rw [← hP, hinv.length]
          exact (List.getElem?_eq_some_iff.mp hplace).1
        step as ⟨v, back, hv, hback⟩
        have hl : (positionsOf positions.val)[place.val]? = some (v.val.map (·.val)) := by
          simp [positionsOf, hv]
        have hvlen : v.val.length ≤ i.val := by
          have h1 := (List.sublist_flatten_of_mem (List.mem_of_getElem? hl)).length_le
          have h2 := hinv.perm.length_eq
          have h3 := List.length_filter_le (fun p ↦ block.val.getD p 0#u64 != 0#u64)
            (List.range i.val)
          rw [List.length_map] at h1
          rw [List.length_range] at h3
          omega
        step as ⟨c, hc⟩
        step as ⟨v1, hv1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hcv : c.val = i.val := by
          rw [hc, UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
        have := hinv.push hget hne' hplace hl
        rw [hs]
        simpa [positionsOf, hback, hv1, List.map_set, hcv] using this
      · rename_i hz
        simp only [WP.spec_ok]
        have : word = 0#u64 := by
          by_contra hc
          exact hz (by simpa using hc)
        exact ⟨trivial, by omega, hs ▸ hinv.skip (this ▸ hget), by omega⟩
    · simp only [WP.spec_ok]
      have : i.val = block.val.length := by omega
      exact this ▸ hinv
  · exact ⟨rfl, by simp, hinit⟩

/-- `block_members`' search for a word's place in the order stays within the order. Each index
of the order, and the word's, is among the position lists the Rust indexes. -/
theorem block_members_place (positions : alloc.vec.Vec (alloc.vec.Vec Std.U16))
    (order : alloc.vec.Vec Std.Usize) (index start : Std.Usize)
    (hstart : start.val ≤ order.val.length)
    (horder : ∀ o ∈ order.val, o.val < positions.val.length)
    (hindex : index.val < positions.val.length) :
    bytecode.block_members_loop1_loop0 positions order index start ⦃ r =>
      r.val ≤ order.val.length ⦄ := by
  unfold bytecode.block_members_loop1_loop0
  apply loop.spec_decr_nat (fun a => a.val) (fun a => a.val ≤ order.val.length)
  · intro place hplace
    unfold bytecode.block_members_loop1_loop0.body
    split
    · rename_i hpos
      have hpos' : 0 < place.val := by simpa using hpos
      step as ⟨before, hbefore⟩
      step as ⟨held, hheld⟩
      have := horder held (List.mem_of_getElem? hheld)
      step*
    · simp only [WP.spec_ok]
      exact hplace
  · exact hstart

/-- `block_members`' second loop: the order is the words' indices, each once. -/
theorem block_members_order (positions : alloc.vec.Vec (alloc.vec.Vec Std.U16))
    (order : alloc.vec.Vec Std.Usize) (n : Std.Usize) (hn : n.val ≤ positions.val.length)
    (horder : order.val = []) :
    bytecode.block_members_loop1 { start := 0#usize, «end» := n } positions order ⦃ r =>
      (r.val.map (·.val)).Perm (List.range n.val) ⦄ := by
  unfold bytecode.block_members_loop1
  have hmax := positions.property
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × alloc.vec.Vec Std.Usize =>
      p.1.«end».val - p.1.start.val)
    (fun p => p.1.«end» = n ∧ p.1.start.val ≤ n.val ∧
      (p.2.val.map (·.val)).Perm (List.range p.1.start.val))
  · rintro ⟨⟨i, en⟩, order⟩ ⟨hen, hi, hinv⟩
    simp only at hen hi hinv
    obtain rfl : n = en := hen.symm
    unfold bytecode.block_members_loop1.body
    step as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      have hlen : order.val.length = i.val := by
        simpa using hinv.length_eq
      have hmem : ∀ o ∈ order.val, o.val < positions.val.length := by
        intro o ho
        have : o.val ∈ List.range i.val := hinv.subset (List.mem_map_of_mem ho)
        rw [List.mem_range] at this
        omega
      step as ⟨last, hlast⟩
      step with block_members_place positions order i last (by omega) hmem (by omega)
        as ⟨place, hplace⟩
      step as ⟨order1, horder1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, List.range_succ, horder1, List.map_append, List.map_cons]
      refine List.perm_middle.trans ((List.Perm.cons _ ?_).trans
        (List.perm_append_singleton _ _).symm)
      rw [← List.map_append, List.take_append_drop]
      exact hinv
    · simp only [WP.spec_ok]
      have : i.val = n.val := by omega
      exact this ▸ hinv
  · exact ⟨rfl, by simp, by simp [horder]⟩

/-- The member `block_members` builds from an index of the order: its word and its positions. -/
def memberAt (words : List Std.U64) (positions : List (alloc.vec.Vec Std.U16)) (j : Std.Usize) :
    field.K × alloc.vec.Vec Std.U16 :=
  (words[j.val]?.getD 0#u64, positions[j.val]?.getD (Slice.new Std.U16))

@[local step] private theorem clone_step (v : alloc.vec.Vec Std.U16) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone core.U16.Insts.CoreCloneClone v ⦃ r => r = v ⦄ :=
  spec_of_exists ⟨v, Merkle.vec_clone _ (fun _ ↦ rfl) v, rfl⟩

/-- `block_members`' third loop: the members, in the order. -/
theorem block_members_collect (words : alloc.vec.Vec Std.U64)
    (positions : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (order : alloc.vec.Vec Std.Usize)
    (members : alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16)) (n : Std.Usize)
    (hn : n.val = order.val.length)
    (horder : ∀ o ∈ order.val, o.val < words.val.length ∧ o.val < positions.val.length)
    (hmembers : members.val = []) :
    bytecode.block_members_loop2 { start := 0#usize, «end» := n } words positions order members
      ⦃ r => r.val = order.val.map (memberAt words.val positions.val) ⦄ := by
  unfold bytecode.block_members_loop2
  have hmax := order.property
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16) =>
      p.1.«end».val - p.1.start.val)
    (fun p => p.1.«end» = n ∧ p.1.start.val ≤ n.val ∧
      p.2.val = (order.val.take p.1.start.val).map (memberAt words.val positions.val))
  · rintro ⟨⟨i, en⟩, members⟩ ⟨hen, hi, hinv⟩
    simp only at hen hi hinv
    obtain rfl : n = en := hen.symm
    unfold bytecode.block_members_loop2.body
    step as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      step as ⟨j, hj⟩
      obtain ⟨hjw, hjp⟩ := horder j (List.mem_of_getElem? hj)
      step as ⟨word, hword⟩
      step as ⟨at_, hat⟩
      step as ⟨cloned, hcloned⟩
      have hlen : members.val.length ≤ i.val := by
        rw [hinv, List.length_map, List.length_take]
        omega
      step as ⟨members1, hmembers1⟩
      refine ⟨by omega, ?_, by omega⟩
      have hmember : memberAt words.val positions.val j = (word, at_) := by
        unfold memberAt
        rw [hword, hat]
        rfl
      rw [hmembers1, hinv, hs, List.take_add_one, hj, List.map_append, hcloned]
      simp [hmember]
    · simp only [WP.spec_ok]
      rw [hinv, List.take_of_length_le (by omega)]
  · exact ⟨rfl, by simp, by simp [hmembers]⟩

/-- **What a block's members are**: the positions they list are the positions of the block's
nonzero words, each once, and a member lists positions of its word alone. -/
def Members (block : List Std.U64) (members : List (field.K × alloc.vec.Vec Std.U16)) : Prop :=
  (members.flatMap entryPositions).Perm
      ((List.range block.length).filter fun p ↦ block.getD p 0#u64 != 0#u64) ∧
    ∀ entry ∈ members, ∀ p ∈ entryPositions entry, block[p]? = some entry.1

/-- The members built in the order, from position lists that hold the whole block. -/
theorem members_of_listed {block words : List Std.U64}
    {positions : List (alloc.vec.Vec Std.U16)} {order : List Std.Usize}
    (h : Listed block words block.length (positionsOf positions))
    (horder : (order.map (·.val)).Perm (List.range words.length)) :
    Members block (order.map (memberAt words positions)) := by
  have hentry : ∀ j : Std.Usize, entryPositions (memberAt words positions j) =
      (positionsOf positions).getD j.val [] := by
    intro j
    simp only [entryPositions, memberAt, positionsOf, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases positions[j.val]? <;> rfl
  constructor
  · refine List.Perm.trans ?_ h.perm
    have hflat : (positionsOf positions).flatten =
        (List.range words.length).flatMap fun j ↦ (positionsOf positions).getD j [] := by
      rw [← h.length, List.flatMap_def]
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rw [hflat, List.flatMap_map]
    simp only [hentry]
    have := List.Perm.flatMap_right (fun j ↦ (positionsOf positions).getD j []) horder
    rwa [List.flatMap_map] at this
  · intro entry hentry' p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hentry'
    have hjlt : j.val < words.length := by
      have := horder.subset (List.mem_map_of_mem hj)
      simpa using this
    rw [hentry, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [h.length]; exact hjlt)] at hp
    obtain ⟨w, hw, hb⟩ := h.word j.val _ (List.getElem?_eq_getElem (by rw [h.length]; exact hjlt))
      p hp
    rw [hb]
    simp [memberAt, hw]

/-- **`block_members`** returns the members of the block. A position is cast to a `u16`, which
the block's length fits. -/
theorem block_members_spec (block : Slice Std.U64) (h16 : block.val.length ≤ 2 ^ 16) :
    bytecode.block_members block ⦃ members => Members block.val members.val ⦄ := by
  unfold bytecode.block_members
  step with block_words_spec block as ⟨words, hwords, hwordsl⟩
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new Std.U16
  obtain ⟨positions, hpositions, hpositionsv⟩ := Library.from_elem
    (alloc.vec.Vec.Insts.CoreCloneClone core.U16.Insts.CoreCloneClone)
    (Merkle.vec_clone _ fun _ ↦ rfl) v0 (Slice.len words)
  obtain ⟨o0, ho0, ho0v⟩ := Loops.vec_new Std.Usize
  rw [hv0]
  simp only [Aeneas.Std.bind_ok, Library.vec_len]
  refine spec_bind_eq hpositions ?_
  simp only [Library.slice_len, Aeneas.Std.bind_ok]
  have hinit : Listed block.val words.val 0 (positionsOf positions.val) :=
    Listed.init _ _ _ (by simp [positionsOf, hpositionsv, hv0v])
  step with block_members_positions block words positions block.len (by simp) hwords h16 hinit
    as ⟨positions1, hlisted⟩
  have hlen1 : positions1.val.length = words.val.length := by
    simpa [positionsOf] using hlisted.length
  rw [ho0]
  simp only [Aeneas.Std.bind_ok]
  step with block_members_order positions1 o0 (Slice.len words) (by simp [hlen1]) ho0v
    as ⟨order, horder⟩
  have horder' : (order.val.map (·.val)).Perm (List.range words.val.length) := by
    simpa using horder
  have hmem : ∀ o ∈ order.val, o.val < words.val.length := by
    intro o ho
    simpa using horder'.subset (List.mem_map_of_mem ho)
  step with Transcript.Opening.with_capacity_spec as ⟨members0, hmembers0⟩
  step with block_members_collect words positions1 order members0 (Slice.len order)
    (by simp) (fun o ho ↦ ⟨hmem o ho, hlen1 ▸ hmem o ho⟩) hmembers0 as ⟨members, hmembers⟩
  rw [hmembers]
  exact members_of_listed hlisted horder'

/-! ## What a block's members give -/

/-- No position is listed twice. -/
theorem Members.nodup {block : List Std.U64} {members : List (field.K × alloc.vec.Vec Std.U16)}
    (h : Members block members) : (members.flatMap entryPositions).Nodup :=
  h.1.nodup_iff.mpr (List.nodup_range.filter _)

/-- A listed position is within the block. -/
theorem Members.lt {block : List Std.U64} {members : List (field.K × alloc.vec.Vec Std.U16)}
    (h : Members block members) {entry : field.K × alloc.vec.Vec Std.U16} (hentry : entry ∈ members)
    {p : ℕ} (hp : p ∈ entryPositions entry) : p < block.length :=
  (List.getElem?_eq_some_iff.mp (h.2 entry hentry p hp)).1

/-- The zero word stands for the statement's zero. -/
theorem toK_zero : toK 0#u64 = 0 := by
  rw [← K.ZERO_spec]
  unfold verifier.field.K.ZERO
  rfl

/-- The word the members hold at a position of the block is the block's. -/
theorem Members.blockWord {block : List Std.U64}
    {members : List (field.K × alloc.vec.Vec Std.U16)} (h : Members block members) {p : ℕ}
    (hp : p < block.length) : blockWord members p = toK (block.getD p 0#u64) := by
  unfold VerifierProofs.blockWord
  cases hfind : members.find? fun entry ↦ decide (p ∈ entryPositions entry) with
  | some entry =>
    have hmem : p ∈ entryPositions entry := by simpa using List.find?_some hfind
    have := h.2 entry (List.mem_of_find?_eq_some hfind) p hmem
    simp [List.getD_eq_getElem?_getD, this]
  | none =>
    have hnot : p ∉ members.flatMap entryPositions := by
      rw [List.find?_eq_none] at hfind
      intro hin
      obtain ⟨entry, hentry, hpe⟩ := List.mem_flatMap.mp hin
      exact hfind entry hentry (by simpa using hpe)
    have hzero : block.getD p 0#u64 = 0#u64 := by
      by_contra hne
      exact hnot (h.1.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simpa using hne⟩))
    rw [hzero, toK_zero]
    rfl

/-! ## `blocks_of` -/

/-- **What `blocks_of` builds**: block `j` holds the members of the words from `2^14 * j`, up to
`2^14` of them. -/
def Cut (words : List Std.U64) (blocks : List (alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16))) :
    Prop :=
  ∀ (j : ℕ) block, blocks[j]? = some block →
    Members ((words.drop (2 ^ blockLog * j)).take (2 ^ blockLog)) block.val

/-- **`blocks_of`** cuts all the words into blocks. The Rust adds a block's length to its start
before it cuts at the words' end: the sum fits a `usize`. -/
theorem blocks_of_spec (words : Slice Std.U64) (hfit : words.val.length + 2 ^ 14 ≤ Usize.max) :
    bytecode.blocks_of words ⦃ blocks =>
      words.val.length ≤ 2 ^ blockLog * blocks.val.length ∧ Cut words.val blocks.val ⦄ := by
  obtain ⟨b0, hb0, hb0v⟩ := Loops.vec_new (alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16))
  unfold bytecode.blocks_of bytecode.blocks_of_loop
  rw [hb0]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨size, hsize, hsizev⟩ := Library.usize_shl_one bytecode.BLOCK_LOG (by
    rw [BLOCK_LOG_val]
    simp only [blockLog]
    omega)
  rw [BLOCK_LOG_val] at hsizev
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16)) × Std.Usize =>
      words.val.length - p.2.val)
    (fun p => p.2.val = min (2 ^ blockLog * p.1.val.length) words.val.length ∧
      Cut words.val p.1.val)
  · rintro ⟨blocks, start⟩ ⟨hstart, hcut⟩
    simp only at hstart hcut
    unfold bytecode.blocks_of_loop.body
    rw [Library.slice_len, hsize]
    simp only [Aeneas.Std.bind_ok]
    have hlen : words.len.val = words.val.length := by simp
    have hpow : (2 : ℕ) ^ blockLog = 16384 := by decide
    rw [hpow] at hstart hsizev
    split
    · rename_i hlt
      have hlt' : start.val < words.val.length := by
        have : start.val < words.len.val := by simpa using hlt
        omega
      have hstart' : start.val = 16384 * blocks.val.length := by omega
      step as ⟨next, hnext⟩
      rw [Keccak256Proofs.Hasher.usize_min]
      simp only [Aeneas.Std.bind_ok]
      generalize hlast : (if next.val ≤ words.len.val then next else words.len) = last
      have hlastv : last.val = min (start.val + 16384) words.val.length := by
        rw [← hlast]
        split <;> omega
      step with Transcript.Opening.slice_index_range_spec words start last (by omega)
        (by show last.val ≤ words.val.length; omega) as ⟨block, hblock⟩
      have hblock' : block.val = (words.val.drop (2 ^ blockLog * blocks.val.length)).take
          (2 ^ blockLog) := by
        rw [hblock, hpow, List.slice, ← hstart', List.take_drop, List.take_drop]
        congr 1
        rw [hlastv]
        apply List.take_eq_take_iff.mpr
        omega
      have hblockl : block.val.length ≤ 2 ^ 16 := by
        rw [hblock', hpow, List.length_take]
        omega
      step with block_members_spec block hblockl as ⟨members, hmembers⟩
      have hmax := words.property
      step as ⟨blocks1, hblocks1⟩
      refine ⟨?_, ?_, by omega⟩
      · rw [hblocks1, List.length_append, hpow, List.length_singleton]
        omega
      · intro j blk hj
        rw [hblocks1, List.getElem?_append] at hj
        split at hj
        · exact hcut j blk hj
        · rename_i hge
          have hj0 : j = blocks.val.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simp only [List.length_singleton] at this
            omega
          obtain rfl : members = blk := by simpa [hj0] using hj
          rw [hj0, ← hblock']
          exact hmembers
    · rename_i hge
      simp only [WP.spec_ok]
      have : words.val.length ≤ start.val := by
        have : ¬ start.val < words.len.val := by simpa using hge
        omega
      exact ⟨by rw [hpow]; omega, hcut⟩
  · exact ⟨by simp [hb0v], fun j block hj ↦ by simp [hb0v] at hj⟩

/-- **A `Bytecode` whose blocks are cut from the words stands for them**, with what `Bytecode.WF`
asks of its blocks. -/
theorem wordsOf_of_cut (b : bytecode.Bytecode) (words : List Std.U64)
    (hlen : b.len.val = words.length)
    (hcover : words.length ≤ 2 ^ blockLog * b.blocks.val.length) (hcut : Cut words b.blocks.val) :
    wordsOf b = words.map toK ∧
      (∀ block ∈ b.blocks.val, (block.val.flatMap entryPositions).Nodup) ∧
      ∀ (j : ℕ) block, b.blocks.val[j]? = some block → ∀ entry ∈ block.val,
        ∀ i ∈ entryPositions entry, i < 2 ^ blockLog ∧ 2 ^ blockLog * j + i < b.len.val := by
  refine ⟨?_, fun block hblock ↦ ?_, fun j block hj entry hentry i hi ↦ ?_⟩
  · refine List.ext_getElem (by simp [hlen]) fun p h1 h2 ↦ ?_
    have hp : p < words.length := by simpa using h2
    have hj : p / 2 ^ blockLog < b.blocks.val.length :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le hp hcover)
    have hsplit := Nat.div_add_mod p (2 ^ blockLog)
    have hmod : p % 2 ^ blockLog < 2 ^ blockLog := Nat.mod_lt _ (by positivity)
    have hget : ((words.drop (2 ^ blockLog * (p / 2 ^ blockLog))).take (2 ^ blockLog))[
        p % 2 ^ blockLog]? = some words[p] := by
      rw [List.getElem?_take_of_lt hmod, List.getElem?_drop, hsplit, List.getElem?_eq_getElem hp]
    have hword := (hcut _ _ (List.getElem?_eq_getElem hj)).blockWord
      (List.getElem?_eq_some_iff.mp hget).1
    simp only [wordsOf, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, hword, List.getD_eq_getElem?_getD, hget]
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hblock
    exact (hcut j block hj).nodup
  · have hlt := (hcut j block hj).lt hentry hi
    rw [List.length_take, List.length_drop] at hlt
    omega

end VerifierProofs.Bytecode
