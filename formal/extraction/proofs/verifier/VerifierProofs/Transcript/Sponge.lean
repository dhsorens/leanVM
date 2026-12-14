import VerifierProofs.Transcript.Defs

/-!
# The duplex sponge

`Sponge`'s functions of `crates/verifier/src/transcript.rs`, as extracted, against the statement's
duplex sponge (`formal/Statement/Verifier/Transcript.lean`), over Keccak-f[1600].
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (sumE sumcheckRoundPoly polyEval)
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

namespace Transcript.Duplex

/-! ## The library models, on lanes -/

/-- `copy_from_slice` on lanes of equal lengths gives the source. -/
theorem copy_from_slice_u64 (d s : Slice Std.U64) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice core.U64.Insts.CoreMarkerCopy d s = ok s := by
  have hm : List.mapM core.U64.Insts.CoreCloneClone.clone s.val = ok s.val :=
    Keccak256Proofs.mapM_ok_id _ (fun _ => rfl) _
  simp only [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice, h,
    ite_true]
  split
  · rename_i cloned heq
    rw [hm, RustM.match.ok] at heq
    cases heq
    exact congrArg ok (Slice.ext _ _ (Slice.from_val _ _))
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq


theorem fill_body_step (s : Slice Std.U64) (v : Std.U64) (i e : Std.Usize) (hi : i.val < e.val)
    (he : e.val ≤ s.length) :
    ∃ (i' : Std.Usize) (s' : Slice Std.U64), i'.val = i.val + 1 ∧
      core.slice.Slice.fill_loop.body core.U64.Insts.CoreCloneClone v { start := i, «end» := e } s =
        ok (.cont ({ start := i', «end» := e }, s')) ∧ s'.val = s.val.set i.val v := by
  obtain ⟨i', hi', -⟩ := Keccak256Proofs.range_next_lt i e hi
  have : core.slice.Slice.fill_loop.body core.U64.Insts.CoreCloneClone v { start := i, «end» := e } s
      ⦃ r => ∃ s', r = .cont ({ start := i', «end» := e }, s') ∧ s'.val = s.val.set i.val v ⦄ := by
    unfold core.slice.Slice.fill_loop.body
    rw [Keccak256Proofs.Permutation.range_step i e i' hi hi']
    simp only [Aeneas.Std.bind_ok]
    have hc : core.U64.Insts.CoreCloneClone.clone v = ok v := rfl
    rw [hc]
    simp only [Aeneas.Std.bind_ok]
    step*
    · subst index_mut_back_post
      simpa using t1_post
    · subst index_mut_back_post s2_post1
      exact ⟨_, rfl, by simp⟩
  obtain ⟨r, hr, s', rfl, hs⟩ := Keccak256Proofs.Permutation.exists_of_spec this
  exact ⟨i', s', hi', hr, hs⟩

theorem fill_body_done (s : Slice Std.U64) (v : Std.U64) (i e : Std.Usize) (hi : e.val ≤ i.val) :
    core.slice.Slice.fill_loop.body core.U64.Insts.CoreCloneClone v { start := i, «end» := e } s =
      ok (.done s) := by
  unfold core.slice.Slice.fill_loop.body
  rw [Keccak256Proofs.Permutation.range_stop i e hi]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- `s.fill(v)` on lanes: every lane `v`. -/
theorem slice_fill_u64 (s : Slice Std.U64) (v : Std.U64) :
    ∃ r, core.slice.Slice.fill core.U64.Insts.CoreCloneClone s v = ok r ∧
      r.val = List.replicate s.length v := by
  have key : core.slice.Slice.fill core.U64.Insts.CoreCloneClone s v
      ⦃ r => r.val = List.replicate s.length v ⦄ := by
    have hlen : core.slice.Slice.len s = ok s.len := rfl
    unfold core.slice.Slice.fill
    rw [hlen]
    simp only [Aeneas.Std.bind_ok]
    split
    · rename_i hpos
      have hfill : ∀ last : Std.Usize, last.val < s.length →
          core.slice.Slice.fill_loop core.U64.Insts.CoreCloneClone
            { start := 0#usize, «end» := last } s v
          ⦃ r => r.val = List.replicate last.val v ++ s.val.drop last.val ⦄ := by
        intro last hl
        unfold core.slice.Slice.fill_loop
        refine Keccak256Proofs.spec_of_exists ?_
        exact Keccak256Proofs.range_loop
          (fun (iter2, s1) ↦ core.slice.Slice.fill_loop.body core.U64.Insts.CoreCloneClone v
            iter2 s1) last
          (fun i acc ↦ acc.val = List.replicate i v ++ s.val.drop i)
          (fun i acc hi ↦ fill_body_done acc v i last hi)
          (fun i acc hi hinv ↦ by
            have hal : acc.length = s.length := by
              show acc.val.length = s.val.length
              have : last.val < s.val.length := hl
              rw [hinv]; simp; omega
            obtain ⟨i', s', hi', hb, hs'⟩ := fill_body_step acc v i last hi (by omega)
            refine ⟨i', s', hi', hb, ?_⟩
            rw [hs', hi']
            exact Keccak256Proofs.fill_step _ _ _ _ hinv
              (by have : last.val < s.val.length := hl; omega))
          0#usize s (by simp) (by simp)
      have hsl : s.len.val = s.val.length := by simp
      step*
      · subst index_mut_back_post
        simpa using t_post
      · have hk : last.val + 1 = s.val.length := by omega
        subst index_mut_back_post r_post1
        simp only [Slice.set_val_eq, List.set_set]
        rw [Keccak256Proofs.fill_step _ s.val v last.val s1_post (by omega), hk, List.drop_length,
          List.append_nil]
    · rename_i hpos
      have h0 : s.val.length = 0 := by scalar_tac
      have : s.length = 0 := h0
      rw [WP.spec_ok, this, List.replicate_zero]
      exact List.eq_nil_of_length_eq_zero h0
  exact Keccak256Proofs.Permutation.exists_of_spec key

/-! ## The iterators -/

/-- A slice's iterator gives its next element. -/
theorem iter_next_cons {T : Type} (s : core.slice.iter.Iter T) (x : T) (xs : List T)
    (hs : s.val = x :: xs) :
    ∃ s' : core.slice.iter.Iter T,
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T).next s =
        ok (some x, s') ∧ s'.val = xs := by
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    simp [hs] at this
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hs]
  exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

/-- A slice's iterator, once every element is taken, gives none. -/
theorem iter_next_nil {T : Type} (s : core.slice.iter.Iter T) (hs : s.val = []) :
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T).next s =
      ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, h0]

abbrev EnumIter (T : Type) : Type :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

/-- `enumerate` over a slice's iterator gives the count and the next element. -/
theorem enum_next_cons {T : Type} (it : EnumIter T) (x : T) (xs : List T)
    (hs : it.iter.val = x :: xs) (hc : it.count.val < 4) :
    ∃ it' : EnumIter T,
      core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it =
        ok (some (it.count, x), it') ∧ it'.iter.val = xs ∧ it'.count.val = it.count.val + 1 := by
  obtain ⟨s', hnext, hs'⟩ := iter_next_cons it.iter x xs hs
  have : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it
      ⦃ r => ∃ it' : EnumIter T, r = (some (it.count, x), it') ∧ it'.iter.val = xs ∧
        it'.count.val = it.count.val + 1 ⦄ := by
    unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
    rw [hnext]
    simp only [Aeneas.Std.bind_ok]
    step*
  obtain ⟨r, hr, it', rfl, h1, h2⟩ := Keccak256Proofs.Permutation.exists_of_spec this
  exact ⟨it', hr, h1, h2⟩

/-- `enumerate` over a slice's iterator, once every element is taken, gives none. -/
theorem enum_next_nil {T : Type} (it : EnumIter T) (hs : it.iter.val = []) :
    core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) it = ok (none, it) := by
  unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
  rw [iter_next_nil it.iter hs]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-! ## `duplex` -/

/-- The lanes the Rust writes for waiting scalars: three limbs and the tag, each. -/
def rateLanes (l : List (field.E × Std.U64)) : List Std.U64 :=
  l.flatMap fun p ↦ [p.1.c0, p.1.c1, p.1.c2, p.2]

theorem rateLanes_length (l : List (field.E × Std.U64)) : (rateLanes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [rateLanes, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

@[local step] private theorem index_mut_range_step (a : Array Std.U64 25#usize) (b e : Std.Usize)
    (h : b.val ≤ e.val) (he : e.val ≤ 25) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U64))
      a { start := b, «end» := e } ⦃ r => r.1.val = List.slice b.val e.val a.val ∧
        ∀ t : Slice Std.U64, (r.2 t).val = a.val.setSlice! b.val t.val ⦄ := by
  obtain ⟨s, back, h1, h2, h3⟩ := Keccak256Proofs.array_index_mut_range a b e h he
  exact Keccak256Proofs.spec_of_exists ⟨_, h1, h2, h3⟩

@[local step] private theorem copy_from_slice_step (d s : Slice Std.U64) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice core.U64.Insts.CoreMarkerCopy d s ⦃ r => r = s ⦄ :=
  Keccak256Proofs.spec_of_exists ⟨_, copy_from_slice_u64 d s h, rfl⟩

@[local step] private theorem as_slice_step {α : Type} {N : Std.Usize} (a : Array α N) :
    core.array.Array.as_slice a ⦃ s => s.val = a.val ⦄ :=
  Keccak256Proofs.spec_of_exists (Keccak256Proofs.array_as_slice a)

theorem duplex_body_cons (it : EnumIter (field.E × Std.U64)) (a : Array Std.U64 25#usize)
    (p : field.E × Std.U64) (xs : List (field.E × Std.U64)) (hs : it.iter.val = p :: xs)
    (hc : it.count.val < 4) :
    ∃ (it' : EnumIter (field.E × Std.U64)) (a' : Array Std.U64 25#usize),
      transcript.Sponge.duplex_loop.body it a = ok (.cont (it', a')) ∧ it'.iter.val = xs ∧
      it'.count.val = it.count.val + 1 ∧
      a'.val = a.val.setSlice! (4 * it.count.val) [p.1.c0, p.1.c1, p.1.c2, p.2] := by
  obtain ⟨it', hnext, hxs, hcount⟩ := enum_next_cons it p xs hs hc
  have : transcript.Sponge.duplex_loop.body it a ⦃ r => ∃ a' : Array Std.U64 25#usize,
      r = .cont (it', a') ∧
      a'.val = a.val.setSlice! (4 * it.count.val) [p.1.c0, p.1.c1, p.1.c2, p.2] ⦄ := by
    unfold transcript.Sponge.duplex_loop.body
    rw [hnext]
    obtain ⟨value, tag⟩ := p
    simp only [Aeneas.Std.bind_ok]
    step*
    · show s.val.length = s1.val.length
      rw [s_post, s1_post]
      simp [List.slice]
      omega
  obtain ⟨r, hr, a', rfl, ha⟩ := Keccak256Proofs.Permutation.exists_of_spec this
  exact ⟨it', a', hr, hxs, hcount, ha⟩

/-- One turn of the loop of `duplex`, on lists: four lanes written at `4 c`, before the rest. -/
theorem write_step (a : List Std.U64) (c n k : ℕ) (x r : List Std.U64) (hx : x.length = 4)
    (ha : 4 * c + 4 ≤ a.length) :
    (if 4 * (c + 1) ≤ k ∧ k < 4 * (c + 1) + 4 * n then r[k - 4 * (c + 1)]!
      else (a.setSlice! (4 * c) x)[k]!) =
    if 4 * c ≤ k ∧ k < 4 * c + 4 * (n + 1) then (x ++ r)[k - 4 * c]! else a[k]! := by
  by_cases h1 : k < 4 * c
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem!_setSlice!_prefix _ _ _ _ h1]
  · by_cases h2 : k < 4 * c + 4
    · rw [ite_eq_right (by omega), ite_eq_left (by omega),
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        List.getElem!_append_left _ _ _ (by omega)]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega),
        List.getElem!_append_right _ _ _ (by omega), hx,
        show k - 4 * c - 4 = k - 4 * (c + 1) by omega]
      by_cases h3 : k < 4 * (c + 1) + 4 * n
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem duplex_body_nil (it : EnumIter (field.E × Std.U64)) (a : Array Std.U64 25#usize)
    (hs : it.iter.val = []) : transcript.Sponge.duplex_loop.body it a = ok (.done a) := by
  unfold transcript.Sponge.duplex_loop.body
  rw [enum_next_nil it hs]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- **The loop of `duplex`** writes the waiting scalars' lanes from lane `4 · count` on. -/
theorem duplex_loop_spec : ∀ (l : List (field.E × Std.U64)) (it : EnumIter (field.E × Std.U64))
    (a : Array Std.U64 25#usize), it.iter.val = l → it.count.val + l.length ≤ 4 →
    ∃ a', transcript.Sponge.duplex_loop it a = ok a' ∧
      ∀ k, a'.val[k]! =
        if 4 * it.count.val ≤ k ∧ k < 4 * it.count.val + 4 * l.length
        then (rateLanes l)[k - 4 * it.count.val]! else a.val[k]! := by
  intro l
  induction l with
  | nil =>
    intro it a hl _
    refine ⟨a, ?_, fun k ↦ by simp⟩
    unfold transcript.Sponge.duplex_loop
    exact Keccak256Proofs.Permutation.loop_done _ (it, a) a (duplex_body_nil it a hl)
  | cons p l ih =>
    intro it a hl hc
    simp only [List.length_cons] at hc
    obtain ⟨it', a1, hbody, hl', hc', ha1⟩ := duplex_body_cons it a p l hl (by omega)
    obtain ⟨a', ha', hv⟩ := ih it' a1 hl' (by omega)
    refine ⟨a', ?_, fun k ↦ ?_⟩
    · unfold transcript.Sponge.duplex_loop at ha' ⊢
      exact (Keccak256Proofs.Permutation.loop_cont _ (it, a) (it', a1) hbody).trans ha'
    · rw [hv k, ha1, hc']
      exact write_step a.val _ l.length k _ (rateLanes l) rfl (by rw [a.property]; scalar_tac)

/-- `&a[..e]`. -/
theorem array_index_range_to {α : Type} {N : Std.Usize} (a : Array α N) (e : Std.Usize)
    (he : e.val ≤ N.val) :
    ∃ t, core.Array.Insts.CoreOpsIndexIndex.index
        (core.Slice.Insts.CoreOpsIndexIndex
          (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α)) a
        { «end» := e } = ok t ∧ t.val = a.val.take e.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, he]

/-- A tag's lane: the tag's number, as a lane. -/
theorem lane_tag (x : Std.U64) : x.val.toUInt64 = lane x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 x.bv.toNat).toNat = x.bv.toNat
  simp

/-- The statement's lanes of the waiting scalars are the Rust's. -/
theorem pendingLanes_map (l : List (field.E × Std.U64)) :
    pendingLanes (l.map fun p ↦ (toE p.1, p.2.val)) = (rateLanes l).map lane := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold pendingLanes rateLanes at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    exact congrArg (fun t ↦ [lane p.1.c0, lane p.1.c1, lane p.1.c2, t]) (lane_tag p.2)

theorem getD_map_lane (l : List Std.U64) (k : ℕ) : (l.map lane).getD k 0 = lane l[k]! := by
  by_cases hk : k < l.length
  · simp [List.getD, hk]
  · simp [List.getD, hk]
    rfl

/-- **The state `duplex` permutes stands for the statement's `duplexInput`.** -/
theorem duplexInput_eq (s : transcript.Sponge) (a : Array Std.U64 25#usize) (h : Sponge.WF s)
    (ha : ∀ k, a.val[k]! =
      if k < 4 * s.n_pending.val then (rateLanes (s.pending.val.take s.n_pending.val))[k]!
      else if k < 16 then 0#u64 else s.state.val[k]!) :
    toState a = duplexInput (toSponge s) := by
  have hlen : (rateLanes (s.pending.val.take s.n_pending.val)).length = 4 * s.n_pending.val := by
    have hp : s.pending.val.length = 4 := s.pending.property
    have h4 : s.n_pending.val ≤ 4 := h
    rw [rateLanes_length, List.length_take, hp, Nat.min_eq_left h4]
  unfold toState duplexInput
  congr 1
  funext i
  show lane a.val[i.val]! = if i.val < 16 then (pendingLanes (toSponge s).pending).getD i.val 0
    else Keccak.lane (toState s.state) i.val
  rw [Hash.lane_toState s.state i.val i.isLt, ha i.val]
  simp only [toSponge, pendingLanes_map, getD_map_lane]
  by_cases h1 : i.val < 4 * s.n_pending.val
  · have h16 : i.val < 16 := by have h4 : s.n_pending.val ≤ 4 := h; omega
    rw [ite_eq_left h1, ite_eq_left h16]
  · rw [ite_eq_right h1]
    by_cases h16 : i.val < 16
    · rw [ite_eq_left h16, ite_eq_left h16, getElem!_neg _ _ (by omega)]
      rfl
    · rw [ite_eq_right h16, ite_eq_right h16]

@[local step] private theorem index_mut_range_to_step (a : Array Std.U64 25#usize) (e : Std.Usize)
    (he : e.val ≤ 25) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U64))
      a { «end» := e } ⦃ r => r.1.val = a.val.take e.val ∧
        ∀ t : Slice Std.U64, (r.2 t).val = a.val.setSlice! 0 t.val ⦄ := by
  obtain ⟨s, back, h1, h2, h3⟩ := Keccak256Proofs.array_index_mut_range_to a e he
  exact Keccak256Proofs.spec_of_exists ⟨_, h1, h2, h3⟩

@[local step] private theorem fill_step_spec (s : Slice Std.U64) (v : Std.U64) :
    core.slice.Slice.fill core.U64.Insts.CoreCloneClone s v
      ⦃ r => r.val = List.replicate s.length v ⦄ :=
  Keccak256Proofs.spec_of_exists (slice_fill_u64 s v)

@[local step] private theorem index_range_to_step (a : Array (field.E × Std.U64) 4#usize)
    (e : Std.Usize) (he : e.val ≤ 4) :
    core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice (field.E × Std.U64)))
      a { «end» := e } ⦃ t => t.val = a.val.take e.val ⦄ :=
  Keccak256Proofs.spec_of_exists (array_index_range_to a e he)

@[local step] private theorem keccak_f_step (a : Array Std.U64 25#usize) :
    hash.keccak_f a ⦃ a' => toState a' = keccakF1600 (toState a) ⦄ :=
  Keccak256Proofs.spec_of_exists (Hash.keccak_f_eq a)

@[local step] private theorem duplex_loop_step (it : EnumIter (field.E × Std.U64))
    (a : Array Std.U64 25#usize) (hc : it.count.val + it.iter.val.length ≤ 4) :
    transcript.Sponge.duplex_loop it a ⦃ a' => ∀ k, a'.val[k]! =
      if 4 * it.count.val ≤ k ∧ k < 4 * it.count.val + 4 * it.iter.val.length
      then (rateLanes it.iter.val)[k - 4 * it.count.val]! else a.val[k]! ⦄ :=
  Keccak256Proofs.spec_of_exists (duplex_loop_spec _ it a rfl hc)

@[local step] private theorem iter_step {T : Type} (s : Slice T) :
    core.slice.Slice.iter s ⦃ r => r.val = s.val ⦄ :=
  Keccak256Proofs.spec_of_exists ⟨s, Aeneas.Std.bind_ok _ _, rfl⟩

@[local step] private theorem enumerate_step {T : Type} (i : core.slice.iter.Iter T) :
    core.iter.traits.iterator.Iterator.enumerate.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T) i
      ⦃ r => r.iter = i ∧ r.count = 0#usize ⦄ :=
  Keccak256Proofs.spec_of_exists ⟨⟨i, 0#usize⟩, rfl, rfl, rfl⟩

theorem duplex_run (x : Sponge) :
    Id.run (duplex perm x) = ⟨keccakF1600 (duplexInput x), [], x.ground⟩ := rfl

/-- `duplex`, with the sponge named apart from the slices the proof steps through. -/
private theorem duplex_aux (sp : transcript.Sponge) (h : Sponge.WF sp) :
    ∃ s', transcript.Sponge.duplex sp = ok s' ∧ Sponge.WF s' ∧ s'.ground = sp.ground ∧
      toSponge s' = Id.run (duplex perm (toSponge sp)) := by
  have h4 : sp.n_pending.val ≤ 4 := h
  have key : transcript.Sponge.duplex sp ⦃ s' => Sponge.WF s' ∧ s'.ground = sp.ground ∧
      toSponge s' = Id.run (duplex perm (toSponge sp)) ⦄ := by
    have hrate : transcript.RATE_SCALARS = 4#usize := by simp [transcript.RATE_SCALARS]
    unfold transcript.Sponge.duplex
    rw [hrate]
    step*
    have hl : iter.iter.val.length = sp.n_pending.val := by
      rw [i1_post, ‹i1.val = s2.val›, s2_post, List.length_take, sp.pending.property]
      exact Nat.min_eq_left h4
    have hs1 : s1.val = List.replicate 16 0#u64 := by
      rw [s1_post]
      show List.replicate s.val.length _ = _
      rw [s_post, List.length_take, sp.state.property, i_post]
      rfl
    have hin : toState a1 = duplexInput (toSponge sp) := by
      refine duplexInput_eq sp a1 h fun k ↦ ?_
      rw [a1_post k, iter_post, hl, s_post1, hs1, i1_post, ‹i1.val = s2.val›, s2_post]
      have h0 : (0#usize).val = 0 := rfl
      rw [h0]
      by_cases hk : k < 4 * sp.n_pending.val
      · rw [ite_eq_left (by omega), ite_eq_left hk, Nat.mul_zero, Nat.sub_zero]
      · rw [ite_eq_right (by omega), ite_eq_right hk]
        by_cases h16 : k < 16
        · rw [ite_eq_left h16, List.getElem!_setSlice!_middle _ _ _ _
            ⟨by omega, by simpa using h16, by rw [sp.state.property]; scalar_tac⟩]
          rw [Nat.sub_zero, getElem!_pos _ _ (by rw [List.length_replicate]; exact h16),
            List.getElem_replicate]
        · rw [ite_eq_right h16, List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega)]
    refine ⟨by show (0#usize).val ≤ 4; decide, ?_⟩
    rw [duplex_run, ← hin, ← a2_post]
    simp [toSponge]
  exact Keccak256Proofs.Permutation.exists_of_spec key

/-- **`Sponge::duplex`** is the statement's `duplex`. -/
theorem duplex_spec (s : transcript.Sponge) (h : Sponge.WF s) :
    ∃ s', transcript.Sponge.duplex s = ok s' ∧ Sponge.WF s' ∧ s'.ground = s.ground ∧
      toSponge s' = Id.run (duplex perm (toSponge s)) := duplex_aux s h

/-- After `duplex`, nothing waits. -/
theorem duplex_n_pending (s s' : transcript.Sponge) (h : Sponge.WF s')
    (hs : toSponge s' = Id.run (duplex perm (toSponge s))) : s'.n_pending.val = 0 := by
  have hp : (toSponge s').pending.length = 0 := by rw [hs, duplex_run]; rfl
  have h4 : s'.n_pending.val ≤ 4 := h
  simp only [toSponge, List.length_map, List.length_take, s'.pending.property] at hp
  have : (4#usize).val = 4 := rfl
  omega

@[local step] private theorem duplex_step (s : transcript.Sponge) (h : Sponge.WF s) :
    transcript.Sponge.duplex s ⦃ s' => Sponge.WF s' ∧ s'.ground = s.ground ∧
      s'.n_pending.val = 0 ∧ toSponge s' = Id.run (duplex perm (toSponge s)) ⦄ := by
  obtain ⟨s', h1, h2, h3, h4⟩ := duplex_spec s h
  exact Keccak256Proofs.spec_of_exists ⟨s', h1, h2, h3, duplex_n_pending s s' h2 h4, h4⟩

/-! ## `challenge` -/

@[local step] private theorem E_new_step (c0 c1 c2 : Std.U64) :
    field.E.new c0 c1 c2 ⦃ c => toE c = ⟨⟨lane c0⟩, ⟨lane c1⟩, ⟨lane c2⟩⟩ ⦄ :=
  Keccak256Proofs.spec_of_exists (E.new_spec c0 c1 c2)

/-- **`Sponge::challenge`** is the statement's `challengeOf`. -/
theorem challenge_spec (s : transcript.Sponge) :
    ∃ c, transcript.Sponge.challenge s = ok c ∧ toE c = challengeOf (toSponge s).state := by
  have key : transcript.Sponge.challenge s ⦃ c => toE c = challengeOf (toSponge s).state ⦄ := by
    unfold transcript.Sponge.challenge
    step*
    have e2 : lane i2 = lane i ^^^ lane i1 := congrArg UInt64.ofBitVec i2_post1
    have e4 : lane i4 = lane i3 ^^^ lane i1 := congrArg UInt64.ofBitVec i4_post1
    have h0 : Keccak.lane (toState s.state) 0 = lane i := by
      rw [Hash.lane_toState s.state 0 (by decide), i_post1, getElem!_pos s.state.val 0 i_post]
    have h1 : Keccak.lane (toState s.state) 1 = lane i3 := by
      rw [Hash.lane_toState s.state 1 (by decide), i3_post1, getElem!_pos s.state.val 1 i3_post]
    have h2 : Keccak.lane (toState s.state) 2 = lane i5 := by
      rw [Hash.lane_toState s.state 2 (by decide), i5_post1, getElem!_pos s.state.val 2 i5_post]
    have h3 : Keccak.lane (toState s.state) 3 = lane i1 := by
      rw [Hash.lane_toState s.state 3 (by decide), i1_post1, getElem!_pos s.state.val 3 i1_post]
    rw [c_post, e2, e4, ← h0, ← h1, ← h2, ← h3]
    rfl
  exact Keccak256Proofs.Permutation.exists_of_spec key

/-! ## `absorb` -/

theorem take_set_succ {α : Type} (l : List α) (n : ℕ) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl n)]
  simp [h]

theorem absorb_full_of (π : KeccakState → Id KeccakState) (x : Sponge) (v : E) (tag : ℕ)
    (h : x.pending.length = 4) :
    Id.run (absorb π x v tag) = ⟨Id.run (π (duplexInput x)), [(v, tag)], x.ground⟩ := by
  unfold absorb
  have h' : x.pending.length = rateScalars := h
  rw [ite_eq_left h']
  rfl

theorem absorb_run_full (x : Sponge) (v : E) (tag : ℕ) (h : x.pending.length = 4) :
    Id.run (absorb perm x v tag) = ⟨keccakF1600 (duplexInput x), [(v, tag)], x.ground⟩ :=
  absorb_full_of perm x v tag h

theorem absorb_run_room (x : Sponge) (v : E) (tag : ℕ) (h : x.pending.length ≠ 4) :
    Id.run (absorb perm x v tag) = { x with pending := x.pending ++ [(v, tag)] } := by
  unfold absorb
  have h' : ¬ x.pending.length = rateScalars := h
  rw [ite_eq_right h']
  rfl

theorem toSponge_pending_length (s : transcript.Sponge) (h : Sponge.WF s) :
    (toSponge s).pending.length = s.n_pending.val := by
  have h4 : s.n_pending.val ≤ 4 := h
  simp only [toSponge, List.length_map, List.length_take, s.pending.property]
  exact Nat.min_eq_left h4

/-- Writing a scalar after the waiting ones: the statement's queue, one longer. -/
theorem toSponge_push (s : transcript.Sponge) (value : field.E) (tag : Std.U64)
    (a : Array (field.E × Std.U64) 4#usize) (n : Std.Usize) (hn : s.n_pending.val < 4)
    (ha : a.val = s.pending.val.set s.n_pending.val (value, tag))
    (hn' : n.val = s.n_pending.val + 1) :
    toSponge { s with pending := a, n_pending := n } =
      { toSponge s with pending := (toSponge s).pending ++ [(toE value, tag.val)] } := by
  have hp : s.pending.val.length = 4 := s.pending.property
  simp only [toSponge, ha, hn', take_set_succ _ _ _ (hp ▸ hn), List.map_append, List.map_cons,
    List.map_nil]

/-- **`Sponge::absorb`** is the statement's `absorb`, where no grind's challenge waits. -/
theorem absorb_spec (s : transcript.Sponge) (value : field.E) (tag : Std.U64) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ s', transcript.Sponge.absorb s value tag = ok s' ∧ Sponge.WF s' ∧ s'.ground = none ∧
      toSponge s' = Id.run (absorb perm (toSponge s) (toE value) tag.val) := by
  have h4 : s.n_pending.val ≤ 4 := h
  have hrate : transcript.RATE_SCALARS = 4#usize := by simp [transcript.RATE_SCALARS]
  have key : transcript.Sponge.absorb s value tag ⦃ s' => Sponge.WF s' ∧ s'.ground = none ∧
      toSponge s' = Id.run (absorb perm (toSponge s) (toE value) tag.val) ⦄ := by
    unfold transcript.Sponge.absorb
    simp only [core.option.Option.is_none, core.option.Option.is_some, hg, hrate,
      Aeneas.Std.bind_ok, decide_true, massert, ↓reduceIte]
    by_cases hn : s.n_pending = 4#usize
    · rw [ite_eq_left hn]
      have hn4 : s.n_pending.val = 4 := by rw [hn]; rfl
      step*
      refine ⟨by show i.val ≤ 4; omega, self1_post1.trans hg, ?_⟩
      rw [toSponge_push self1 value tag a i (by omega) (by rw [a_post, Array.set_val_eq]) i_post,
        self1_post3, duplex_run,
        absorb_run_full _ _ _ ((toSponge_pending_length s h).trans hn4)]
      simp only [List.nil_append]
    · rw [ite_eq_right hn, Aeneas.Std.bind_ok]
      have hn4 : s.n_pending.val ≠ 4 := fun h ↦ hn (UScalar.eq_of_val_eq h)
      step*
      refine ⟨by show i.val ≤ 4; omega, hg, ?_⟩
      rw [toSponge_push s value tag a i (by omega) (by rw [a_post, Array.set_val_eq]) i_post,
        absorb_run_room _ _ _ (by rw [toSponge_pending_length s h]; exact hn4)]
  exact Keccak256Proofs.Permutation.exists_of_spec key

/-- `Sponge::absorb` panics where a grind's challenge waits: there the statement's run rejects. -/
theorem absorb_ground (s : transcript.Sponge) (value : field.E) (tag : Std.U64)
    (hg : s.ground ≠ none) : transcript.Sponge.absorb s value tag = fail .panic := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hg
  unfold transcript.Sponge.absorb
  simp [core.option.Option.is_none, core.option.Option.is_some, hc, massert]

/-- **`Sponge::observe`**: the statement's `absorb` with the tag `dsObserve`. -/
theorem observe_spec (s : transcript.Sponge) (value : field.E) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ s', transcript.Sponge.observe s value = ok s' ∧ Sponge.WF s' ∧ s'.ground = none ∧
      toSponge s' = Id.run (absorb perm (toSponge s) (toE value) dsObserve) := by
  have hds : transcript.DS_OBSERVE = 1#u64 := by simp [transcript.DS_OBSERVE]
  unfold transcript.Sponge.observe
  rw [hds]
  exact absorb_spec s value 1#u64 h hg

theorem squeeze_none_of (π : KeccakState → Id KeccakState) (x : Sponge) (h : x.ground = none) :
    Id.run (squeeze π x) =
      (challengeOf (Id.run (duplex π x)).state, Id.run (duplex π x)) := by
  unfold squeeze
  rw [h]
  rfl

theorem squeeze_some (x : Sponge) (c : E) (h : x.ground = some c) :
    Id.run (squeeze perm x) = (c, { x with ground := none }) := by
  unfold squeeze
  rw [h]
  rfl

/-- **`Sponge::sample`** is the statement's `squeeze`. -/
theorem sample_spec (s : transcript.Sponge) (h : Sponge.WF s) :
    ∃ c s', transcript.Sponge.sample s = ok (c, s') ∧ Sponge.WF s' ∧ s'.ground = none ∧
      (toE c, toSponge s') = Id.run (squeeze perm (toSponge s)) := by
  cases hg : s.ground with
  | none =>
    have hs : ({ s with ground := none } : transcript.Sponge) = s := by rw [← hg]
    obtain ⟨s', hd, hwf, hg', hs'⟩ := duplex_spec s h
    obtain ⟨c, hc, hce⟩ := challenge_spec s'
    refine ⟨c, s', ?_, hwf, hg'.trans hg, ?_⟩
    · unfold transcript.Sponge.sample
      simp only [core.option.Option.take, Aeneas.Std.core.option.Option.take, hg,
        Aeneas.Std.bind_ok]
      show (do
        let self1 ← transcript.Sponge.duplex { s with ground := none }
        let challenge ← transcript.Sponge.challenge self1
        ok (challenge, self1)) = _
      rw [hs]
      refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hc _).trans rfl
    · rw [squeeze_none_of perm _ (by simp [toSponge, hg]), ← hs', hce]
  | some c =>
    refine ⟨c, { s with ground := none }, ?_, h, rfl, ?_⟩
    · unfold transcript.Sponge.sample
      simp only [core.option.Option.take, Aeneas.Std.core.option.Option.take, hg,
        Aeneas.Std.bind_ok]
      rfl
    · rw [squeeze_some _ (toE c) (by simp [toSponge, hg])]
      rfl

theorem absorbNonce_of (π : KeccakState → Id KeccakState) (x : Sponge) (v : E) :
    Id.run (absorbNonce π x v) =
      (let y := Id.run (duplex π (Id.run (absorb π x v dsPowNonce)))
       (Keccak.lane y.state 3, { y with ground := some (challengeOf y.state) })) := rfl

/-- **`Sponge::absorb_nonce`** is the statement's `absorbNonce`. -/
theorem absorb_nonce_spec (s : transcript.Sponge) (nonce : field.E) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ pow s', transcript.Sponge.absorb_nonce s nonce = ok (pow, s') ∧ Sponge.WF s' ∧
      (lane pow, toSponge s') = Id.run (absorbNonce perm (toSponge s) (toE nonce)) := by
  have hds : transcript.DS_POW_NONCE = 4#u64 := by simp [transcript.DS_POW_NONCE]
  obtain ⟨s1, h1, hwf1, hg1, hs1⟩ := absorb_spec s nonce 4#u64 h hg
  obtain ⟨s2, h2, hwf2, hg2, hs2⟩ := duplex_spec s1 hwf1
  obtain ⟨c, hc, hce⟩ := challenge_spec s2
  have hi := Keccak256Proofs.Hasher.array_index_usize s2.state 3#usize (by decide)
  refine ⟨s2.state.val[(3#usize).val]!, { s2 with ground := some c }, ?_, hwf2, ?_⟩
  · unfold transcript.Sponge.absorb_nonce
    rw [hds, h1, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, hc, Aeneas.Std.bind_ok, hi,
      Aeneas.Std.bind_ok]
  · rw [absorbNonce_of, ← show Id.run (absorb perm (toSponge s) (toE nonce) (4#u64).val) =
      Id.run (absorb perm (toSponge s) (toE nonce) dsPowNonce) from rfl, ← hs1, ← hs2]
    show (_, _) = (Keccak.lane (toState s2.state) 3,
      { toSponge s2 with ground := some (challengeOf (toSponge s2).state) })
    rw [← hce, Hash.lane_toState s2.state 3 (by decide)]
    rfl

/-! ## `new` -/

theorem toWords_getElem (w : Array Std.U64 4#usize) (i : ℕ) (h : i < 4) :
    (toWords w)[i] = lane w.val[i]! := by
  simp only [toWords, Vector.getElem_ofFn]

/-- **The state `Sponge::new` permutes stands for the statement's `seedInput`.** -/
theorem seedInput_eq (iv publicInput : hash.Digest) (w1 w2 : Array Std.U64 4#usize)
    (a0 a : Array Std.U64 25#usize) (h1 : toWords w1 = toDigest iv)
    (h2 : toWords w2 = toDigest publicInput) (h0 : a0.val = List.replicate 25 0#u64)
    (ha : a.val = (a0.val.setSlice! 0 w1.val).setSlice! 4 w2.val) :
    toState a = seedInput (toDigest iv) (toDigest publicInput) := by
  have hw1 : w1.val.length = 4 := w1.property
  have hw2 : w2.val.length = 4 := w2.property
  have hl0 : a0.val.length = 25 := a0.property
  unfold toState seedInput
  congr 1
  funext i
  rw [ha]
  by_cases hi : i.val < 4
  · rw [dite_eq_left hi, ← h1, toWords_getElem w1 i.val hi,
      List.getElem!_setSlice!_prefix _ _ _ _ hi,
      List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero]
  · rw [dite_eq_right hi]
    by_cases hi' : i.val < 8
    · rw [dite_eq_left hi', ← h2, toWords_getElem w2 (i.val - 4) (by omega),
        List.getElem!_setSlice!_middle _ _ _ _
          ⟨by omega, by omega, by rw [Keccak256Proofs.setSlice!_length]; omega⟩]
    · rw [dite_eq_right hi', List.getElem!_setSlice!_suffix _ _ _ _ (by omega),
        List.getElem!_setSlice!_suffix _ _ _ _ (by omega), h0,
        getElem!_pos _ _ (by rw [List.length_replicate]; exact i.isLt), List.getElem_replicate]
      rfl

@[local step] private theorem repeat_step (x : Std.U64) :
    core.array.repeat 25#usize core.U64.Insts.CoreCloneClone x
      ⦃ a => a.val = List.replicate 25 x ⦄ :=
  Keccak256Proofs.spec_of_exists (Keccak256Proofs.array_repeat 25#usize _ (fun _ ↦ rfl) x)

@[local step] private theorem words_step (d : hash.Digest) :
    hash.Digest.words d ⦃ w => toWords w = toDigest d ⦄ :=
  Keccak256Proofs.spec_of_exists (Hash.digest_words_eq d)

@[local step] private theorem E_ZERO_step : field.E.ZERO ⦃ _ => True ⦄ := by
  obtain ⟨c, hc, -⟩ := E.ZERO_spec
  exact Keccak256Proofs.spec_of_exists ⟨c, hc, trivial⟩

/-- **`Sponge::new`**: one permutation of the statement's `seedInput`, nothing waiting. -/
theorem new_spec (iv publicInput : hash.Digest) :
    ∃ s, transcript.Sponge.new iv publicInput = ok s ∧ Sponge.WF s ∧
      toSponge s = ⟨keccakF1600 (seedInput (toDigest iv) (toDigest publicInput)), [], none⟩ := by
  have key : transcript.Sponge.new iv publicInput ⦃ s => Sponge.WF s ∧
      toSponge s = ⟨keccakF1600 (seedInput (toDigest iv) (toDigest publicInput)), [], none⟩ ⦄ := by
    unfold transcript.Sponge.new
    step*
    · show s3.val.length = s4.val.length
      rw [s3_post, s4_post, a1.property]
      simp [List.slice]
    · have hin : toState (index_mut_back1 s5) =
          seedInput (toDigest iv) (toDigest publicInput) :=
        seedInput_eq iv publicInput a a1 state _ a_post a1_post state_post (by
          rw [s3_post1, s_post1, s5_post, s4_post, s2_post, s1_post])
      refine ⟨by show (0#usize).val ≤ 4; decide, ?_⟩
      rw [← hin, ← state3_post]
      simp [toSponge]
  exact Keccak256Proofs.Permutation.exists_of_spec key

end Transcript.Duplex

end VerifierProofs
