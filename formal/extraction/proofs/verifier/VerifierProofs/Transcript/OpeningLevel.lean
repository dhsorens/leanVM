import VerifierProofs.Transcript.OpeningSteps

/-!
# The levels of `Transcript::merkle`

`merkle_level` against the statement's `pairUp`, and `merkle_levels` against its `climbLevels`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Keccak256Proofs (bytes spec_of_exists)
open Keccak256Proofs.Permutation (exists_of_spec range_step range_stop loop_done loop_cont)
open verifier

namespace VerifierProofs.Transcript.Opening

/-! ## A level -/

/-- The post of one turn of `merkle_level`'s loop at node `x`: the next node is its sibling and
they are paired, or a sibling is read from the back, the bytes running out or not. -/
def LevelStep (nodes : Slice (Std.U64 × hash.Digest)) (t : transcript.Transcript)
    (level : alloc.vec.Vec (Std.U64 × hash.Digest)) (k : Std.Usize) (x : Std.U64 × hash.Digest)
    (r : ControlFlow (transcript.Transcript × alloc.vec.Vec (Std.U64 × hash.Digest) × Std.Usize)
      (core.result.Result (alloc.vec.Vec (Std.U64 × hash.Digest)) VerifierError ×
        transcript.Transcript)) : Prop :=
  (∃ y, nodes.val[k.val + 1]? = some y ∧ y.1.val = x.1.val ^^^ 1 ∧
    ∃ (level2 : alloc.vec.Vec (Std.U64 × hash.Digest)) (k2 : Std.Usize),
      r = .cont (t, level2, k2) ∧ k2.val = k.val + 2 ∧
      toNodes level2.val =
        toNodes level.val ++ flatOf [beside x.1.val (toDigest x.2) (toDigest y.2)]) ∨
  ((∀ y, nodes.val[k.val + 1]? = some y → y.1.val ≠ x.1.val ^^^ 1) ∧
    ((∃ e t1, r = .done (.Err e, t1) ∧ Frame t t1 ∧
        takeDigestBack (bytes t.proof.val) = none) ∨
      (∃ sib t1, ∃ (level2 : alloc.vec.Vec (Std.U64 × hash.Digest)) (k2 : Std.Usize),
        r = .cont (t1, level2, k2) ∧ k2.val = k.val + 1 ∧ Frame t t1 ∧
        takeDigestBack (bytes t.proof.val) = some (sib, bytes t1.proof.val) ∧
        toNodes level2.val = toNodes level.val ++ flatOf [beside x.1.val (toDigest x.2) sib])))

theorem u64_xor_one (a : Std.U64) : (a ^^^ 1#u64).val = a.val ^^^ 1 := by
  simp

theorem levelStep_pair {nodes : Slice (Std.U64 × hash.Digest)} {t : transcript.Transcript}
    {level level2 : alloc.vec.Vec (Std.U64 × hash.Digest)} {k k2 : Std.Usize}
    {x y : Std.U64 × hash.Digest} (hy : nodes.val[k.val + 1]? = some y)
    (hxor : y.1.val = x.1.val ^^^ 1) (hk2 : k2.val = k.val + 2)
    (hv : toNodes level2.val = toNodes level.val ++
      if x.1.val % 2 = 0 then [(x.1.val, toDigest x.2), (x.1.val ^^^ 1, toDigest y.2)]
      else [(x.1.val ^^^ 1, toDigest y.2), (x.1.val, toDigest x.2)]) :
    LevelStep nodes t level k x (.cont (t, level2, k2)) := by
  refine Or.inl ⟨y, hy, hxor, level2, k2, rfl, hk2, ?_⟩
  rw [hv, flatOf_beside, xor_one]
  split <;> rfl

theorem levelStep_read {nodes : Slice (Std.U64 × hash.Digest)} {t t1 : transcript.Transcript}
    {level level2 : alloc.vec.Vec (Std.U64 × hash.Digest)} {k k2 : Std.Usize}
    {x : Std.U64 × hash.Digest} {a : hash.Digest}
    (hno : ∀ y, nodes.val[k.val + 1]? = some y → y.1.val ≠ x.1.val ^^^ 1) (hk2 : k2.val = k.val + 1)
    (hf : Frame t t1)
    (hback : takeBytesBack 32 (bytes t.proof.val) = some (bytes a.val, bytes t1.proof.val))
    (hv : toNodes level2.val = toNodes level.val ++
      if x.1.val % 2 = 0 then [(x.1.val, toDigest x.2), (x.1.val ^^^ 1, toDigest a)]
      else [(x.1.val ^^^ 1, toDigest a), (x.1.val, toDigest x.2)]) :
    LevelStep nodes t level k x (.cont (t1, level2, k2)) := by
  refine Or.inr ⟨hno, Or.inr ⟨toDigest a, t1, level2, k2, rfl, hk2, hf, ?_, ?_⟩⟩
  · simp only [takeDigestBack, hback, Option.map_some]
    rfl
  · rw [hv, flatOf_beside, xor_one]
    split <;> rfl

theorem levelStep_err {nodes : Slice (Std.U64 × hash.Digest)} {t t1 : transcript.Transcript}
    {level : alloc.vec.Vec (Std.U64 × hash.Digest)} {k : Std.Usize}
    {x : Std.U64 × hash.Digest} (e : VerifierError)
    (hno : ∀ y, nodes.val[k.val + 1]? = some y → y.1.val ≠ x.1.val ^^^ 1) (hf : Frame t t1)
    (hback : takeBytesBack 32 (bytes t.proof.val) = none) :
    LevelStep nodes t level k x (.done (.Err e, t1)) :=
  Or.inr ⟨hno, Or.inl ⟨e, t1, rfl, hf, by simp [takeDigestBack, hback]⟩⟩

theorem level_body (nodes : Slice (Std.U64 × hash.Digest)) (t : transcript.Transcript)
    (level : alloc.vec.Vec (Std.U64 × hash.Digest)) (k : Std.Usize)
    (hlen : 2 * nodes.val.length ≤ Usize.max) (hlv : level.val.length ≤ 2 * k.val)
    (x : Std.U64 × hash.Digest) (hx : nodes.val[k.val]? = some x) :
    transcript.Transcript.merkle_level_loop.body nodes t level k
      ⦃ r => LevelStep nodes t level k x r ⦄ := by
  have hk : k.val < nodes.val.length := (List.getElem?_eq_some_iff.mp hx).1
  unfold transcript.Transcript.merkle_level_loop.body
  step*
  obtain ⟨index, node⟩ := p
  have hxe : x = (index, node) := by
    obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hx
    rw [p_post1, ← h]
  subst hxe
  have hl1 : ∀ (l : alloc.vec.Vec (Std.U64 × hash.Digest)) (a : Std.U64 × hash.Digest),
      l.val = level.val ++ [a] → l.val.length < Usize.max := by
    intro l a h
    rw [h, List.length_append, List.length_singleton]
    omega
  clear p_post1
  step*
  iterate 2
    have hy : nodes.val[at1.val]? = some _ := List.getElem?_eq_getElem i1_post
    have hs : nodes.val[i3.val]? = some _ := List.getElem?_eq_getElem __post
    rw [← i1_post1, at1_post] at hy
    rw [← __post1, show i3.val = k.val + 1 by omega, hy] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    have hiff : (index.val % 2 = 0) ↔ i4 = 0#u64 := by
      rw [← i4_post]
      exact ⟨fun h ↦ by scalar_tac, fun h ↦ by simp [h]⟩
    refine levelStep_pair hy (by simp [*]) (by omega) ?_
    simp only [hiff]
    simp [toNodes, hs.2, *]
  all_goals
    have hno : ∀ y, nodes.val[k.val + 1]? = some y → y.1.val ≠ index.val ^^^ 1 := by
      intro y hy
      first
      | have hlt := (List.getElem?_eq_some_iff.mp hy).1
        scalar_tac
      | have hy1 : nodes.val[at1.val]? = some _ := List.getElem?_eq_getElem i1_post
        rw [← i1_post1, at1_post, hy] at hy1
        obtain rfl := Option.some.inj hy1
        intro h
        rw [← u64_xor_one, ← i2_post] at h
        exact absurd (by scalar_tac) ‹¬i1 = i2›
    cases r with
    | Err e =>
      simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
      exact (WP.spec_ok _).2 (levelStep_err e hno r_post r_post1)
    | Ok token =>
      simp only [branch_ok, Aeneas.Std.bind_ok]
      have h32 : token.val.length = (32#usize).val := by
        simp only [takeBytesBack] at r_post1
        split at r_post1
        next h =>
          have := congrArg (fun o ↦ (Option.map (fun p ↦ p.1.length) o)) r_post1
          simp only [Option.map_some, bytes, List.length_map, List.length_drop,
            Option.some.injEq] at this h
          scalar_tac
        · cases r_post1
      step*
      all_goals
        subst a_post
        dsimp only at r_post1
        rw [← r1_post1] at r_post1
        have hiff : (index.val % 2 = 0) ↔ i3 = 0#u64 := by
          rw [← i3_post]
          exact ⟨fun h ↦ by scalar_tac, fun h ↦ by simp [h]⟩
        refine levelStep_read hno at1_post r_post r_post1 ?_
        simp only [hiff]
        simp [toNodes, *]

/-- The end of `merkle_level`'s loop. -/
theorem level_done (nodes : Slice (Std.U64 × hash.Digest)) (t : transcript.Transcript)
    (level : alloc.vec.Vec (Std.U64 × hash.Digest)) (k : Std.Usize)
    (hk : nodes.val.length ≤ k.val) :
    transcript.Transcript.merkle_level_loop.body nodes t level k = ok (.done (.Ok level, t)) := by
  have h : transcript.Transcript.merkle_level_loop.body nodes t level k
      ⦃ r => r = .done (.Ok level, t) ⦄ := by
    unfold transcript.Transcript.merkle_level_loop.body
    step*
  obtain ⟨r, hr, rfl⟩ := exists_of_spec h
  exact hr

theorem drop_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hk

theorem toNodes_cons (x : Std.U64 × hash.Digest) (l : List (Std.U64 × hash.Digest)) :
    toNodes (x :: l) = (x.1.val, toDigest x.2) :: toNodes l := rfl

theorem toNodes_length (l : List (Std.U64 × hash.Digest)) : (toNodes l).length = l.length :=
  List.length_map _

/-- **`merkle_level`'s loop**, from node `k`: the statement's `pairUp` of the nodes left. -/
theorem level_loop_spec (nodes : Slice (Std.U64 × hash.Digest))
    (hlen : 2 * nodes.val.length ≤ Usize.max) (hasc : Ascending (toNodes nodes.val)) (n : Nat) :
    ∀ (t : transcript.Transcript) (level : alloc.vec.Vec (Std.U64 × hash.Digest)) (k : Std.Usize),
      nodes.val.length - k.val = n → level.val.length ≤ 2 * k.val →
      ∃ r t', transcript.Transcript.merkle_level_loop t nodes level k = ok (r, t') ∧ Frame t t' ∧
        match r with
        | .Ok lv => ∃ pairs, pairUp (toNodes (nodes.val.drop k.val)) (bytes t.proof.val) =
              some (pairs, bytes t'.proof.val) ∧ toNodes lv.val = toNodes level.val ++ flatOf pairs
        | .Err _ => pairUp (toNodes (nodes.val.drop k.val)) (bytes t.proof.val) = none := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t level k hn hlv
  unfold transcript.Transcript.merkle_level_loop
  by_cases hk : k.val < nodes.val.length
  · obtain ⟨x, hx⟩ : ∃ x, nodes.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨r, hr, hstep⟩ := exists_of_spec (level_body nodes t level k hlen hlv x hx)
    rcases hstep with ⟨y, hy, hxor, level2, k2, rfl, hk2, hv⟩ |
      ⟨hno, ⟨e, t1, rfl, hf, hback⟩ | ⟨sib, t1, level2, k2, rfl, hk2, hf, hback, hv⟩⟩
    · have hk1 := (List.getElem?_eq_some_iff.mp hy).1
      have hl2 : level2.val.length ≤ 2 * k2.val := by
        have := congrArg List.length hv
        simp only [toNodes_length, List.length_append, flatOf_length, List.length_singleton] at this
        omega
      obtain ⟨r, t', hloop, hf, hres⟩ :=
        ih (nodes.val.length - k2.val) (by omega) t level2 k2 rfl hl2
      unfold transcript.Transcript.merkle_level_loop at hloop
      refine ⟨r, t', by rw [loop_cont _ _ _ hr]; exact hloop, hf, ?_⟩
      have hlt : x.1.val < y.1.val := by
        have := List.pairwise_iff_getElem.mp hasc k.val (k.val + 1)
          (by rw [toNodes_length]; exact hk) (by rw [toNodes_length]; exact hk1) (by omega)
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hy
        simpa [toNodes] using this
      rw [xor_one] at hxor
      have heven : x.1.val % 2 = 0 := by
        by_contra hodd
        simp only [hodd, ↓reduceIte] at hxor
        omega
      simp only [heven, ↓reduceIte] at hxor
      have hpu : pairUp (toNodes (nodes.val.drop k.val)) (bytes t.proof.val) =
          (pairUp (toNodes (nodes.val.drop k2.val)) (bytes t.proof.val)).map fun p ↦
            (beside x.1.val (toDigest x.2) (toDigest y.2) :: p.1, p.2) := by
        rw [drop_of_getElem? hx, drop_of_getElem? hy, toNodes_cons, toNodes_cons, hxor, hk2,
          pairUp_pair _ _ _ _ _ heven]
      cases r with
      | Err e => rw [hpu, hres]; rfl
      | Ok lv =>
        obtain ⟨pairs, hp, hlv'⟩ := hres
        refine ⟨_ :: pairs, by rw [hpu, hp]; rfl, ?_⟩
        rw [hlv', hv, List.append_assoc, ← flatOf_append]
        rfl
    · have hhead : ∀ y, (toNodes (nodes.val.drop (k.val + 1))).head? = some y →
          ¬(x.1.val % 2 = 0 ∧ y.1 = x.1.val + 1) := by
        intro y hy hc
        rw [toNodes, List.head?_map, List.head?_drop] at hy
        obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hy
        refine hno y' hy' ?_
        rw [xor_one]
        simp only [hc.1, ↓reduceIte]
        exact hc.2
      refine ⟨_, t1, loop_done _ _ _ hr, hf, ?_⟩
      show pairUp _ _ = none
      rw [drop_of_getElem? hx, toNodes_cons, pairUp_read _ _ _ _ hhead, hback]
      rfl
    · have hhead : ∀ y, (toNodes (nodes.val.drop (k.val + 1))).head? = some y →
          ¬(x.1.val % 2 = 0 ∧ y.1 = x.1.val + 1) := by
        intro y hy hc
        rw [toNodes, List.head?_map, List.head?_drop] at hy
        obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hy
        refine hno y' hy' ?_
        rw [xor_one]
        simp only [hc.1, ↓reduceIte]
        exact hc.2
      have hl2 : level2.val.length ≤ 2 * k2.val := by
        have := congrArg List.length hv
        simp only [toNodes_length, List.length_append, flatOf_length, List.length_singleton] at this
        omega
      obtain ⟨r, t', hloop, hf', hres⟩ :=
        ih (nodes.val.length - k2.val) (by omega) t1 level2 k2 rfl hl2
      unfold transcript.Transcript.merkle_level_loop at hloop
      refine ⟨r, t', by rw [loop_cont _ _ _ hr]; exact hloop, hf.trans hf', ?_⟩
      have hpu : pairUp (toNodes (nodes.val.drop k.val)) (bytes t.proof.val) =
          (pairUp (toNodes (nodes.val.drop k2.val)) (bytes t1.proof.val)).map fun q ↦
            (beside x.1.val (toDigest x.2) sib :: q.1, q.2) := by
        rw [drop_of_getElem? hx, toNodes_cons, pairUp_read _ _ _ _ hhead, hback, hk2]
        rfl
      cases r with
      | Err e => rw [hpu, hres]; rfl
      | Ok lv =>
        obtain ⟨pairs, hp, hlv'⟩ := hres
        refine ⟨_ :: pairs, by rw [hpu, hp]; rfl, ?_⟩
        rw [hlv', hv, List.append_assoc, ← flatOf_append]
        rfl
  · refine ⟨.Ok level, t, loop_done _ _ _ (level_done nodes t level k (by omega)), Frame.refl t, ?_⟩
    refine ⟨[], ?_, by simp [flatOf]⟩
    rw [List.drop_of_length_le (by omega)]
    simp [toNodes, pairUp]

/-- **`merkle_level`**: the statement's `pairUp`, the pairs flat. -/
theorem merkle_level_spec (t : transcript.Transcript) (nodes : Slice (Std.U64 × hash.Digest))
    (hlen : 2 * nodes.val.length ≤ Usize.max) (hasc : Ascending (toNodes nodes.val)) :
    transcript.Transcript.merkle_level t nodes ⦃ p => Frame t p.2 ∧
      match p.1 with
      | .Ok lv => ∃ pairs, pairUp (toNodes nodes.val) (bytes t.proof.val) =
            some (pairs, bytes p.2.proof.val) ∧ toNodes lv.val = flatOf pairs
      | .Err _ => pairUp (toNodes nodes.val) (bytes t.proof.val) = none ⦄ := by
  unfold transcript.Transcript.merkle_level
  step*
  obtain ⟨r, t', hloop, hf, hres⟩ :=
    level_loop_spec nodes hlen hasc _ t level 0#usize rfl (by simp [level_post])
  refine spec_of_exists ⟨_, hloop, hf, ?_⟩
  simpa [level_post, toNodes] using hres

attribute [scoped step] merkle_level_spec

end VerifierProofs.Transcript.Opening

