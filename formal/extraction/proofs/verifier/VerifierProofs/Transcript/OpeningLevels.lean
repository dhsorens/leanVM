import VerifierProofs.Transcript.OpeningLevel

/-!
# The climb of `Transcript::merkle`

`merkle_levels` against the statement's `climbLevels`.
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

/-! ## The statement's climb, run -/

/-- A `mapM` in `Id` is a `map`. -/
theorem mapM_id {α β : Type} (f : α → Id β) (l : List α) :
    Id.run (l.mapM f) = l.map fun a ↦ Id.run (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, Id.run_bind, Id.run_bind, ih]
    rfl

theorem climbLevels_zero (nodes : List (Nat × Digest256)) (bs : Bytes) :
    Id.run (climbLevels perm 0 nodes bs) = some ([], nodes, bs) := rfl

theorem climbLevels_succ (h : Nat) (nodes : List (Nat × Digest256)) (bs : Bytes) :
    Id.run (climbLevels perm (h + 1) nodes bs) =
      (pairUp nodes bs).bind fun p ↦
        (Id.run (climbLevels perm h (p.1.map parentOf) p.2)).map fun q ↦ (p.1 :: q.1, q.2) := by
  rw [climbLevels]
  cases pairUp nodes bs with
  | none => rfl
  | some p =>
    obtain ⟨pairs, bs'⟩ := p
    simp only [Id.run_bind, Option.bind_some]
    rw [mapM_id]
    have hm : ∀ p : Nat × Digest256 × Digest256, Id.run (match p with
        | (i, l, r) => do
          pure (i, ← keccak256With perm (digestBytes l ++ digestBytes r)) : Id _) = parentOf p :=
      fun ⟨i, l, r⟩ ↦ rfl
    simp only [hm]
    rcases (climbLevels perm h (List.map parentOf pairs) bs').run with _ | ⟨levels, top, b⟩ <;> rfl

/-! ## `merkle_levels` -/

/-- The post of one turn of `merkle_levels`' loop. -/
def LevelsStep (t : transcript.Transcript) (nodes : alloc.vec.Vec (Std.U64 × hash.Digest))
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest))) (s e : Std.Usize)
    (r : ControlFlow (core.ops.range.Range Std.Usize × transcript.Transcript ×
        alloc.vec.Vec (Std.U64 × hash.Digest) ×
        alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest)))
      (core.result.Result (alloc.vec.Vec (Std.U64 × hash.Digest) ×
        alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest))) VerifierError ×
        transcript.Transcript)) : Prop :=
  (∃ e' t1, r = .done (.Err e', t1) ∧ Frame t t1 ∧
    pairUp (toNodes nodes.val) (bytes t.proof.val) = none) ∨
  (∃ t1 pairs, ∃ (nodes1 lv : alloc.vec.Vec (Std.U64 × hash.Digest))
      (levels1 : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest))),
    r = .cont ({ start := s, «end» := e }, t1, nodes1, levels1) ∧ Frame t t1 ∧
    pairUp (toNodes nodes.val) (bytes t.proof.val) = some (pairs, bytes t1.proof.val) ∧
    toNodes nodes1.val = pairs.map parentOf ∧ toNodes lv.val = flatOf pairs ∧
    levels1.val = levels.val ++ [lv])

theorem levels_body (i e nx : Std.Usize) (t : transcript.Transcript)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest))
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest)))
    (hi : i.val < e.val) (hs : nx.val = i.val + 1)
    (hlen : 2 * nodes.val.length ≤ Usize.max) (hasc : Ascending (toNodes nodes.val))
    (hl : levels.val.length < Usize.max) :
    transcript.Transcript.merkle_levels_loop.body { start := i, «end» := e } t nodes levels
      ⦃ r => LevelsStep t nodes levels nx e r ⦄ := by
  unfold transcript.Transcript.merkle_levels_loop.body
  rw [range_step i e nx hi hs]
  simp only [Aeneas.Std.bind_ok]
  step*
  rw [s_post] at r_post1
  cases r with
  | Err e' =>
    simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 (Or.inl ⟨e', self1, rfl, r_post, r_post1⟩)
  | Ok lv =>
    obtain ⟨pairs, hp, hlv⟩ := r_post1
    simp only [branch_ok, Aeneas.Std.bind_ok]
    step
    step with parents_spec s1 pairs (by rw [s1_post, hlv])
    step*
    exact Or.inr ⟨self1, pairs, nodes1, lv, levels1, rfl, r_post, hp, nodes1_post, hlv,
      levels1_post⟩

/-- **`merkle_levels`' loop**: the statement's `climbLevels` over the levels left. -/
theorem levels_loop_spec (e : Std.Usize) (n : Nat) :
    ∀ (i : Std.Usize) (t : transcript.Transcript) (nodes : alloc.vec.Vec (Std.U64 × hash.Digest))
      (levels : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest))),
      e.val - i.val = n → i.val ≤ e.val → 2 * nodes.val.length ≤ Usize.max →
      Ascending (toNodes nodes.val) → levels.val.length + n ≤ Usize.max →
      ∃ r t', transcript.Transcript.merkle_levels_loop { start := i, «end» := e } t nodes levels =
          ok (r, t') ∧ Frame t t' ∧
        match r with
        | .Ok v => ∃ lvls, Id.run (climbLevels perm n (toNodes nodes.val) (bytes t.proof.val)) =
              some (lvls, toNodes v.1.val, bytes t'.proof.val) ∧
            v.2.val.map (toNodes ·.val) = levels.val.map (toNodes ·.val) ++ lvls.map flatOf
        | .Err _ =>
          Id.run (climbLevels perm n (toNodes nodes.val) (bytes t.proof.val)) = none := by
  induction n with
  | zero =>
    intro i t nodes levels hn hle _ _ _
    refine ⟨.Ok (nodes, levels), t, loop_done _ _ _ ?_, Frame.refl t, [], rfl, by simp⟩
    show transcript.Transcript.merkle_levels_loop.body _ t nodes levels = _
    unfold transcript.Transcript.merkle_levels_loop.body
    rw [range_stop i e (by omega)]
    simp only [Aeneas.Std.bind_ok]
    rfl
  | succ n ih =>
    intro i t nodes levels hn hle hlen hasc hl
    obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i e (by omega)
    obtain ⟨r, hr, hstep⟩ := exists_of_spec
      (levels_body i e s t nodes levels (by omega) hs hlen hasc (by omega))
    unfold transcript.Transcript.merkle_levels_loop
    rcases hstep with ⟨e', t1, rfl, hf, hp⟩ |
      ⟨t1, pairs, nodes1, lv, levels1, rfl, hf, hp, hn1, hlv, hl1⟩
    · refine ⟨_, t1, loop_done _ _ _ hr, hf, ?_⟩
      show _ = none
      rw [climbLevels_succ, hp]
      rfl
    · have hlen1 : 2 * nodes1.val.length ≤ Usize.max := by
        have := pairUp_length hp
        rw [← toNodes_length nodes1.val, hn1, List.length_map]
        rw [toNodes_length] at this
        omega
      have hasc1 : Ascending (toNodes nodes1.val) := by
        rw [hn1]
        exact List.pairwise_map.mpr (pairUp_ascending hp hasc)
      obtain ⟨r, t', hloop, hf', hres⟩ := ih s t1 nodes1 levels1 (by omega) (by omega) hlen1 hasc1
        (by rw [hl1, List.length_append, List.length_singleton]; omega)
      unfold transcript.Transcript.merkle_levels_loop at hloop
      refine ⟨r, t', by rw [loop_cont _ _ _ hr]; exact hloop, hf.trans hf', ?_⟩
      cases r with
      | Err e' =>
        show _ = none
        simp only [climbLevels_succ, hp, Option.bind_some, hn1] at hres ⊢
        rw [hres]
        rfl
      | Ok v =>
        obtain ⟨lvls, hc, hl'⟩ := hres
        refine ⟨pairs :: lvls, ?_, ?_⟩
        · simp only [climbLevels_succ, hp, Option.bind_some, hn1] at hc ⊢
          rw [hc]
          rfl
        · rw [hl', hl1]
          simp [hlv]

/-- **`merkle_levels`**: the statement's `climbLevels`, every level's pairs flat. -/
theorem merkle_levels_spec (t : transcript.Transcript)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest)) (height : Std.Usize)
    (hlen : 2 * nodes.val.length ≤ Usize.max) (hasc : Ascending (toNodes nodes.val)) :
    transcript.Transcript.merkle_levels t nodes height ⦃ p => Frame t p.2 ∧
      match p.1 with
      | .Ok v => ∃ lvls,
          Id.run (climbLevels perm height.val (toNodes nodes.val) (bytes t.proof.val)) =
            some (lvls, toNodes v.1.val, bytes p.2.proof.val) ∧
          v.2.val.map (toNodes ·.val) = lvls.map flatOf
      | .Err _ =>
        Id.run (climbLevels perm height.val (toNodes nodes.val) (bytes t.proof.val)) = none ⦄ := by
  unfold transcript.Transcript.merkle_levels
  step*
  obtain ⟨r, t', hloop, hf, hres⟩ := levels_loop_spec height height.val 0#usize t nodes levels
    rfl (by simp) hlen hasc (by rw [levels_post]; scalar_tac)
  refine spec_of_exists ⟨_, hloop, hf, ?_⟩
  simpa [levels_post] using hres

end VerifierProofs.Transcript.Opening
