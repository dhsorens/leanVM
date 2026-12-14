import VerifierProofs.Whir.Defs

/-!
# The statement's run, for the WHIR levels

Facts about the statement's run of a verifier program (`runV`) that the Rust's arithmetic rests
on and the transcript layer's theorems do not state: a program that opens no commitment leaves the
recorded openings alone (`NoQuery`, `runV_openings`); `sampleChallenges`, `readScalars` and
`sumcheck` return as many values as asked (`runV_sampleChallenges_length`,
`runV_readScalars_length`, `runV_sumcheck_length`); and an opening returns a row per position,
each as wide as the commitment's leaves (`runV_queryOpenings`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Whir

/-! ### What a Rust transcript's state holds -/

theorem toVState_openings_length (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) :
    (toVState roots t).read.openings.length = t.read.openings.length := by
  simp [toVState, toRead]

theorem toVState_roots (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) :
    (toVState roots t).roots = roots := rfl

/-! ### The run of a program then another -/

/-- The run of `require`: the state unchanged where the condition holds, a rejection otherwise. -/
theorem runV_require (c : Prop) [Decidable c] (s : VerifierProgramState) :
    runV (VerifierProgram.require c) s = if c then some ((), s) else none := by
  unfold VerifierProgram.require
  split <;> simp

/-- A program that opens no commitment. -/
def NoQuery {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoQuery (k x)
  | .sample k => ∀ x, NoQuery (k x)
  | .grind _ k => NoQuery k
  | .commit _ _ _ k => NoQuery k
  | .query _ _ _ => False

/-- A program that opens nothing, then others that open nothing, opens nothing. -/
theorem NoQuery.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoQuery p) (hf : ∀ a, NoQuery (f a)) : NoQuery (p >>= f) := by
  show NoQuery (p.bind f)
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit h w r k ih => exact ih hp
  | query i ps k ih => exact hp.elim

/-- A program that opens no commitment leaves the recorded openings as they were. -/
theorem runV_openings {α : Type} {p : VerifierProgram α} (hp : NoQuery p)
    {s s' : VerifierProgramState} {a : α} (h : runV p s = some (a, s')) :
    s'.read.openings = s.read.openings := by
  induction p generalizing s with
  | ret a =>
    simp only [runV, Protocol.Compile.run, Id.run, pure] at h
    cases h; rfl
  | fail => simp [runV, Protocol.Compile.run, Id.run, pure] at h
  | read k ih =>
    simp only [runV, Protocol.Compile.run] at h
    split at h
    · exact (ih _ (hp _) h).trans rfl
    · simp [Id.run, pure] at h
  | sample k ih =>
    simp only [runV, Protocol.Compile.run] at h
    exact (ih _ (hp _) h).trans rfl
  | grind b k ih =>
    simp only [runV, Protocol.Compile.run] at h
    split at h
    · simp only [Id.run, Bind.bind, pure] at h
      split at h
      · exact (ih hp h).trans rfl
      · simp at h
    · simp [Id.run, pure] at h
  | commit hh w r k ih =>
    simp only [runV, Protocol.Compile.run] at h
    split at h
    · exact (ih hp h).trans rfl
    · simp [Id.run, pure] at h
  | query i ps k ih => exact hp.elim

/-! ### Programs that open nothing -/

theorem NoQuery.pure {α : Type} (a : α) : NoQuery (pure a : VerifierProgram α) := trivial

theorem NoQuery.readScalar : NoQuery VerifierProgram.readScalar := fun _ ↦ trivial

theorem NoQuery.sampleChallenge : NoQuery VerifierProgram.sampleChallenge := fun _ ↦ trivial

theorem NoQuery.readScalars : ∀ n, NoQuery (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => NoQuery.bind NoQuery.readScalar fun _ ↦
      NoQuery.bind (NoQuery.readScalars n) fun _ ↦ trivial

theorem NoQuery.sampleChallenges : ∀ n, NoQuery (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => NoQuery.bind NoQuery.sampleChallenge fun _ ↦
      NoQuery.bind (NoQuery.sampleChallenges n) fun _ ↦ trivial

theorem NoQuery.grindProofOfWork (bits : Nat) : NoQuery (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

theorem NoQuery.readCommitment (height width row : Nat) :
    NoQuery (VerifierProgram.readCommitment height width row) := trivial

theorem NoQuery.sumcheckRoundPoly (count : Nat) (claim : E) (eq : Option E) :
    NoQuery (sumcheckRoundPoly count claim eq) := by
  cases eq with
  | none => exact NoQuery.bind NoQuery.readScalar fun _ ↦
      NoQuery.bind (NoQuery.readScalars _) fun _ ↦ trivial
  | some e => exact NoQuery.bind (NoQuery.readScalars _) fun _ ↦ trivial

theorem NoQuery.sumcheck (count : Nat) : ∀ (eqs : List (Option E)) (claim : E),
    NoQuery (sumcheck claim count eqs)
  | [], _ => trivial
  | eq :: eqs, claim => NoQuery.bind (NoQuery.sumcheckRoundPoly count claim eq) fun _ ↦
      NoQuery.bind NoQuery.sampleChallenge fun _ ↦
      NoQuery.bind (NoQuery.sumcheck count eqs _) fun _ ↦ trivial

theorem NoQuery.sampleQueriesAux (depth : Nat) : ∀ fuel remaining,
    NoQuery (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold LeanVM.Protocol.Verifier.sampleQueriesAux
    split
    · trivial
    · exact NoQuery.bind NoQuery.sampleChallenge fun _ ↦
        NoQuery.bind (NoQuery.sampleQueriesAux depth fuel _) fun _ ↦ trivial

theorem NoQuery.sampleQueries (depth count : Nat) : NoQuery (sampleQueries depth count) :=
  NoQuery.sampleQueriesAux depth count count

/-! ### What a run returns -/

/-- A program whose run returns, then another: the other's run from the state it leaves. -/
theorem runV_some_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s s' : VerifierProgramState} {a : α} (h : runV p s = some (a, s')) :
    runV (p >>= f) s = runV (f a) s' := by
  rw [runV_bind, h]; rfl

/-- A program whose run rejects, then another: a rejection. -/
theorem runV_none_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s : VerifierProgramState} (h : runV p s = none) : runV (p >>= f) s = none := by
  rw [runV_bind, h]; rfl

/-- The statement's `sampleChallenges n` returns `n` challenges. -/
theorem runV_sampleChallenges_length : ∀ (n : Nat) {s s' : VerifierProgramState} {l : List E},
    runV (VerifierProgram.sampleChallenges n) s = some (l, s') → l.length = n
  | 0, s, s', l, h => by
    rw [show VerifierProgram.sampleChallenges 0 = .ret [] from rfl, runV_ret] at h
    cases h; rfl
  | n + 1, s, s', l, h => by
    rw [show VerifierProgram.sampleChallenges (n + 1) = (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges n >>= fun xs ↦ .ret (x :: xs)) from rfl, runV_bind] at h
    cases h1 : runV VerifierProgram.sampleChallenge s with
    | none => simp [h1] at h
    | some r1 =>
      simp only [h1, Option.bind_some, runV_bind] at h
      cases h2 : runV (VerifierProgram.sampleChallenges n) r1.2 with
      | none => simp [h2] at h
      | some r2 =>
        obtain ⟨l2, s2⟩ := r2
        simp only [h2, Option.bind_some, runV_ret, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, runV_sampleChallenges_length n h2]

/-- The statement's `readScalars n` returns `n` scalars. -/
theorem runV_readScalars_length : ∀ (n : Nat) {s s' : VerifierProgramState} {l : List E},
    runV (VerifierProgram.readScalars n) s = some (l, s') → l.length = n
  | 0, s, s', l, h => by
    rw [show VerifierProgram.readScalars 0 = .ret [] from rfl, runV_ret] at h
    cases h; rfl
  | n + 1, s, s', l, h => by
    rw [show VerifierProgram.readScalars (n + 1) = (VerifierProgram.readScalar >>= fun x ↦
      VerifierProgram.readScalars n >>= fun xs ↦ .ret (x :: xs)) from rfl, runV_bind] at h
    cases h1 : runV VerifierProgram.readScalar s with
    | none => simp [h1] at h
    | some r1 =>
      simp only [h1, Option.bind_some, runV_bind] at h
      cases h2 : runV (VerifierProgram.readScalars n) r1.2 with
      | none => simp [h2] at h
      | some r2 =>
        obtain ⟨l2, s2⟩ := r2
        simp only [h2, Option.bind_some, runV_ret, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, runV_readScalars_length n h2]

/-- The statement's `sumcheck` returns a challenge per round. -/
theorem runV_sumcheck_length (count : Nat) : ∀ (eqs : List (Option E)) (claim : E)
    {s s' : VerifierProgramState} {r : List E × E},
    runV (sumcheck claim count eqs) s = some (r, s') → r.1.length = eqs.length
  | [], claim, s, s', r, h => by
    rw [show sumcheck claim count [] = .ret ([], claim) from rfl, runV_ret] at h
    cases h; rfl
  | eq :: eqs, claim, s, s', r, h => by
    rw [show sumcheck claim count (eq :: eqs) = (sumcheckRoundPoly count claim eq >>= fun message ↦
      VerifierProgram.sampleChallenge >>= fun challenge ↦
      sumcheck (polyEval message challenge) count eqs >>= fun p ↦
      .ret (challenge :: p.1, p.2)) from rfl, runV_bind] at h
    cases h1 : runV (sumcheckRoundPoly count claim eq) s with
    | none => simp [h1] at h
    | some r1 =>
      simp only [h1, Option.bind_some, runV_bind] at h
      cases h2 : runV VerifierProgram.sampleChallenge r1.2 with
      | none => simp [h2] at h
      | some r2 =>
        simp only [h2, Option.bind_some] at h
        cases h3 : runV (sumcheck (polyEval r1.1 r2.1) count eqs) r2.2 with
        | none => simp [h3] at h
        | some r3 =>
          simp only [h3, Option.bind_some, runV_ret, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, List.length_cons, runV_sumcheck_length count eqs _ h3]

/-! ### An opening's rows -/

theorem takeWords_length : ∀ (n : Nat) {b b' : Bytes} {ws : List K},
    takeWords n b = some (ws, b') → ws.length = n
  | 0, b, b', ws, h => by
    simp only [takeWords, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, b, b', ws, h => by
    simp only [takeWords, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨w, b1, -, ws1, b2, h2, rfl, -⟩ := h
    rw [List.length_cons, takeWords_length n h2]

theorem takeRowBack_length {n : Nat} {b b' : Bytes} {ws : List K}
    (h : takeRowBack n b = some (ws, b')) : ws.length = n := by
  simp only [takeRowBack, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨row, rest, -, ws1, b2, h2, rfl, -⟩ := h
  exact takeWords_length n h2

/-- The leaves `openWith` reads: one per position, in order, each `width` words. -/
theorem leaves_fold (width row : Nat) (hrow : row ≤ width) : ∀ (distinct : List Nat)
    (acc : List (Nat × List K)) (bytes : Bytes) (leaves : List (Nat × List K)) (rest : Bytes),
    distinct.foldlM (m := Option) (init := (acc, bytes)) (fun (p : List (Nat × List K) × Bytes) q ↦
      (takeRowBack row p.2).map fun (wb : List K × Bytes) ↦
        (p.1 ++ [(q, List.replicate (width - row) 0 ++ wb.1)], wb.2)) = some (leaves, rest) →
    (∀ l ∈ acc, l.2.length = width) →
    leaves.map (·.1) = acc.map (·.1) ++ distinct ∧ ∀ l ∈ leaves, l.2.length = width
  | [], acc, bytes, leaves, rest, h, hacc => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨by simp, hacc⟩
  | q :: distinct, acc, bytes, leaves, rest, h, hacc => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists] at h
    obtain ⟨acc1, bytes1, ⟨ws, b1, hws, heq⟩, hrest⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hkeys, hall⟩ := leaves_fold width row hrow distinct _ _ leaves rest hrest (by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hacc l hl
      · simp only [List.mem_singleton] at hl
        subst hl
        simp only [List.length_append, List.length_replicate, takeRowBack_length hws]
        omega)
    exact ⟨by simp [hkeys], hall⟩

/-- What `openWith` returns where it accepts: an opening per position, each leaf `width` words. -/
theorem openWith_shape (root : Digest256) (height width row : Nat) (positions : List Nat)
    (bytes rest : Bytes) (openings : List Opening) (hrow : row ≤ width)
    (h : Id.run (openWith perm root height width row positions bytes) = some (openings, rest)) :
    openings.length = positions.length ∧ ∀ o ∈ openings, o.leaf.length = width := by
  simp only [openWith] at h
  split at h
  · simp [Id.run, pure] at h
  · rename_i leaves bytes1 hleaves
    obtain ⟨hkeys, hall⟩ := leaves_fold width row hrow _ [] bytes leaves bytes1 hleaves (by simp)
    simp only [Id.run, Bind.bind, pure] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨by simp, ?_⟩
        intro o ho
        simp only [List.mem_map] at ho
        obtain ⟨q, hq, rfl⟩ := ho
        have hmem : q ∈ leaves.map (·.1) := by
          rw [hkeys]
          simpa [List.mem_mergeSort, List.mem_eraseDups] using hq
        obtain ⟨l, hl, hlq⟩ := List.mem_map.mp hmem
        cases hf : List.find? (fun x ↦ decide (x.1 = q)) leaves with
        | none =>
          have := List.find?_eq_none.mp hf l hl
          simp [hlq] at this
        | some l' =>
          simpa using hall l' (List.mem_of_find?_eq_some hf)
      · simp at h

/-- What the statement's `queryOpenings` returns where it accepts: a row per position, each as
wide as the commitment's leaves, and one more opening recorded. -/
theorem runV_queryOpenings {i : Nat} {positions : List Nat} {s s' : VerifierProgramState}
    {rows : List (List K)} {root : Digest256} {height width row : Nat}
    (h : runV (VerifierProgram.queryOpenings i positions) s = some (rows, s'))
    (hroot : s.roots[i]? = some (root, height, width, row)) (hrow : row ≤ width) :
    rows.length = positions.length ∧ (∀ r ∈ rows, r.length = width) ∧
      s'.read.openings.length = s.read.openings.length + 1 := by
  simp only [runV, VerifierProgram.queryOpenings, Protocol.Compile.run, hroot] at h
  simp only [Id.run, Bind.bind] at h
  split at h
  · rename_i openings rest hopen
    obtain ⟨hlen, hall⟩ := openWith_shape root height width row positions s.proof rest openings
      hrow hopen
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simpa using hlen, ?_, by simp⟩
    intro r hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
    exact hall o ho
  · simp [pure] at h

end VerifierProofs.Whir
