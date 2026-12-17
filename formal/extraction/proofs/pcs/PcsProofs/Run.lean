import PcsProofs.Defs

/-!
# Where a Rust transcript stands in the statement's run

The statement's honest prover is a script of moves (`Script`, `formal/Statement/Prover/Script.lean`)
run against the verifier's program through the sponge (`runFrom`,
`formal/Statement/Prover/Run.lean`), which returns the proof's bytes from there on. The Rust prover
is a sequence of calls on a `ProverState`. The two meet in one relation, `At`: the Rust transcript
`ps` stands at a point of the run from which the statement's script, against the verifier's
program, completes the proof `proof`. Every theorem about a Rust function that writes to the
transcript has the same shape: from `At` before the function's moves, the function returns, and
`At` holds after them with the same `proof`, the program and the script each at its continuation.
At the end of both, `proof` is what the Rust transcript holds (`At.done`).

`runFrom` returns the same bytes for a run the verifier's program rejects part way as for one that
ends there, and the Rust prover does not stop where a check fails. `runTo` is `runFrom` over
Keccak-f[1600] that also says whether the program reached its end (`runTo_fst`), and `At` asks that
it did: the statement's completeness is what gives that of the honest script.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)

namespace PcsProofs

/-- **`runFrom` over Keccak-f[1600], with whether the verifier's program reached its end**: the
bytes `runFrom` returns, and `true` unless the run stopped at a `fail` or at an opening of a
commitment that was not made. -/
def runTo (fuel : Nat) {α β : Type} :
    VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Option (Bytes × Bool)
  | .ret _, _, _, _ => some ([], true)
  | .fail, _, _, _ => some ([], false)
  | .read k, S, sp, cs =>
    (runTo fuel (k (Script.msgOf S)) (Script.afterSend S)
      (Id.run (absorb perm sp (Script.msgOf S) dsObserve)) cs).map
      fun r ↦ ((Script.msgOf S).toBytes ++ r.1, r.2)
  | .sample k, S, sp, cs =>
    runTo fuel (k (Id.run (squeeze perm sp)).1)
      (Script.afterSample (Id.run (squeeze perm sp)).1 S) (Id.run (squeeze perm sp)).2 cs
  | .grind bits k, S, sp, cs =>
    match Id.run (findNonceM perm bits sp fuel) with
    | none => none
    | some n =>
      (runTo fuel k (Script.afterGrind S) (Id.run (absorbNonce perm sp n)).2 cs).map
        fun r ↦ (n.toBytes ++ r.1, r.2)
  | .commit ht _ row k, S, sp, cs =>
    let tree := Id.run (buildTreeM perm ht (Script.wordOf S))
    (runTo fuel k (Script.afterCommit S)
      (Id.run (absorb perm (Id.run (absorb perm sp (digestHalves tree.root).1 dsObserve))
        (digestHalves tree.root).2 dsObserve)) (cs ++ [(tree, row)])).map
      fun r ↦ (digestBytes tree.root ++ r.1, r.2)
  | .query i positions k, S, sp, cs =>
    match cs[i]? with
    | none => some ([], false)
    | some (tree, row) =>
      (runTo fuel (k (positions.map fun q ↦ tree.word (q % 2 ^ tree.height)))
        (Script.afterQuery (positions.map fun q ↦ tree.word (q % 2 ^ tree.height)) S) sp cs).map
        fun r ↦ (r.1 ++ tree.openingBytes row positions, r.2)

/-- **`runTo`'s bytes are `runFrom`'s.** -/
theorem runTo_fst (fuel : Nat) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (sp : Sponge) (cs : List (Tree × Nat)) :
    (runTo fuel P S sp cs).map Prod.fst = Id.run (runFrom perm fuel P S sp cs) := by
  induction P generalizing S sp cs with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    have h := ih (Script.msgOf S) (Script.afterSend S)
      (Id.run (absorb perm sp (Script.msgOf S) dsObserve)) cs
    show Option.map Prod.fst (Option.map _ _) = Option.map _ (Id.run (runFrom perm fuel _ _ _ cs))
    rw [Option.map_map]
    refine Eq.trans ?_ (congrArg (Option.map _) h)
    rw [Option.map_map]
    rfl
  | sample k ih => exact ih _ _ _ _
  | grind bits k ih =>
    show Option.map Prod.fst (runTo fuel (.grind bits k) S sp cs) =
      (match Id.run (findNonceM perm bits sp fuel) with
        | none => none
        | some n => Option.map _ (Id.run (runFrom perm fuel k (Script.afterGrind S)
            (Id.run (absorbNonce perm sp n)).2 cs)))
    rw [runTo]
    cases Id.run (findNonceM perm bits sp fuel) with
    | none => rfl
    | some n =>
      show Option.map Prod.fst (Option.map _ _) = Option.map _ _
      rw [← ih, Option.map_map, Option.map_map]
      rfl
  | commit ht w row k ih =>
    show Option.map Prod.fst (Option.map _ _) = Option.map _ (Id.run (runFrom perm fuel k _ _ _))
    rw [← ih, Option.map_map, Option.map_map]
    rfl
  | query i positions k ih =>
    rw [runTo, runFrom]
    cases cs[i]? with
    | none => rfl
    | some tr =>
      obtain ⟨tree, row⟩ := tr
      show Option.map Prod.fst (Option.map _ _) = Option.map _ _
      rw [Option.map_map]
      refine Eq.trans ?_ (congrArg (Option.map _) (ih _ _ _ _))
      rw [Option.map_map]
      rfl

/-- **The Rust transcript `ps` stands where the script `S`, against the program `P` and the trees
`cs`, completes the proof `proof`**, a ground challenge possibly waiting: its sponge stands for a
statement's sponge from which the run reaches the program's end, and `proof` is what `ps` sent,
what the run writes, and the openings `ps` holds. The proof fits a `usize`, and so does what `ps`
sent and the run writes with one byte for each opening `ps` holds: the model's `Vec` holds no
more, and an opening of at least one byte, which the run writes, leaves room for itself. -/
def AtG (fuel : Nat) (ps : PS) {α β : Type} (P : VerifierProgram α) (S : Script β)
    (cs : List (Tree × Nat)) (proof : Bytes) : Prop :=
  ∃ sp rest, FsIs ps.fs sp ∧ runTo fuel P (some S) sp cs = some (rest, true) ∧
    proof = bytes ps.proof.val ++ rest ++ openingsOf ps ∧
    proof.length < Usize.max ∧
    (bytes ps.proof.val ++ rest).length + ps.openings.val.length < Usize.max

/-- **The end theorems' fit gives `AtG`'s**: the finished proof with one byte for each opening
the transcript holds fits a `usize`, so the proof does, and so does what precedes the openings
with those bytes. A coercion, so that a proof of the first stands where `AtG` asks the second. -/
instance fitCoe {ps : PS} {rest : Bytes} :
    Coe ((bytes ps.proof.val ++ rest ++ openingsOf ps).length + ps.openings.val.length < Usize.max)
      ((bytes ps.proof.val ++ rest ++ openingsOf ps).length < Usize.max ∧
        (bytes ps.proof.val ++ rest).length + ps.openings.val.length < Usize.max) where
  coe h := by
    rw [List.length_append] at h
    exact ⟨by rw [List.length_append]; omega, by omega⟩

/-- **`AtG` with no ground challenge waiting**, which is where the transcript may absorb: between
a grind and the challenge after it the Rust sponge refuses a scalar. -/
def At (fuel : Nat) (ps : PS) {α β : Type} (P : VerifierProgram α) (S : Script β)
    (cs : List (Tree × Nat)) (proof : Bytes) : Prop :=
  AtG fuel ps P S cs proof ∧ ps.fs.ground = none

/-- **At the end of both, the proof is what the Rust transcript holds.** -/
theorem AtG.done {fuel : Nat} {ps : PS} {α β : Type} {a : α} {b : β} {cs : List (Tree × Nat)}
    {proof : Bytes} (h : AtG fuel ps (.ret a) (.ret b) cs proof) : proofOf ps = proof := by
  obtain ⟨sp, rest, -, hrun, rfl, -, -⟩ := h
  simp only [runTo, Option.some.injEq, Prod.mk.injEq, and_true] at hrun
  subst hrun
  simp [proofOf]

end PcsProofs
