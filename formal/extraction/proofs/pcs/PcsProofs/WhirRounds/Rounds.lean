import PcsProofs.Reps
import PcsProofs.Multilinear

/-!
# `whir::fold_rounds`

A round asks the object of rounds for its message, sends the two coefficients
(`add_round_poly` leaves the linear one out), samples the challenge and folds the object at it.
`Rounds` (`Reps.lean`) says the message is the round polynomial's and the fold the tables', so
the loop is the script's `sumcheckBy` on `prodRound` and `prodFold` against the program's plain
sumcheck of degree two: `rounds_loop`, by induction on the rounds left.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open stable_pcs

namespace PcsProofs.WhirRounds

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- What a round of the script sends: the round polynomial's constant and `X²` coefficients. -/
theorem wire_prodRound_getD (st : Array E × Array E) :
    wire none (prodRound st) = [(prodRound st).getD 0 0, (prodRound st).getD 2 0] := by
  unfold prodRound
  rw [Multilinear.sumCoeffs_three]
  rfl

variable {α β : Type}

/-- **`fold_rounds`' loop**: the script's rounds on the tables against the program's plain
sumcheck, a round per turn, the object left standing for the tables folded at the challenges. -/
theorem rounds_loop {T : Type} (inst : whir.FoldRounds T) (done : T → Array E × Array E → Prop)
    (fuel : Nat) (k : Std.Usize) (cs : List (Tree × Nat)) (proof : Bytes) :
    ∀ (n : ℕ) (i : Std.Usize) (ps : PS) (lanes : T) (st : Array E × Array E) (claim : E)
      (kP : List E × E → VerifierProgram α) (kS : List E × (Array E × Array E) → Script β),
      i.val + n = k.val → Rounds inst done n lanes st →
      At fuel ps ((sumcheck claim 3 (List.replicate n none)).bind kP)
        ((sumcheckBy prodRound prodFold (List.replicate n none) st).bind kS) cs proof →
      ∃ ps' lanes' out, whir.fold_rounds_loop inst { start := i, «end» := k } ps lanes =
          ok (ps', lanes') ∧
        out.1.length = n ∧ done lanes' (out.1.foldl prodFold st) ∧
        At fuel ps' (kP out) (kS (out.1, out.1.foldl prodFold st)) cs proof := by
  intro n
  induction n with
  | zero =>
    intro i ps lanes st claim kP kS hi hr h
    refine ⟨ps, lanes, ([], claim), ?_, rfl, hr, h⟩
    have hbody : whir.fold_rounds_loop.body inst { start := i, «end» := k } ps lanes =
        ok (.done (ps, lanes)) := by
      simp only [whir.fold_rounds_loop.body, Keccak256Proofs.range_next_ge i k (by omega),
        Aeneas.Std.bind_ok]
      rfl
    unfold whir.fold_rounds_loop
    exact Keccak256Proofs.Permutation.loop_done _ _ _ hbody
  | succ m ih =>
    intro i ps lanes st claim kP kS hi hr h
    obtain ⟨msg, l1, hmsg, h0, h2, hfold⟩ := hr
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i k (by omega)
    obtain ⟨x, y, hxy⟩ : ∃ x y, msg.val = [x, y] := List.length_eq_two.1 msg.property
    have hx : Array.index_usize msg 0#usize = ok x := by
      rw [Keccak256Proofs.array_index_eq msg 0#usize (by decide), hxy]
      rfl
    have hy : Array.index_usize msg 1#usize = ok y := by
      rw [Keccak256Proofs.array_index_eq msg 1#usize (by decide), hxy]
      rfl
    obtain ⟨coeffs, hcoeffs, hcoeffsv⟩ := Keccak256Proofs.array_as_slice
      (Array.make 3#usize [x, (⟨0#u64, 0#u64, 0#u64⟩ : F192), y])
    obtain ⟨sent, hsentv, hsent⟩ := Transcript.add_round_poly_eq ps coeffs false (by
      show 2 ≤ coeffs.val.length
      rw [hcoeffsv]
      exact (by decide : 2 ≤ 3))
    have hsv : sent.val = [x, y] := by
      rw [hsentv, hcoeffsv]
      rfl
    have hwire : wire none (prodRound st) = es sent.val := by
      rw [wire_prodRound_getD, ← h0, ← h2, hsv, hxy]
      rfl
    have hsl : sent.length = 2 := by
      show sent.val.length = 2
      rw [hsv]
      rfl
    rw [List.replicate_succ, Multilinear.sumcheck_cons, Multilinear.sumcheckBy_cons, hwire,
      ← hsl] at h
    obtain ⟨ps1, hps1, h1⟩ := Transcript.add_scalars_at fuel ps sent _ _ cs proof h
    obtain ⟨c, ps2, hc, hat2⟩ := Transcript.sample_at fuel ps1 _ _ cs proof h1.1
    obtain ⟨l2, hl2, hrounds⟩ := hfold c
    obtain ⟨ps', lanes', out, hloop, hlen, hdone, hat⟩ :=
      ih i' ps2 l2 (prodFold st (toE c)) _ _ _ (by omega) hrounds hat2
    refine ⟨ps', lanes', (toE c :: out.1, out.2), ?_, by simp [hlen], hdone, hat⟩
    have hbody : whir.fold_rounds_loop.body inst { start := i, «end» := k } ps lanes =
        ok (.cont ({ start := i', «end» := k }, ps2, l2)) := by
      simp only [whir.fold_rounds_loop.body, hnext, Aeneas.Std.bind_ok]
      refine (bind_of_eq hmsg _).trans ((bind_of_eq hx _).trans ((bind_of_eq hy _).trans ?_))
      refine (bind_of_eq Field.zero_eq _).trans ((bind_of_eq hcoeffs _).trans ?_)
      refine (bind_of_eq (hsent.trans hps1) _).trans ((bind_of_eq hc _).trans ?_)
      exact (bind_of_eq hl2 _).trans rfl
    unfold whir.fold_rounds_loop at hloop ⊢
    exact (Keccak256Proofs.Permutation.loop_cont _ _ _ hbody).trans hloop

end PcsProofs.WhirRounds
