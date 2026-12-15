import PcsProofs.Reps
import PcsProofs.Multilinear
import PcsProofs.Lanes

/-!
# `whir.rs`: the fold rounds and the queries

* The tables. `fold_pairs` is `foldPairsA` and `dot_par` is `dotA`, both on the pool.
* The rounds. `Dense` stands for its two tables (`dense_rounds`), and `fold_rounds` is the
  script's `foldRoundsA` against the program's plain sumcheck of degree two, for any object of
  rounds (`Rounds`, `Reps.lean`): level 0's, on the weight's terms, and a deeper level's.
* The queries. `sample_queries` is the program's `sampleQueries`, which the script follows.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.WhirRounds

/-! ## The tables -/

/-- **`fold_pairs` is `foldPairsA`.** -/
theorem fold_pairs_spec (x : Slice F192) (r : F192) :
    ∃ v, whir.fold_pairs x r = ok v ∧ tableE v.val = foldPairsA (toE r) (tableE x.val) := by
  sorry

/-- **`dot_par` is `dotA`**, on slices as long as each other. -/
theorem dot_par_spec (a b : Slice F192) (h : a.length = b.length) :
    ∃ c, whir.dot_par a b = ok c ∧ toE c = dotA (tableE a.val) (tableE b.val) := by
  sorry

/-! ## The rounds -/

/-- **`Dense` stands for its two tables**, of one size, with any number of rounds to go. -/
theorem dense_rounds (k : Nat) (d : whir.Dense) (st : Array E × Array E) (hd : DenseIs d st)
    (hsize : st.1.size = st.2.size) : Rounds denseRounds DenseIs k d st := by
  sorry

variable {α β : Type}

/-- **`fold_rounds` is the script's fold rounds against the program's plain sumcheck**: `k`
rounds, each the round polynomial's constant and `X²` coefficients then its challenge, the
object left standing for the tables folded at the challenges. -/
theorem fold_rounds_at {T : Type} (inst : whir.FoldRounds T)
    (done : T → Array E × Array E → Prop) (fuel : Nat) (ps : PS) (lanes : T)
    (level k : Std.Usize) (st : Array E × Array E) (claim : E)
    (hr : Rounds inst done k.val lanes st) (kP : List E × E → VerifierProgram α)
    (kS : Array E × Array E → Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((sumcheck claim 3 (List.replicate k.val none)).bind kP)
      ((foldRoundsA k.val st.1 st.2).bind kS) cs proof) :
    ∃ ps' lanes' out, whir.fold_rounds inst ps lanes level k = ok (ps', lanes') ∧
      out.1.length = k.val ∧ done lanes' (out.1.foldl prodFold st) ∧
      At fuel ps' (kP out) (kS (out.1.foldl prodFold st)) cs proof := by
  sorry

/-! ## The queries -/

/-- **`sample_queries` is the program's `sampleQueries`**, which the script follows: `count`
positions in a block of `2^depth` rows, the ground challenge of the grind before it the first
sample. -/
theorem sample_queries_at (fuel : Nat) (ps : PS) (block_len count : Std.Usize) (depth : Nat)
    (hblock : block_len.val = 2 ^ depth) (hdepth : 0 < depth ∧ depth < 64)
    (hcount : 0 < count.val) (kP : List Nat → VerifierProgram α) (kS : List Nat → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : AtG fuel ps ((sampleQueries depth count.val).bind kP)
      ((Script.follow (sampleQueries depth count.val)).bind kS) cs proof) :
    ∃ queries ps', whir.sample_queries ps block_len count = ok (queries, ps') ∧
      queries.length = count.val ∧ (∀ q ∈ queries.val, q.val < 2 ^ depth) ∧
      At fuel ps' (kP (nats queries.val)) (kS (nats queries.val)) cs proof := by
  sorry

end PcsProofs.WhirRounds
