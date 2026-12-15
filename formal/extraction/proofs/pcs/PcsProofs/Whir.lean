import PcsProofs.Merkle
import PcsProofs.Ntt
import PcsProofs.WhirInduce
import PcsProofs.WhirLanes

/-!
# `whir.rs`: the commitments and the levels

The WHIR prover, against the statement's (`formal/Statement/Prover/Whir.lean`).

* The commitments. `commit` encodes the stack's lanes and hashes a leaf per domain point: the
  oracle it returns stands for the statement's tree of the stack's level-0 word
  (`stackWordFast`). `commit_ext` does the same for a deeper level's `E` lanes, three `K` words
  each (`levelWordFast`). `ProverData`'s `row`, `block_len`, `root` and `open` read an oracle.
* The tables. `fold_pairs` is `foldPairsA` and `dot_par` is `dotA`, both on the pool.
* The rounds. `Dense` stands for its two tables (`dense_rounds`), and `fold_rounds` is the
  script's `foldRoundsA` against the program's plain sumcheck, for any object of rounds
  (`Rounds`, `Reps.lean`).
* The queries. `sample_queries` is the program's `sampleQueries`, which the script follows.
* The levels. `open` is the script's `levelsA` against the program's `whirLevels`, from level
  0's rounds and the stack's oracle to the end of both.

The level loop glues the queries' weights as `induce_basis` of `λ^(q+2)`, where the statement
scales `queryTableA` of `λ^q` by `λ²` (`glueTablesA`): the table is linear in its weights.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.Whir

/-! ## The tables -/

/-- **`fold_pairs` is `foldPairsA`.** -/
theorem fold_pairs_spec (x : Slice F192) (r : F192) :
    ∃ v, whir.fold_pairs x r = ok v ∧ tableE v.val = foldPairsA (toE r) (tableE x.val) := by
  sorry

/-- **`dot_par` is `dotA`**, on slices as long as each other. -/
theorem dot_par_spec (a b : Slice F192) (h : a.length = b.length) :
    ∃ c, whir.dot_par a b = ok c ∧ toE c = dotA (tableE a.val) (tableE b.val) := by
  sorry

/-! ## A committed oracle -/

/-- **`row` is the row the proof carries**: the last `row` words of the statement's. -/
theorem row_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row)
    (q : Std.Usize) (hq : q.val < 2 ^ t.height) :
    ∃ s, whir.ProverData.row d q = ok s ∧
      ks s.val = (t.word q.val).drop ((t.word q.val).length - row) := by
  sorry

/-- **`block_len` is the tree's leaf count.** -/
theorem block_len_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row) :
    ∃ n, whir.ProverData.block_len d = ok n ∧ n.val = 2 ^ t.height := by
  sorry

/-- **`root` is the statement's root.** -/
theorem root_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row) :
    ∃ r, whir.ProverData.root d = ok r ∧ VerifierProofs.toDigest r = t.root := by
  sorry

/-- **`open` is the statement's pruned opening** at positions inside the tree. -/
theorem open_data_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row)
    (queries : Slice Std.Usize) (hq : ∀ q ∈ queries.val, q.val < 2 ^ t.height) :
    ∃ v, whir.ProverData.open d queries = ok v ∧
      bytes v.val = t.openingBytes row (nats queries.val) := by
  sorry

/-! ## The commitments -/

/-- **`commit` returns the oracle of the stack's level-0 word**: of `lanes` whole lanes of a
stack of `2^log_n` words, in the admissible window, the statement's tree of `stackWordFast` at
height `log_n - 6 + log_inv_rate`, the proof carrying `lanes` words a row. -/
theorem commit_spec (h64 : System.Platform.numBits = 64) (message : Slice F64)
    (log_n log_inv_rate : Std.Usize) (lanes : Nat)
    (hadm : Whir.Admissible log_n.val log_inv_rate.val)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hlen : message.length = lanes * 2 ^ (log_n.val - Whir.initialFold)) :
    ∃ d, whir.commit message log_n log_inv_rate = ok d ∧
      DataIs d (treeOf (log_n.val - Whir.initialFold + log_inv_rate.val)
        (stackWordFast log_n.val log_inv_rate.val (stackOf log_n.val message.val))) lanes := by
  sorry

/-- **`commit_ext` returns the oracle of a deeper level's word**: of a message of
`2^log_msg_cols` rows of `2^log_lanes` lanes, the statement's tree of `levelWordFast` at height
`log_msg_cols + log_inv_rate`, the proof carrying the whole row of three words a lane. -/
theorem commit_ext_spec (h64 : System.Platform.numBits = 64) (message : Slice F192)
    (log_msg_cols log_lanes log_inv_rate : Std.Usize)
    (hlen : message.length = 2 ^ (log_msg_cols.val + log_lanes.val))
    (hdim : log_msg_cols.val + log_inv_rate.val ≤ 63) (hlanes : log_lanes.val ≤ Whir.initialFold)
    (hfit : 3 * 2 ^ (log_msg_cols.val + log_inv_rate.val + log_lanes.val) ≤ 2 ^ 48) :
    ∃ d, whir.commit_ext message log_msg_cols log_lanes log_inv_rate = ok d ∧
      DataIs d (treeOf (log_msg_cols.val + log_inv_rate.val)
        (levelWordFast log_msg_cols.val log_lanes.val log_inv_rate.val (tableE message.val)))
        (3 * 2 ^ log_lanes.val) := by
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

/-! ## The levels -/

/-- **`open` is the script's levels against the program's**: from level 0's rounds, which stand
for the weight table `w` and the polynomial table `p` of the stack, and the stack's oracle, the
only commitment so far, the Rust runs every level of the ladder, and the proof its transcript
holds at the end is the one the statement's run completes. -/
theorem open_at (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (h64 : System.Platform.numBits = 64) (ps : PS)
    (config : verifier.whir.WhirConfig) (level0 : whir_lanes.LaneRounds)
    (committed : whir.ProverData) (μ R : Nat) (levels : List Whir.Level) (w p : Array E)
    (tree : Tree) (lanes : Nat) (laneFolds : Nat) (basis : List E → E) (s : WhirState)
    (proof : Bytes) (hladder : Whir.ladder μ R = some levels)
    (hconfig : VerifierProofs.toLevels config.folds.val config.log_inv_rates.val
      config.queries.val = levels)
    (hcount : config.folds.length = config.log_inv_rates.length ∧
      config.queries.length = config.folds.length)
    (hdata : DataIs committed tree lanes) (hw : w.size = 2 ^ μ) (hp : p.size = 2 ^ μ)
    (hrounds : Rounds laneRounds LaneDone Whir.initialFold level0 (w, p))
    (hclaims : s.alphas = [])
    (h : At fuel ps (whirLevels μ laneFolds basis 0 levels s) (levelsA μ levels w p)
      [(tree, lanes)] proof) :
    ∃ ps', whir.open ps config level0 committed = ok ps' ∧ proofOf ps' = proof := by
  sorry

end PcsProofs.Whir
