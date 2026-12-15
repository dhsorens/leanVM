import PcsProofs.Merkle
import PcsProofs.Ntt

/-!
# `whir.rs`: the commitments

The WHIR prover's commitments, against the statement's committed words
(`formal/Statement/Prover/Ntt.lean`) and their trees (`formal/Statement/Prover/Run.lean`).

`commit` encodes the stack's lanes and hashes a leaf per domain point: the oracle it returns
stands for the statement's tree of the stack's level-0 word (`stackWordFast`), the proof carrying
only the lanes that hold data. `commit_ext` does the same for a deeper level's `E` lanes, three
`K` words each (`levelWordFast`). `ProverData`'s `row`, `block_len`, `root` and `open` read an
oracle (`DataIs`, `Reps.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.WhirCommit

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

end PcsProofs.WhirCommit
