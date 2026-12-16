import PcsProofs.Reps

/-!
# `fiat_shamir_prover::merkle`: the opening a proof carries

`merkle::open` writes the pruned opening of a set of positions, the tokens in the order the
verifier reads them, last first: the statement's `Tree.openingBytes`
(`formal/Statement/Prover/Run.lean`). It takes the tree as two closures, a node by level and
index and a row by position, so its theorem is stated at the closures `MerkleTree::open` hands
it (`crates/stable_prover/pcs/src/merkle.rs`), the only ones on the prover's path: the node is
the Rust tree's, and the row the caller's row, word by word.

`hash_to_scalars`, a root as the two scalars it is bound as, is the statement's `digestHalves`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.MerkleOpen

/-- **A digest's two scalars are its halves** (`digestHalves`). -/
theorem hash_to_scalars_spec (root : Array Std.U8 32#usize) :
    ∃ a, fiat_shamir_prover.merkle.hash_to_scalars scalar root = ok a ∧
      es a.val = [(digestHalves (VerifierProofs.toDigest root)).1,
        (digestHalves (VerifierProofs.toDigest root)).2] := by
  sorry

/-- **`merkle::open`, at the closures of `MerkleTree::open`, is the statement's pruned
opening**: of the tree `t` the Rust tree stands for, the proof carrying `width` words a row, at
positions inside the tree, when the caller's `row` gives the last `width` words of each of the
statement's rows. -/
theorem open_spec {T1 : Type} (inst : core.ops.function.Fn T1 Std.Usize (Slice F64))
    (m : merkle.MerkleTree) (row : T1) (positions : Slice Std.Usize) (t : Tree) (width : Nat)
    (n : Std.Usize) (hn : n.val = 2 ^ t.height) (htree : TreeIs m t)
    (hrow : ∀ q : Std.Usize, q.val < 2 ^ t.height → ∃ s, inst.call row q = ok s ∧
      ks s.val = (t.word q.val).drop ((t.word q.val).length - width))
    (hpos : ∀ q ∈ positions.val, q.val < 2 ^ t.height) :
    ∃ v, fiat_shamir_prover.merkle.open
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F64)
            (merkle.MerkleTree.open.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared0F64U64
              inst)))
        (merkle.MerkleTree.open.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeArrayU832 inst)
        (merkle.MerkleTree.open.closure_1.Insts.CoreOpsFunctionFnTupleUsizeMapIterF64closure inst)
        n positions m row = ok v ∧
      bytes v.val = t.openingBytes width (nats positions.val) := by
  sorry

end PcsProofs.MerkleOpen
