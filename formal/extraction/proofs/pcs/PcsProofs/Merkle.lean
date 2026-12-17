import PcsProofs.MerkleOpen
import PcsProofs.PoolSpec

/-!
# `merkle.rs`: the committer's Merkle tree

The leaf hasher and the tree, against the statement's tree of a matrix (`buildTreeM`,
`formal/Statement/Prover/Run.lean`) over Keccak-f[1600].

* `LeafHasher::hash` gives the digest of each row behind its leading zeros, which is the
  statement's leaf digest of a row of `leaf_words` words whose last `row_words` are the row
  (`leafDigestsM`). The hasher absorbs the zeros' whole blocks once, for every leaf.
* `MerkleTree::from_leaves` is `levelsM`: each level the pairs of the one below hashed, up to
  the root.
* `root` and `open` read the tree: the statement's `Tree.root` and `Tree.openingBytes`.

The hasher and the tree hash many leaves at a time through `keccak256`'s batched entry points,
which are not extracted: the patches that give these two functions bodies route a leaf at a time
through the one-state hash, which `Keccak256Proofs` proves.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.Merkle

/-- `LeafHasher::new` returns for a row that fits its leaf. -/
theorem leaf_hasher_new_spec (row_words leaf_words : Std.Usize) (hrow : 0 < row_words.val)
    (hle : row_words.val ≤ leaf_words.val) (hfit : 8 * leaf_words.val ≤ Usize.max) :
    ∃ h, merkle.LeafHasher.new row_words leaf_words = ok h := by
  sorry

/-- **`LeafHasher::hash` gives the statement's leaf digests**: digest `q` is Keccak-256 of the
leaf of `leaf_words` words, zeros then row `q` of `rows`. -/
theorem leaf_hash_spec (row_words leaf_words : Std.Usize) (h : merkle.LeafHasher)
    (hnew : merkle.LeafHasher.new row_words leaf_words = ok h) (rows : Slice F64)
    (out : Slice (Array Std.U8 32#usize)) (hlen : rows.length = out.length * row_words.val) :
    ∃ out', merkle.LeafHasher.hash h rows out = ok out' ∧ out'.length = out.length ∧
      out'.val.map VerifierProofs.toDigest = (List.range out.length).map fun q ↦
        Id.run (keccak256With perm
          ((List.replicate (leaf_words.val - row_words.val) (0 : K) ++
            ks ((rows.val.drop (q * row_words.val)).take row_words.val)).flatMap K.toBytes)) := by
  sorry

/-- **`MerkleTree::from_leaves` is the statement's levels** over `2^height` leaf digests. -/
theorem from_leaves_spec (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (height : Nat)
    (hlen : leaves.length = 2 ^ height) :
    ∃ m, merkle.MerkleTree.from_leaves leaves = ok m ∧
      m.levels.val.map (fun l ↦ l.val.map VerifierProofs.toDigest) =
        (Id.run (levelsM perm height (leaves.val.map VerifierProofs.toDigest).toArray)).map
          Array.toList := by
  sorry

/-- **A tree built of a matrix's leaf digests stands for the statement's tree of the matrix.** -/
theorem tree_is_of_leaves (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (height : Nat)
    (word : Word) (m : merkle.MerkleTree)
    (hleaves : (leaves.val.map VerifierProofs.toDigest).toArray =
      Id.run (leafDigestsM perm height word))
    (hm : merkle.MerkleTree.from_leaves leaves = ok m) : TreeIs m (treeOf height word) := by
  sorry

/-- **`root` is the statement's root.** -/
theorem root_spec (m : merkle.MerkleTree) (t : Tree) (h : TreeIs m t) :
    ∃ r, merkle.MerkleTree.root m = ok r ∧ VerifierProofs.toDigest r = t.root := by
  sorry

/-- **`open` is the statement's pruned opening**, when the caller's `row` gives the last
`width` words of each of the statement's rows. -/
theorem open_spec {T1 : Type} (inst : core.ops.function.Fn T1 Std.Usize (Slice F64))
    (m : merkle.MerkleTree) (row : T1) (positions : Slice Std.Usize) (t : Tree) (width : Nat)
    (htree : TreeIs m t)
    (hrow : ∀ q : Std.Usize, q.val < 2 ^ t.height → ∃ s, inst.call row q = ok s ∧
      ks s.val = (t.word q.val).drop ((t.word q.val).length - width))
    (hpos : ∀ q ∈ positions.val, q.val < 2 ^ t.height) :
    ∃ v, merkle.MerkleTree.open inst m positions row = ok v ∧
      bytes v.val = t.openingBytes width (nats positions.val) := by
  sorry

end PcsProofs.Merkle
