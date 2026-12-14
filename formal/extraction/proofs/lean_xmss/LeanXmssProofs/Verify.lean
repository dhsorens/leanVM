import LeanXmssProofs.Wots

/-!
# `tree.rs` and `scheme.rs`: a node, the root, and `verify`

`tree::node` is the statement's hash at a tree node, `tree::tree_fold` (`keccak256::path_fold` with
that node function) its `Verification.treeFold`, and `scheme::verify` (the leaf of `wots_leaf`,
folded up the path, compared with the key's root) its `Verification.verifyFields` on the Rust
key's and signature's fields. The statement's `verify`
reads those fields out of the key's and the signature's bytes (`toPublicKey_fields`,
`toSignature_fields`), so `scheme::verify` is its `Verification.verify`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)
open lean_xmss
open Keccak256Proofs

namespace LeanXmssProofs

/-! ## The statement reads the Rust fields out of the bytes -/

/-- **The statement reads the Rust public key's fields out of its bytes.** -/
theorem toPublicKey_fields (pk : scheme.LeanXmssPublicKey) :
    (toPublicKey pk).fields = toPublicKeyFields pk := by
  have hr : (bytes pk.merkle_root.val).length = 18 := by simp [bytes]
  show (⟨ofLittleEndianBytes 18 ((publicKeyBytes pk).take 18),
    ofLittleEndianBytes 18 ((publicKeyBytes pk).drop 18)⟩ : PublicKeyFields) = _
  rw [publicKeyBytes, List.take_left' hr, List.drop_left' hr]
  rfl

/-- **The statement reads the Rust signature's fields out of its bytes.** -/
theorem toSignature_fields (sig : scheme.LeanXmssSignature) :
    (toSignature sig).fields = toSignatureFields sig := by
  have hi : (littleEndianBytes 4 (BitVec.ofNat 32 sig.leaf_index.val)).length = 4 := by
    simp [littleEndianBytes]
  have hr : (bytes sig.randomizer.val).length = 18 := by simp [bytes]
  have hc : (bytes ((sig.chain_values.val.map Array.val).flatten)).length = 18 * chainCount := by
    simp only [bytes, List.length_map, flat_length]
    simp [chainCount]
  have hb : (toSignature sig).bytes.toList = signatureBytes sig := rfl
  have h4 : (signatureBytes sig).take 4 =
      littleEndianBytes 4 (BitVec.ofNat 32 sig.leaf_index.val) := by
    rw [signatureBytes, List.append_assoc, List.append_assoc, List.take_left' hi]
  have h22 : ((signatureBytes sig).drop 4).take 18 = bytes sig.randomizer.val := by
    rw [signatureBytes, List.append_assoc, List.append_assoc, List.drop_left' hi,
      List.take_left' hr]
  have hcv : ((signatureBytes sig).drop 22).take (18 * chainCount) =
      bytes ((sig.chain_values.val.map Array.val).flatten) := by
    rw [signatureBytes, List.append_assoc, List.drop_left' (by rw [List.length_append, hi, hr]),
      List.take_left' hc]
  have hp : (signatureBytes sig).drop (22 + 18 * chainCount) =
      bytes ((sig.path.val.map Array.val).flatten) := by
    rw [signatureBytes, List.drop_left' (by
      rw [List.length_append, List.length_append, hi, hr, hc])]
  have hlt := sig.leaf_index.hBounds
  simp only [UScalarTy.numBits] at hlt
  simp only [Signature.fields, hb, h4, h22, hcv, hp, toSignatureFields, toLeafIndex]
  congr 1
  · apply Fin.ext
    show (ofLittleEndianBytes 4 (littleEndianBytes 4 (BitVec.ofNat 32 sig.leaf_index.val))).toNat =
      sig.leaf_index.val
    rw [ofLittleEndianBytes_littleEndianBytes_u32, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  · funext i
    exact digestsOfPayload_flat sig.chain_values.val chainCount i
      (Nat.lt_of_lt_of_eq i.isLt (by simp [chainCount]))
  · funext i
    exact digestsOfPayload_flat sig.path.val logLifetime i
      (Nat.lt_of_lt_of_eq i.isLt (by simp [logLifetime]))

section
variable {π : KeccakState → KeccakState}

/-! ## The tree -/

/-- **`node`**: node `j` at `level` of the tree, the statement's hash at that node. -/
theorem node_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize) (level : Std.Usize)
    (j : Std.U32) (ch : Array (Array Std.U8 18#usize) 2#usize) (hz : level.val < 2 ^ 32) :
    ∃ r, tree.node pp level j ch = ok r ∧
      toDigest r = Id.run (Verification.tweakableHash (inId π) (toDigest pp)
        (.node level.val j.val) (bytes ((ch.val.map Array.val).flatten))) := by
  obtain ⟨a, ha, hav⟩ := adrs_eq keccak256.ADRS_TREE 0#u32 (UScalar.cast .U32 level) j
  have hp : (pure keccak256.ADRS_TREE : RustM Std.U8) = ok keccak256.ADRS_TREE := rfl
  obtain ⟨d, hd, hdv⟩ := th_digests_at H pp a (.node level.val j.val) ch
    (by rw [hav, cast_u32_val level hz]; simp [hashDomainAddress, keccak256.ADRS_TREE])
    (by scalar_tac)
  exact ⟨d, by simp only [tree.node, tree.node_adrs, lift, hp, Aeneas.Std.bind_ok, ha, hd], hdv⟩

/-- **`tree_fold`** folds a leaf and its path as the statement does, with the statement's hash at
each node. -/
theorem tree_fold_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize) (e : Std.U32)
    (leaf : Array Std.U8 18#usize) (path : Slice (Array Std.U8 18#usize))
    (hlen : path.length ≤ 32) :
    ∃ r, tree.tree_fold pp e leaf path = ok r ∧
      toDigest r = foldId (fun z j p => Id.run (Verification.tweakableHash (inId π) (toDigest pp)
        (.node (z + 1) j) p)) e.val (fun z => toDigest path.val[z]!) path.length
        (toDigest leaf) := by
  have hecast : (UScalar.cast .Usize e).val = e.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .Usize e
      (by simp only [UScalarTy.numBits]; exact numBits_ge)
  obtain ⟨r, hr, hv⟩ := path_fold_spec
    tree.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared1ArrayArrayU8182ArrayU818
    pp
    (fun z j p => Id.run (Verification.tweakableHash (inId π) (toDigest pp) (.node (z + 1) j) p))
    leaf (UScalar.cast .Usize e) path
    (by
      intro z j ch hz hz' hj
      have hj32 : j.val < 2 ^ 32 := by
        have := e.hBounds
        simp only [UScalarTy.numBits] at this
        omega
      obtain ⟨r, hr, hv⟩ := node_spec H pp z (UScalar.cast .U32 j) ch (by omega)
      refine ⟨r, ?_, ?_⟩
      · simp [tree.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared1ArrayArrayU8182ArrayU818.call,
          lift, hr]
      · have : z.val - 1 + 1 = z.val := by omega
        rw [hv, this, cast_u32_val j hj32])
    hlen
  refine ⟨r, ?_, by rw [hv, hecast]⟩
  simp only [tree.tree_fold, lift, Aeneas.Std.bind_ok, hr]

/-! ## `verify` -/

/-- `verifyFields`' verdict, by the leaf the signature recovers, if any, and the root the leaf
folds to. -/
def verdict (leaf : Option Digest) (fold : Digest → Digest) (root : Digest) : Bool :=
  match leaf with
  | none => false
  | some leaf => decide (fold leaf = root)

/-- The statement's `verifyFields`, by the leaf the signature recovers. -/
theorem verifyFields_run (PK : PublicKeyFields) (M : Message) (S : SignatureFields) :
    Id.run (Verification.verifyFields (inId π) PK M S) =
      verdict (Id.run (Verification.otsLeaf (inId π) PK.parameter PK.root S.leafIndex M
          S.randomizer S.chainValues))
        (fun leaf => Id.run (Verification.treeFold (inId π) PK.parameter S.leafIndex
          S.authenticationPath logLifetime leaf)) PK.root := by
  dsimp only [Verification.verifyFields]
  generalize Verification.otsLeaf (inId π) PK.parameter PK.root S.leafIndex M S.randomizer
    S.chainValues = x
  generalize Verification.treeFold (inId π) PK.parameter S.leafIndex S.authenticationPath
    logLifetime = f
  cases x <;> rfl

/-- **`verify`** returns, and returns the statement's verdict on the Rust fields. -/
theorem verify_fields_spec (H : HasherSpec π) (pk : scheme.LeanXmssPublicKey)
    (m : Array Std.U8 36#usize) (sig : scheme.LeanXmssSignature) :
    scheme.verify pk m sig = ok (Id.run (Verification.verifyFields (inId π) (toPublicKeyFields pk)
      (toMessage m) (toSignatureFields sig))) := by
  obtain ⟨o, ho, hov⟩ := wots_leaf_spec H pk.public_param pk.merkle_root sig.leaf_index m
    sig.randomizer sig.chain_values (toLeafIndex sig.leaf_index) rfl
  have hov' : Id.run (Verification.otsLeaf (inId π) (toPublicKeyFields pk).parameter
      (toPublicKeyFields pk).root (toSignatureFields sig).leafIndex (toMessage m)
      (toSignatureFields sig).randomizer (toSignatureFields sig).chainValues) =
      (ofOption o).map toDigest := hov.symm
  rw [verifyFields_run (toPublicKeyFields pk) (toMessage m) (toSignatureFields sig), hov']
  match o, ho with
  | .None, ho =>
    simp [scheme.verify, ho, core.option.Option.is_some_and, ofOption, verdict]
  | .Some leaf, ho =>
    have hplen : sig.path.to_slice.length = 32 := by simp
    obtain ⟨r, hr, hv⟩ := tree_fold_spec H pk.public_param sig.leaf_index leaf sig.path.to_slice
      (by omega)
    have hroot : Id.run (Verification.treeFold (inId π) (toPublicKeyFields pk).parameter
        (toSignatureFields sig).leafIndex (toSignatureFields sig).authenticationPath logLifetime
        (toDigest leaf)) = toDigest r := by
      rw [hv, hplen]
      rw [foldId_congr _ _ _ (fun level =>
        if h : level < logLifetime then (toSignatureFields sig).authenticationPath ⟨level, h⟩
        else 0)]
      · rw [foldId_eq_foldPath (fun z j => Verification.tweakableHash (inId π)
          (toDigest pk.public_param) (.node (z + 1) j))]
        rfl
      · intro z hz
        have hz' : z < logLifetime := hz
        simp [hz', toSignatureFields]
    have heq : decide (r = pk.merkle_root) = decide (toDigest r = toDigest pk.merkle_root) :=
      decide_eq_decide.mpr ⟨fun h => congrArg toDigest h, toDigest_inj⟩
    simp only [ofOption, Option.map_some, verdict, hroot]
    show _ = ok (decide (toDigest r = toDigest pk.merkle_root))
    simp [scheme.verify, ho, core.option.Option.is_some_and,
      scheme.verify.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU818Bool.call_once,
      core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hr, array_eq, heq]

/-- **`verify`**: the extracted Rust verifier returns, and returns the statement's verdict. -/
theorem verify_spec (H : HasherSpec π) (pk : scheme.LeanXmssPublicKey)
    (m : Array Std.U8 36#usize) (sig : scheme.LeanXmssSignature) :
    scheme.verify pk m sig = ok (Id.run (Verification.verify (inId π) (toPublicKey pk)
      (toMessage m) (toSignature sig))) := by
  rw [verify_fields_spec H, Verification.verify, toPublicKey_fields, toSignature_fields]

end

end LeanXmssProofs
