import LeanXmss
import Statement.LeanXmss
import Keccak256Proofs.Common

/-!
# What is proved about the extraction of `crates/lean_xmss`, stated

The Rust `verify`, as hax extracts it (`lean_xmss.scheme.verify`), computes the statement's
`LeanXmss.verifyWithKeccak` (`formal/Statement/LeanXmss.lean`) on the values its arguments stand
for. This file fixes how a Rust key and signature stand for the statement's, and the statement of
each function's theorem, as a `Prop` the files beside this one prove and compose. How Rust's bytes
stand for the statement's bit vectors, and what the proofs ask of the hasher (`HasherSpec`), are
shared with leanSPHINCS (`Keccak256Proofs.Defs`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open LeanVM.Semantics (KeccakState)
open Keccak256Proofs

namespace LeanXmssProofs

/-! ## Keys and signatures

The statement's public key and signature are their bytes (`LeanXmss.PublicKey`,
`LeanXmss.Signature`), which its verification reads field by field (`PublicKey.fields`,
`Signature.fields`). A Rust key or signature, a struct of parsed fields, stands for the bytes its
`to_bytes` writes; `Verify.lean` proves that the statement reads the Rust fields back out of them
(`toPublicKey_fields`, `toSignature_fields`), and `Bytes.lean` that what `from_bytes` parses
stands for the bytes it was given. -/

/-- The 36 bytes of a Rust public key: the root, then the public parameter. -/
def publicKeyBytes (pk : lean_xmss.scheme.LeanXmssPublicKey) : List UInt8 :=
  bytes pk.merkle_root.val ++ bytes pk.public_param.val

theorem publicKeyBytes_length (pk : lean_xmss.scheme.LeanXmssPublicKey) :
    (publicKeyBytes pk).length = 36 := by
  simp [publicKeyBytes, bytes]

/-- The Rust public key as the statement's: its 36 bytes. -/
def toPublicKey (pk : lean_xmss.scheme.LeanXmssPublicKey) : LeanXmss.PublicKey :=
  ⟨⟨(publicKeyBytes pk).toArray, by simpa using publicKeyBytes_length pk⟩⟩

/-- The Rust public key's fields as the statement's: the root, then the public parameter. -/
def toPublicKeyFields (pk : lean_xmss.scheme.LeanXmssPublicKey) : PublicKeyFields :=
  ⟨toDigest pk.merkle_root, toDigest pk.public_param⟩

/-- A Rust leaf index, a `u32`, as the statement's. -/
def toLeafIndex (i : Std.U32) : LeafIndex := ⟨i.val, i.hBounds⟩

/-- The Rust signature's fields as the statement's: the leaf index, the randomizer, the chain
values, the path. -/
def toSignatureFields (sig : lean_xmss.scheme.LeanXmssSignature) : SignatureFields :=
  ⟨toLeafIndex sig.leaf_index, toDigest sig.randomizer,
    fun i ↦ toDigest sig.chain_values.val[i.val]!, fun z ↦ toDigest sig.path.val[z.val]!⟩

/-- The 1894 bytes of a Rust signature: the leaf index, 4 bytes little endian, the randomizer, the
72 chain values, then the 32 path nodes, 18 bytes each. -/
def signatureBytes (sig : lean_xmss.scheme.LeanXmssSignature) : List UInt8 :=
  littleEndianBytes 4 (BitVec.ofNat 32 sig.leaf_index.val) ++ bytes sig.randomizer.val ++
    bytes ((sig.chain_values.val.map Array.val).flatten) ++
    bytes ((sig.path.val.map Array.val).flatten)

theorem signatureBytes_length (sig : lean_xmss.scheme.LeanXmssSignature) :
    (signatureBytes sig).length = 1894 := by
  simp only [signatureBytes, bytes, littleEndianBytes, List.length_append, List.length_map,
    List.length_ofFn, flat_length]
  simp

/-- The Rust signature as the statement's: its 1894 bytes. -/
def toSignature (sig : lean_xmss.scheme.LeanXmssSignature) : LeanXmss.Signature :=
  ⟨⟨(signatureBytes sig).toArray, List.size_toArray.trans (signatureBytes_length sig)⟩⟩

/-- 36 Rust bytes as the statement's public key of those bytes. -/
def publicKeyOfBytes (b : Array Std.U8 36#usize) : LeanXmss.PublicKey :=
  ⟨⟨(bytes b.val).toArray, by simp [bytes]⟩⟩

/-- 1894 Rust bytes as the statement's signature of those bytes. -/
def signatureOfBytes (b : Array Std.U8 1894#usize) : LeanXmss.Signature :=
  ⟨⟨(bytes b.val).toArray, List.size_toArray.trans (by simp [bytes, signatureByteCount,
    chainCount, logLifetime])⟩⟩

/-- hax's `Option` as Lean's. -/
def ofOption {α : Type} : core.option.Option α → Option α
  | .None => none
  | .Some x => some x

end LeanXmssProofs
