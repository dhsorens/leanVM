import LeanSphincs
import Statement.LeanSphincs
import Keccak256Proofs.Common

/-!
# How Rust keys and signatures stand for the statement's

The Rust `verify`, as hax extracts it (`lean_sphincs.scheme.verify`), computes the statement's
`Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) on the values its arguments stand
for. The statement is on byte strings: a hash value is its 18 bytes, a public key its 36 bytes and
a signature its 5646 bytes. This file fixes how a Rust key and signature, structs of parsed fields,
stand for those bytes. How Rust's bytes stand for the statement's (`bytes`, `toMessage`), and what
the proofs ask of the hasher (`HasherSpec`), are shared with leanXMSS (`Keccak256Proofs.Defs`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

/-! ## Keys and signatures

The statement's public key and signature are their bytes (`Sphincs.PublicKey`,
`Sphincs.Signature`), which its verification cuts into fields (`Sphincs.verifyBytes`). A Rust key or
signature stands for the bytes its fields lay out in the statement's order (`toPublicKey`,
`toSignature`); `Fields.lean` proves that the statement's cuts give the Rust fields back, and
`Bytes.lean` that what `from_bytes` parses stands for the bytes it was given. -/

instance : Inhabited lean_sphincs.fors.ForsTreeOpening := ⟨⟨default, default⟩⟩
instance : Inhabited lean_sphincs.scheme.LayerSignature := ⟨⟨default, default⟩⟩

/-- Hash values laid end to end, as the statement's bytes. -/
def flat (l : List (Array Std.U8 18#usize)) : List UInt8 := bytes ((l.map Array.val).flatten)

theorem flat_len (l : List (Array Std.U8 18#usize)) : (flat l).length = 18 * l.length := by
  rw [flat, bytes_length, flat_length]

/-- The 36 bytes of a Rust public key: `PK.seed`, then `PK.root`. -/
def publicKeyBytes (pk : lean_sphincs.scheme.LeanSphincsPublicKey) : List UInt8 :=
  bytes pk.pk_seed.val ++ bytes pk.root.val

theorem publicKeyBytes_length (pk : lean_sphincs.scheme.LeanSphincsPublicKey) :
    (publicKeyBytes pk).length = 36 := by
  simp [publicKeyBytes]

/-- The Rust public key as the statement's: its 36 bytes. -/
def toPublicKey (pk : lean_sphincs.scheme.LeanSphincsPublicKey) : Sphincs.PublicKey :=
  ⟨⟨(publicKeyBytes pk).toArray, List.size_toArray.trans (publicKeyBytes_length pk)⟩⟩

/-- The 198 bytes of one FORS tree's opening: its secret, then its 10 path nodes. -/
def forsOpeningBytes (o : lean_sphincs.fors.ForsTreeOpening) : List UInt8 :=
  bytes o.secret.val ++ flat o.path.val

theorem forsOpeningBytes_length (o : lean_sphincs.fors.ForsTreeOpening) :
    (forsOpeningBytes o).length = 198 := by
  simp [forsOpeningBytes, flat_len]

/-- Layer `l`'s path nodes, which the crate keeps in `paths` after those of the layers below. -/
def layerPathNodes (sig : lean_sphincs.scheme.LeanSphincsSignature) (l : ℕ) :
    List (Array Std.U8 18#usize) :=
  (sig.paths.val.drop (layerHeights.take l).sum).take (layerHeights.getD l 0)

theorem layerPathNodes_length (sig : lean_sphincs.scheme.LeanSphincsSignature) (l : ℕ)
    (hl : l < 3) : (layerPathNodes sig l).length = layerHeights.getD l 0 := by
  have hp : sig.paths.val.length = 28 := by simp
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    simp [layerPathNodes, layerHeights, hp]

/-- The bytes of layer `l` of a Rust signature: its counter, 4 bytes big endian, its 36 chain
values, then its path nodes. -/
def layerBytes (sig : lean_sphincs.scheme.LeanSphincsSignature) (l : ℕ) : List UInt8 :=
  bigEndian 4 (sig.layers.val[l]!).counter.val ++ flat (sig.layers.val[l]!).wots.val ++
    flat (layerPathNodes sig l)

theorem bigEndian_length (width x : ℕ) : (bigEndian width x).length = width := by
  simp [bigEndian]

theorem layerBytes_length (sig : lean_sphincs.scheme.LeanSphincsSignature) (l : ℕ) (hl : l < 3) :
    (layerBytes sig l).length = 652 + 18 * layerHeights.getD l 0 := by
  simp [layerBytes, flat_len, bigEndian_length, layerPathNodes_length sig l hl]
  omega

/-- The 5646 bytes of a Rust signature: the randomizer, the 16 FORS trees' openings, then the
three layers from the bottom. -/
def signatureBytes (sig : lean_sphincs.scheme.LeanSphincsSignature) : List UInt8 :=
  bytes sig.randomizer.val ++ (sig.fors.val.map forsOpeningBytes).flatten ++
    (layerBytes sig 0 ++ (layerBytes sig 1 ++ layerBytes sig 2))

theorem signatureBytes_length (sig : lean_sphincs.scheme.LeanSphincsSignature) :
    (signatureBytes sig).length = 5646 := by
  simp only [signatureBytes, List.length_append, layerBytes_length sig _ (by decide : 0 < 3),
    layerBytes_length sig _ (by decide : 1 < 3), layerBytes_length sig _ (by decide : 2 < 3),
    flatten_length_const forsOpeningBytes 198 sig.fors.val (fun o _ => forsOpeningBytes_length o)]
  simp [layerHeights]

theorem signatureByteCount_eq : signatureByteCount = 5646 := by decide

/-- The Rust signature as the statement's: its 5646 bytes. -/
def toSignature (sig : lean_sphincs.scheme.LeanSphincsSignature) : Sphincs.Signature :=
  ⟨⟨(signatureBytes sig).toArray,
    List.size_toArray.trans ((signatureBytes_length sig).trans signatureByteCount_eq.symm)⟩⟩

/-- 36 Rust bytes as the statement's public key of those bytes. -/
def publicKeyOfBytes (b : Array Std.U8 36#usize) : Sphincs.PublicKey :=
  ⟨⟨(bytes b.val).toArray, by simp⟩⟩

/-- 5646 Rust bytes as the statement's signature of those bytes. -/
def signatureOfBytes (b : Array Std.U8 5646#usize) : Sphincs.Signature :=
  ⟨⟨(bytes b.val).toArray,
    List.size_toArray.trans ((by simp : (bytes b.val).length = 5646).trans
      signatureByteCount_eq.symm)⟩⟩

/-- hax's `Option` as Lean's. -/
def ofOption {α : Type} : core.option.Option α → Option α
  | .None => none
  | .Some x => some x

end LeanSphincsProofs
