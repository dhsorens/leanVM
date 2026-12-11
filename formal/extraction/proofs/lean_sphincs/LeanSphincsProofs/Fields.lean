import LeanSphincsProofs.Defs

/-!
# The statement reads the Rust fields out of the bytes

A Rust key or signature stands for its bytes (`toPublicKey`, `toSignature`, `Defs.lean`), and the
statement's verification reads the key's and the signature's fields out of those
(`PublicKey.fields`, `Signature.fields`). What it reads is the Rust fields (`toPublicKeyFields`,
`toSignatureFields`): the randomizer, each FORS tree's opening at its 176 bytes, each layer at the
offset the layers below it leave.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation Sphincs
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

/-! ## Big-endian counters -/

/-- A value's big-endian bytes are its little-endian bytes, reversed. -/
theorem bigEndianBytes_reverse (n : ℕ) (v : BitVec (8 * n)) :
    (bigEndianBytes n v).reverse = littleEndianBytes n v := by
  apply List.ext_getElem
  · simp [bigEndianBytes, littleEndianBytes]
  · intro i h1 h2
    have hi : i < n := by simpa [littleEndianBytes] using h2
    simp only [bigEndianBytes, littleEndianBytes, List.getElem_reverse, List.getElem_ofFn,
      List.length_ofFn]
    congr 3
    omega

/-- A counter's four big-endian bytes, read back, are the counter. -/
theorem ofBigEndianBytes_bigEndianBytes_u32 (x : BitVec 32) :
    ofBigEndianBytes 4 (bigEndianBytes 4 x) = x := by
  rw [ofBigEndianBytes, bigEndianBytes_reverse]
  exact ofLittleEndianBytes_littleEndianBytes_u32 x

/-- The big-endian bytes of the number four bytes spell, read backwards, are those bytes. -/
theorem bigEndianBytes_leNat_reverse (l : List UInt8) (hl : l.length = 4) :
    bigEndianBytes 4 (BitVec.ofNat 32 (leNat l.reverse)) = l := by
  have h := littleEndianBytes_leNat 4 l.reverse (by simp [hl])
  rw [← bigEndianBytes_reverse] at h
  simpa using congrArg List.reverse h

/-! ## The public key -/

/-- **The statement reads the Rust public key's fields out of its bytes.** -/
theorem toPublicKey_fields (pk : scheme.LeanSphincsPublicKey) :
    (toPublicKey pk).fields = toPublicKeyFields pk := by
  have hs : (bytes pk.pk_seed.val).length = 16 := by simp [bytes]
  show (⟨ofLittleEndianBytes 16 ((publicKeyBytes pk).take 16),
    ofLittleEndianBytes 16 ((publicKeyBytes pk).drop 16)⟩ : PublicKeyFields) = _
  rw [publicKeyBytes, List.take_left' hs, List.drop_left' hs]
  rfl

/-! ## The signature -/

/-- The statement reads a FORS tree's opening out of its bytes. -/
theorem forsOpening_ofBytes (o : fors.ForsTreeOpening) :
    ForsTreeOpening.ofBytes (forsOpeningBytes o) = toForsOpening o := by
  have hs : (bytes o.secret.val).length = 16 := by simp [bytes]
  show (⟨ofLittleEndianBytes 16 ((forsOpeningBytes o).take 16),
    digestsOfPayload forsTreeHeight ((forsOpeningBytes o).drop 16)⟩ : ForsTreeOpening) = _
  rw [forsOpeningBytes, List.take_left' hs, List.drop_left' hs, toForsOpening,
    ofLittleEndianBytes_bytes]
  congr 1
  funext z
  exact digestsOfPayload_flat o.path.val forsTreeHeight z
    (Nat.lt_of_lt_of_eq z.isLt (by simp [forsTreeHeight]))

/-- Layer `l`'s path node `z` is node `β_l + z` of the crate's `paths`. -/
theorem layerPathNodes_getElem (sig : scheme.LeanSphincsSignature) (l : Layer) (z : ℕ)
    (hz : z < layerHeight l) :
    (layerPathNodes sig l)[z]! = sig.paths.val[bitsBelowLayer l + z]! := by
  simp [layerPathNodes, hz]

/-- The statement reads a layer's signature out of its bytes. -/
theorem layer_ofBytes (sig : scheme.LeanSphincsSignature) (l : Layer) :
    LayerSignature.ofBytes l (layerBytes sig l) = toLayerSignature sig l := by
  have hc : (bigEndianBytes 4 (sig.layers.val[l.val]!).counter.bv).length = 4 := by
    simp [bigEndianBytes]
  have hw : (bytes (((sig.layers.val[l.val]!).wots.val.map Array.val).flatten)).length =
      16 * chainCount := by
    simp only [bytes, List.length_map, flat_length]
    simp [chainCount]
  have h4 : (layerBytes sig l).take 4 = bigEndianBytes 4 (sig.layers.val[l.val]!).counter.bv := by
    rw [layerBytes, List.append_assoc, List.take_left' hc]
  have hv : ((layerBytes sig l).drop 4).take (16 * chainCount) =
      bytes (((sig.layers.val[l.val]!).wots.val.map Array.val).flatten) := by
    rw [layerBytes, List.append_assoc, List.drop_left' hc, List.take_left' hw]
  have hp : (layerBytes sig l).drop (4 + 16 * chainCount) =
      bytes (((layerPathNodes sig l).map Array.val).flatten) := by
    rw [layerBytes, List.drop_left' (by rw [List.length_append, hc, hw])]
  show (⟨ofBigEndianBytes 4 ((layerBytes sig l).take 4),
    digestsOfPayload chainCount (((layerBytes sig l).drop 4).take (16 * chainCount)),
    digestsOfPayload (layerHeight l) ((layerBytes sig l).drop (4 + 16 * chainCount))⟩ :
      LayerSignature l) = _
  rw [h4, hv, hp, toLayerSignature]
  congr 1
  · exact ofBigEndianBytes_bigEndianBytes_u32 _
  · funext i
    exact digestsOfPayload_flat _ chainCount i
      (Nat.lt_of_lt_of_eq i.isLt (by simp [chainCount]))
  · funext z
    rw [digestsOfPayload_flat _ (layerHeight l) z
      (Nat.lt_of_lt_of_eq z.isLt (layerPathNodes_length sig l).symm),
      layerPathNodes_getElem sig l z.val z.isLt]

/-- Each layer's bytes are where the statement looks for them among the three layers'. -/
theorem layers_slice (sig : scheme.LeanSphincsSignature) (l : Layer) :
    ((layerBytes sig ⟨0, by decide⟩ ++ (layerBytes sig ⟨1, by decide⟩ ++
      layerBytes sig ⟨2, by decide⟩)).drop (layerSignatureOffset l)).take
        (layerSignatureByteCount l) = layerBytes sig l := by
  have h0 : (layerBytes sig ⟨0, by decide⟩).length = 1156 := layerBytes_length sig _
  have h1 : (layerBytes sig ⟨1, by decide⟩).length = 1156 := layerBytes_length sig _
  have h2 : (layerBytes sig ⟨2, by decide⟩).length = 1188 := layerBytes_length sig _
  obtain ⟨l, hl⟩ := l
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by unfold layerCount at hl; omega
  rcases hl' with rfl | rfl | rfl
  · show ((layerBytes sig ⟨0, hl⟩ ++ _).drop 0).take 1156 = _
    rw [List.drop_zero, List.take_left' h0]
  · show ((_ ++ (layerBytes sig ⟨1, hl⟩ ++ _)).drop 1156).take 1156 = _
    rw [List.drop_left' h0, List.take_left' h1]
  · show ((_ ++ (_ ++ layerBytes sig ⟨2, hl⟩)).drop 2312).take 1188 = _
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, h0, h1])]
    exact List.take_of_length_le (Nat.le_of_eq h2)

/-- **The statement reads the Rust signature's fields out of its bytes.** -/
theorem toSignature_fields (sig : scheme.LeanSphincsSignature) :
    (toSignature sig).fields = toSignatureFields sig := by
  have hr : (bytes sig.randomizer.val).length = 16 := by simp [bytes]
  have hf : ((sig.fors.val.map forsOpeningBytes).flatten).length = forsOpeningByteCount := by
    rw [flatten_length_const forsOpeningBytes 176 sig.fors.val
      (fun o _ => forsOpeningBytes_length o)]
    simp
    rfl
  have hb : (toSignature sig).bytes.toList = signatureBytes sig := rfl
  have h16 : (signatureBytes sig).take 16 = bytes sig.randomizer.val := by
    rw [signatureBytes, List.append_assoc, List.take_left' hr]
  have hfo : ((signatureBytes sig).drop 16).take forsOpeningByteCount =
      (sig.fors.val.map forsOpeningBytes).flatten := by
    rw [signatureBytes, List.append_assoc, List.drop_left' hr, List.take_left' hf]
  have hl : (signatureBytes sig).drop (16 + forsOpeningByteCount) =
      layerBytes sig ⟨0, by decide⟩ ++ (layerBytes sig ⟨1, by decide⟩ ++
        layerBytes sig ⟨2, by decide⟩) := by
    rw [signatureBytes, List.drop_left' (by rw [List.length_append, hr, hf])]
  simp only [Signature.fields, hb, h16, hfo, hl, toSignatureFields, ofLittleEndianBytes_bytes]
  congr 1
  · funext κ
    have hκ : κ.val < sig.fors.val.length := Nat.lt_of_lt_of_eq κ.isLt (by simp [forsTreeCount])
    rw [show forsTreeOpeningByteCount = 176 from rfl,
      flatten_chunk forsOpeningBytes 176 sig.fors.val κ.val
        (fun o _ => forsOpeningBytes_length o) hκ]
    exact forsOpening_ofBytes _
  · funext l
    rw [layers_slice sig l]
    exact layer_ofBytes sig l

end LeanSphincsProofs
