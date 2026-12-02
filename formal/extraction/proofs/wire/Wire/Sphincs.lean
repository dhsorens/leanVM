module

public import Wire.Bytes
public import Statement.LeanSphincs

/-!
# leanSPHINCS's wire format

The crate's byte encodings (`crates/lean_sphincs/src/scheme.rs`), read as the statement's values
(`formal/Statement/LeanSphincs.lean`): the 32-byte public key is `PK.seed` then `PK.root`
(`decodePk`), the message 32 bytes (`decodeMsg`), the 7740-byte signature the randomizer, the 24
FORS openings of 176 bytes (a secret, then the 10 path nodes), then the three layers from the
bottom, at bytes 4240, 5396 and 6552 (`sigByteLayerOff`): the counter, 4 bytes big endian, the 64
chain values, and the layer's path, of 8, 8 and 10 nodes (`decodeSig`). Every 16-byte value and
the message are read little endian.

These are definitions to be read, not proved. The proofs about the Rust extraction show that the
crate's `from_bytes` reads the bytes this way (`../lean_sphincs`, `LeanSphincsProofs/Bytes.lean`).
-/

@[expose] public section

namespace Wire.Sphincs

open _root_.Sphincs HashSig

/-- Byte offset of layer `l` in the 7740-byte canonical signature encoding. -/
def sigByteLayerOff (l : Nat) : Nat := [4240, 5396, 6552].getD l 0

/-- Decode a 32-byte canonical public key (`PK.seed || PK.root`). -/
def decodePk (pk : List UInt8) : _root_.Sphincs.PublicKey :=
  { publicSeed := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message. -/
def decodeMsg (msg : List UInt8) : Message :=
  BitVec.ofNat 256 (leNatBytes (sliceBytes msg 0 32))

/-- Decode a 7740-byte canonical leanSPHINCS signature. -/
def decodeSig (sig : List UInt8) : Signature :=
  let d := fun off => BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  { randomizer := d 0
    forsOpening := fun c =>
      { secret := d (16 + 176 * c.val)
        path := fun z => d (32 + 176 * c.val + 16 * z.val) }
    layers := fun l =>
      { counter := BitVec.ofNat 32 (leNatBytes (sliceBytes sig (sigByteLayerOff l.val) 4).reverse)
        chainValues := fun i => d (sigByteLayerOff l.val + 4 + 16 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 1028 + 16 * j.val) } }

end Wire.Sphincs
