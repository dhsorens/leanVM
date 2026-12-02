module

public import Wire.Bytes
public import Statement.LeanXmss

/-!
# leanXMSS's wire format

The crate's byte encodings (`crates/lean_xmss/src/scheme.rs`), read as the statement's values
(`formal/Statement/LeanXmss.lean`): the 32-byte public key is the root then the public parameter
(`decodePk`), the message 32 bytes (`decodeMsg`), the 2404-byte signature the leaf index as a
little-endian `u32` then the bottom and the top layer, each 1200 bytes: the randomizer, the 58
chain values, the 16 path nodes (`decodeSig`). Every 16-byte value and the message are read
little endian.

These are definitions to be read, not proved. The proofs about the Rust extraction show that the
crate's `from_bytes` reads the bytes this way (`../lean_xmss`, `LeanXmssProofs/Bytes.lean`).
-/

@[expose] public section

namespace Wire.Xmss

open LeanXmss HashSig

/-- Decode a 32-byte public key (`merkle_root || public_param`). -/
def decodePk (pk : List UInt8) : PublicKey :=
  { root := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 0 16))
    parameter := BitVec.ofNat 128 (leNatBytes (sliceBytes pk 16 16)) }

/-- Decode a 32-byte message. -/
def decodeMsg (msg : List UInt8) : Message :=
  BitVec.ofNat 256 (leNatBytes (sliceBytes msg 0 32))

/-- Byte offset of layer `l` in the 2404-byte signature. -/
def sigByteLayerOff (l : Nat) : Nat := 4 + 1200 * l

/-- Decode a 2404-byte signature. -/
def decodeSig (sig : List UInt8) : Signature :=
  let d := fun off => BitVec.ofNat 128 (leNatBytes (sliceBytes sig off 16))
  { leafIndex := ⟨leNatBytes (sliceBytes sig 0 4) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    layers := fun l =>
      { randomizer := d (sigByteLayerOff l.val)
        chainValues := fun i => d (sigByteLayerOff l.val + 16 + 16 * i.val)
        authenticationPath := fun j => d (sigByteLayerOff l.val + 944 + 16 * j.val) } }

end Wire.Xmss
