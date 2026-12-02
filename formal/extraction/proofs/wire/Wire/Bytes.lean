module

/-!
# Bytes as numbers

What the wire decoders are written with: the number a byte string spells, least significant byte
first, and a slice of a byte string.
-/

@[expose] public section

namespace Wire

/-- Little-endian natural number of a byte list. -/
def leNatBytes (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Slice `bytes[off..off + len]`. -/
def sliceBytes (bytes : List UInt8) (off len : Nat) : List UInt8 := (bytes.drop off).take len

end Wire
