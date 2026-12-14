import LeanSphincsProofs.Common
import Keccak256Proofs.Th

/-!
# The tweakable hash and the address, on bytes

`keccak256::th` is the statement's `tweakableHash` on the bytes of its arguments (`th_bytes`, from
`HasherSpec`), `th_digests` the same over values laid end to end (`th_digests_bytes`), and a
one-time key's address is the statement's `address` at the key's layer, tree and leaf
(`key_adrs`, from `Keccak256Proofs.adrs_spec`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open LeanVM.Semantics (KeccakState)
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

variable {π : KeccakState → KeccakState}

/-- The statement's Keccak-256, in `Id`. -/
theorem keccak_inId (data : HashInput) : Id.run (keccak (inId π) data) = hashBytes π data := rfl

/-- The statement's tweakable hash, in `Id`. -/
theorem tweakableHash_inId (P A x : HashInput) :
    Id.run (tweakableHash (inId π) P A x) = (hashBytes π (P ++ A ++ x)).take 18 := rfl

/-- **`th`**: the statement's `Th(P, ADRS, x)`. -/
theorem th_bytes (H : HasherSpec π) (p : Array Std.U8 18#usize) (a : Array Std.U8 22#usize)
    (x : Slice Std.U8) :
    ∃ d, keccak256.th p a x = ok d ∧
      bytes d.val = Id.run (tweakableHash (inId π) (bytes p.val) (bytes a.val) (bytes x.val)) := by
  obtain ⟨h0, hnew, habs0⟩ := H.new
  obtain ⟨h1, b1, hu1, habs1, -⟩ := H.update h0 [] p.to_slice habs0
  obtain ⟨h2, b2, hu2, habs2, -⟩ := H.update h1 _ a.to_slice habs1
  obtain ⟨h3, b3, hu3, habs3, -⟩ := H.update h2 _ x habs2
  obtain ⟨d, hf, hd⟩ := H.finalize h3 _ habs3
  obtain ⟨r, hr, hrv⟩ := truncate_eq d
  refine ⟨r, ?_, ?_⟩
  · simp [keccak256.th, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hnew, hu1,
      hu2, hu3, hf, hr]
  · have hp : p.to_slice.val = p.val := by simp [Array.to_slice]
    have ha : a.to_slice.val = a.val := by simp [Array.to_slice]
    rw [List.nil_append, hp, ha] at hd
    rw [tweakableHash_inId, ← hd, hrv]
    simp [bytes, List.map_take]

/-- **`th_digests`**: `Th` of the values' bytes, one value after the other. -/
theorem th_digests_bytes (H : HasherSpec π) {K : Std.Usize} (p : Array Std.U8 18#usize)
    (a : Array Std.U8 22#usize) (values : Array (Array Std.U8 18#usize) K)
    (hlen : 18 * K.val ≤ Usize.max) :
    ∃ d, keccak256.th_digests p a values = ok d ∧
      bytes d.val = Id.run (tweakableHash (inId π) (bytes p.val) (bytes a.val) (flat values.val)) := by
  have hflat : ((values.val.map Array.val).flatten).length ≤ Usize.max := by
    rw [flat_length]; simpa using hlen
  obtain ⟨d, hd, hval⟩ := th_bytes H p a (Slice.from _ hflat)
  refine ⟨d, ?_, ?_⟩
  · have hs : core.array.Array.as_slice values = ok values.to_slice := rfl
    unfold keccak256.th_digests
    rw [hs]
    simp only [Aeneas.Std.bind_ok]
    unfold core.slice.SliceArray.as_flattened
    have hv : values.to_slice.val = values.val := by simp [Array.to_slice]
    simp only [hv, hflat, ↓reduceDIte, Aeneas.Std.bind_ok]
    exact hd
  · rw [hval, slice_from_val, flat]

/-- **`OtsKey::adrs`**: the statement's address at the key's layer, tree and leaf. -/
theorem key_adrs (k : wots.OtsKey) (typ : Std.U8) (word2 word3 : Std.U32) :
    ∃ a, wots.OtsKey.adrs k typ word2 word3 = ok a ∧
      bytes a.val = address k.layer.val k.tree.val typ.val k.leaf.val word2.val word3.val :=
  adrs_spec k.layer k.tree typ k.leaf word2 word3

end LeanSphincsProofs
