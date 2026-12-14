import LeanXmssProofs.Common

/-!
# `hash.rs`: the address, and the tweakable hash at a domain

`hash::adrs` is `keccak256::adrs` at layer and tree zero, the statement's `address 0 0`
(`adrs_eq`). `keccak256::th` and `th_digests` at an address that holds a domain's are the
statement's `Verification.tweakableHash` at that domain (`th_at`, `th_digests_at`, from the shared
`th_spec` and `th_digests_spec`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open LeanVM.Semantics (KeccakState)
open lean_xmss
open Keccak256Proofs

namespace LeanXmssProofs

/-- **`hash::adrs`** lays out the statement's `address` at layer and tree zero. -/
theorem adrs_eq (typ : Std.U8) (keypair word2 word3 : Std.U32) :
    ∃ a, hash.adrs typ keypair word2 word3 = ok a ∧
      bytes a.val = address 0 0 typ.val keypair.val word2.val word3.val :=
  adrs_spec 0#usize 0#u64 typ keypair word2 word3

section
variable {π : KeccakState → KeccakState}

/-- **`th`** at a domain's address: the statement's hash at that domain. -/
theorem th_at (H : HasherSpec π) (pp : Array Std.U8 18#usize) (a : Array Std.U8 22#usize)
    (domain : HashDomain) (x : Slice Std.U8) (ha : bytes a.val = hashDomainAddress domain) :
    ∃ d, keccak256.th pp a x = ok d ∧
      toDigest d = Id.run (Verification.tweakableHash (inId π) (toDigest pp) domain
        (bytes x.val)) := by
  obtain ⟨d, hd, hv⟩ := th_spec H pp a x
  exact ⟨d, hd, by rw [hv, ha]; rfl⟩

/-- **`th_digests`** at a domain's address: the statement's hash at that domain of the values'
bytes, one value after the other. -/
theorem th_digests_at (H : HasherSpec π) {K : Std.Usize} (pp : Array Std.U8 18#usize)
    (a : Array Std.U8 22#usize) (domain : HashDomain) (values : Array (Array Std.U8 18#usize) K)
    (ha : bytes a.val = hashDomainAddress domain) (hlen : 18 * K.val ≤ Usize.max) :
    ∃ d, keccak256.th_digests pp a values = ok d ∧
      toDigest d = Id.run (Verification.tweakableHash (inId π) (toDigest pp) domain
        (bytes ((values.val.map Array.val).flatten))) := by
  obtain ⟨d, hd, hv⟩ := th_digests_spec H pp a values hlen
  exact ⟨d, hd, by rw [hv, ha]; rfl⟩

end

end LeanXmssProofs
