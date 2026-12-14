import VerifierProofs.Defs
import VerifierProofs.Hash.Digest

/-!
# The verifier's hash layer

`crates/verifier/src/hash.rs`, as extracted, against the statement's Keccak
(`formal/Statement/Keccak.lean`): the verifier's own Keccak-f[1600] is `keccakF1600`
(`Hash.keccak_f_eq`), `keccak_hash` is Keccak-256 (`Hash.keccak_hash_eq`), and a digest's words and
halves are the statement's (`Hash.digest_words_eq`, `Hash.digest_halves_eq`).

The maps `toState`, `toWords` and `toDigest` say how the Rust values stand for the statement's.

The proofs are in `VerifierProofs/Hash/`: `Permutation.lean` (the rounds, loop by loop),
`Sponge.lean` (the absorption and the padding, on the lemmas of `Keccak256Proofs` about the
statement's sponge) and `Digest.lean` (bytes and words).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash
open Keccak256Proofs (bytes)

namespace VerifierProofs

/-- The Keccak state a Rust `[u64; 25]` holds: lane `i` at index `i`. -/
def toState (a : Array Std.U64 25#usize) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ lane a.val[i.val]!

/-- The digest a Rust `[u64; 4]` holds: word `i` at index `i`. -/
def toWords (w : Array Std.U64 4#usize) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ lane w.val[i.val]!

/-- The statement's digest a Rust `Digest`, 32 bytes, stands for: word `i` is its bytes `8 i` to
`8 i + 7`, little endian. Its `digestBytes` are the Rust bytes (`Hash.digestBytes_toDigest`). -/
def toDigest (d : verifier.hash.Digest) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ littleEndianLane (bytes d.val) i.val

namespace Hash

/-! ## The maps -/

/-- The state a Rust `[u64; 25]` holds is the one the proofs about `crates/keccak256` read. -/
theorem toState_eq (a : Array Std.U64 25#usize) : toState a = Keccak256Proofs.toState a := rfl

/-- Lane `i` of the state a Rust `[u64; 25]` holds. -/
theorem lane_toState (a : Array Std.U64 25#usize) (i : ℕ) (h : i < 25) :
    Keccak.lane (toState a) i = lane a.val[i]! :=
  Keccak256Proofs.Sponge.lane_toState a i h

/-- **A Rust digest's bytes are the bytes of the statement's digest it stands for.** -/
theorem digestBytes_toDigest (d : verifier.hash.Digest) :
    digestBytes (toDigest d) = bytes d.val :=
  Digest.digestBytes_lanes (bytes d.val) (by simp)

/-- A Rust digest whose bytes are a statement's digest's stands for that digest. -/
theorem toDigest_of_bytes (d : verifier.hash.Digest) (w : Digest256)
    (h : bytes d.val = digestBytes w) : toDigest d = w := by
  apply Vector.ext
  intro i hi
  simp only [toDigest, Vector.getElem_ofFn]
  rw [h]
  exact Digest.lane_digestBytes w i hi

/-- Two Rust digests stand for the same digest exactly when they are equal. -/
theorem toDigest_inj (a b : verifier.hash.Digest) : toDigest a = toDigest b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hb : bytes a.val = bytes b.val := by
    rw [← digestBytes_toDigest, h, digestBytes_toDigest]
  have hinj : Function.Injective Keccak256Proofs.b8 := fun x y hxy ↦
    (UScalar.eq_equiv_bv_eq x y).2 (UInt8.toBitVec_inj.mpr hxy)
  exact Aeneas.Std.Array.ext a b (List.map_injective_iff.mpr hinj hb)

/-! ## The constants -/

/-- The round constants are the statement's. -/
theorem keccak_rc : verifier.hash.KECCAK_RC.val.map lane = keccakRC :=
  Permutation.rc_lanes

/-- The rotations are the statement's. -/
theorem keccak_rho : verifier.hash.KECCAK_RHO.val.map (·.val) = keccakRho := by
  unfold verifier.hash.KECCAK_RHO
  decide

/-- `KECCAK_PI`: the statement's lane permutation, tabulated. -/
theorem keccak_pi :
    ∃ pi, verifier.hash.KECCAK_PI = ok pi ∧ pi.val.map (·.val) = (List.range 25).map keccakPi := by
  obtain ⟨pi, hpi, hv⟩ := Permutation.keccak_pi_spec
  refine ⟨pi, hpi, List.ext_getElem (by simp) fun k h1 h2 ↦ ?_⟩
  have hk : k < 25 := by simpa using h2
  have hl : k < pi.val.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hv k hk, getElem!_pos pi.val k hl]

/-! ## The permutation -/

/-- **`keccak_f` is Keccak-f[1600]**, the statement's. -/
theorem keccak_f_eq (a : Array Std.U64 25#usize) :
    ∃ a', verifier.hash.keccak_f a = ok a' ∧ toState a' = keccakF1600 (toState a) :=
  keccak_f_spec a

/-! ## The sponge -/

/-- **`xor_block`**: the 17 lanes of a block of at least 136 bytes XORed into the first 17 of the
state, the state the statement's `absorbBlockWith` permutes. The Rust takes `&[u8; RATE]`; the
extraction takes a slice (patch 05), hence the hypothesis. -/
theorem xor_block_eq (state : Array Std.U64 25#usize) (block : Slice Std.U8)
    (h : 136 ≤ block.length) :
    ∃ state', verifier.hash.xor_block state block = ok state' ∧
      toState state' = Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane (toState state) i ^^^ littleEndianLane (bytes block.val) i
        else Keccak.lane (toState state) i := by
  obtain ⟨state', h', hl⟩ := Sponge.xor_block_lanes state block h
  refine ⟨state', h', Permutation.toState_of_lanes state' _ fun i ↦ ?_⟩
  rw [hl i.val i.isLt, lane_toState state i.val i.isLt]
  rfl

/-- **`keccak_hash` is Keccak-256**, the statement's, over Keccak-f[1600]. -/
theorem keccak_hash_eq (data : Slice Std.U8) :
    ∃ d, verifier.hash.keccak_hash data = ok d ∧ toDigest d = keccak256 (bytes data.val) := by
  obtain ⟨d, hd, hb⟩ := keccak_hash_spec data
  exact ⟨d, hd, toDigest_of_bytes d _ hb⟩

/-- `keccak_hash`, as bytes: the 32 bytes of the statement's Keccak-256 of the data's bytes. -/
theorem keccak_hash_bytes (data : Slice Std.U8) :
    ∃ d, verifier.hash.keccak_hash data = ok d ∧
      bytes d.val = digestBytes (keccak256 (bytes data.val)) :=
  keccak_hash_spec data

/-! ## Digests -/

/-- `Digest::clone` returns the digest. -/
theorem digest_clone_eq (d : verifier.hash.Digest) :
    verifier.hash.Digest.Insts.CoreCloneClone.clone d = ok d := rfl

/-- `Digest::eq` is equality. -/
theorem digest_eq_eq (a b : verifier.hash.Digest) :
    ∃ r, verifier.hash.Digest.Insts.CoreCmpPartialEqDigest.eq a b = ok r ∧ (r = true ↔ a = b) :=
  Digest.array_eq a b

/-- The closure of `Digest::words`: word `i` of the digest, and the digest. -/
theorem digest_words_closure_call_mut (d : verifier.hash.Digest) (i : Std.Usize) (hi : i.val < 4) :
    ∃ x, verifier.hash.Digest.words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut d i =
        ok (x, d) ∧ lane x = littleEndianLane (bytes d.val) i.val :=
  Digest.words_closure d i hi

/-- The closure of `Digest::words`, called once: word `i` of the digest. -/
theorem digest_words_closure_call_once (d : verifier.hash.Digest) (i : Std.Usize)
    (hi : i.val < 4) :
    ∃ x, verifier.hash.Digest.words.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once d i =
        ok x ∧ lane x = littleEndianLane (bytes d.val) i.val := by
  obtain ⟨x, hx, hl⟩ := Digest.words_closure d i hi
  exact ⟨x, (Keccak256Proofs.bind_of_eq hx _).trans rfl, hl⟩

/-- **`Digest::words`**: the digest's four words. -/
theorem digest_words_eq (d : verifier.hash.Digest) :
    ∃ w, verifier.hash.Digest.words d = ok w ∧ toWords w = toDigest d := by
  obtain ⟨w, hw, hl⟩ := Digest.words_spec d
  exact ⟨w, hw, congrArg Vector.ofFn (funext fun i ↦ hl i.val i.isLt)⟩

/-- **`Digest::halves`**: the statement's `digestHalves`. -/
theorem digest_halves_eq (d : verifier.hash.Digest) :
    ∃ h, verifier.hash.Digest.halves d = ok h ∧
      (toE h.1, toE h.2) = digestHalves (toDigest d) := by
  obtain ⟨w, hw, hwd⟩ := digest_words_eq d
  have h0 := Keccak256Proofs.Hasher.array_index_usize w 0#usize (by decide)
  have h1 := Keccak256Proofs.Hasher.array_index_usize w 1#usize (by decide)
  have h2 := Keccak256Proofs.Hasher.array_index_usize w 2#usize (by decide)
  have h3 := Keccak256Proofs.Hasher.array_index_usize w 3#usize (by decide)
  have hnew : ∀ c0 c1 c2, verifier.field.E.new c0 c1 c2 = ok { c0, c1, c2 } := fun _ _ _ ↦ rfl
  refine ⟨({ c0 := w.val[(0#usize).val]!, c1 := w.val[(1#usize).val]!, c2 := 0#u64 },
    { c0 := w.val[(2#usize).val]!, c1 := w.val[(3#usize).val]!, c2 := 0#u64 }), ?_, ?_⟩
  · unfold verifier.hash.Digest.halves
    refine (Keccak256Proofs.bind_of_eq hw _).trans ?_
    refine (Keccak256Proofs.bind_of_eq h0 _).trans ?_
    refine (Keccak256Proofs.bind_of_eq h1 _).trans ?_
    refine (Keccak256Proofs.bind_of_eq h2 _).trans ?_
    refine (Keccak256Proofs.bind_of_eq h3 _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (hnew _ _ _) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq (hnew _ _ _) _).trans rfl
  · rw [← hwd]
    rfl

end Hash

end VerifierProofs
