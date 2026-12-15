import VerifierProofs.Bytecode.Defs
import VerifierProofs.Merkle
import VerifierProofs.FieldExtra

/-!
# The Fiat-Shamir IV `Bytecode::new` hashes

`iv_preimage` (`crates/verifier/src/bytecode.rs`) appends every word's eight little-endian bytes
to the tag, and `Bytecode::new` hashes the result: the statement's `fiatShamirIv` of the words.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq bytes)
open verifier

namespace VerifierProofs.Bytecode

/-- The version tag's bytes, `"leanvm-v1"`. -/
theorem versionTag_eq : versionTag = [108, 101, 97, 110, 118, 109, 45, 118, 49] := by
  unfold versionTag
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  have hc : "leanvm-v1".toList = [Char.ofNat 108, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110,
      Char.ofNat 118, Char.ofNat 109, Char.ofNat 45, Char.ofNat 118, Char.ofNat 49] := by
    simp
  rw [hc]
  simp [List.utf8Encode, String.utf8EncodeChar]
  have hb : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray =
      ⟨#[108, 101, 97, 110, 118, 109, 45, 118, 49]⟩ := by
    cases h : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray with
    | mk d => rw [← List.data_toByteArray, h]
  rw [hb]
  decide +kernel

/-- One turn of `iv_preimage`'s loop on a word: its bytes appended. -/
theorem iv_preimage_body (iter iter' : core.slice.iter.Iter Std.U64) (word : Std.U64)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter =
      ok (some word, iter')) (acc : alloc.vec.Vec Std.U8) (h : acc.length + 8 ≤ Usize.max) :
    ∃ acc', bytecode.iv_preimage_loop.body iter acc = ok (.cont (iter', acc')) ∧
      bytes acc'.val = bytes acc.val ++ K.toBytes (toK word) := by
  obtain ⟨a, ha, hav⟩ := to_le_bytes_toK word
  obtain ⟨acc', hacc', hv⟩ := Merkle.extend_from_slice_u8 acc a.to_slice (by simpa using h)
  refine ⟨acc', ?_, by rw [hv, Keccak256Proofs.bytes_append, ← hav]; simp⟩
  unfold bytecode.iv_preimage_loop.body
  refine (bind_of_eq hnext _).trans ?_
  refine (bind_of_eq ha _).trans ?_
  refine (bind_of_eq (v := a.to_slice) rfl _).trans ?_
  exact (bind_of_eq hacc' _).trans rfl

/-- `iv_preimage`'s loop: the bytes of the words still to come, appended. -/
theorem iv_preimage_loop_spec : ∀ (l : List Std.U64) (iter : core.slice.iter.Iter Std.U64)
    (acc : alloc.vec.Vec Std.U8), iter.val = l → acc.length + 8 * l.length ≤ Usize.max →
    ∃ acc', bytecode.iv_preimage_loop iter acc = ok acc' ∧
      bytes acc'.val = bytes acc.val ++ (l.map toK).flatMap K.toBytes := by
  intro l
  induction l with
  | nil =>
    intro iter acc hl _
    refine ⟨acc, ?_, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show bytecode.iv_preimage_loop.body iter acc = _
    unfold bytecode.iv_preimage_loop.body
    exact (bind_of_eq (Merkle.iter_next_nil iter hl) _).trans rfl
  | cons word l ih =>
    intro iter acc hl hlen
    obtain ⟨iter', hnext, hl'⟩ := Merkle.iter_next_cons iter word l hl
    obtain ⟨acc1, hbody, hv1⟩ := iv_preimage_body iter iter' word hnext acc
      (by simp only [List.length_cons] at hlen; omega)
    have hlen1 : acc1.length = acc.length + 8 := by
      have := congrArg List.length hv1
      simpa [bytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using this
    obtain ⟨acc', hacc', hv⟩ := ih iter' acc1 hl'
      (by simp only [List.length_cons] at hlen; omega)
    refine ⟨acc', ?_, by rw [hv, hv1]; simp⟩
    exact (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) hbody).trans hacc'

/-- **The IV `Bytecode::new` computes** is the statement's `fiatShamirIv` of the words. The Rust
panics where the preimage's bytes do not fit a `usize`: the hypothesis. -/
theorem iv_spec (words : Slice Std.U64) (h : 9 + 8 * words.length ≤ Usize.max) :
    ∃ (s : Slice Std.U8) (v v1 : alloc.vec.Vec Std.U8) (d : hash.Digest),
      layout.TAG = ok s ∧ alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone s = ok v ∧
      bytecode.iv_preimage v words = ok v1 ∧ hash.keccak_hash v1 = ok d ∧
      toDigest d = fiatShamirIv (words.val.map toK) := by
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice (Array.make 9#usize [
      108#u8, 101#u8, 97#u8, 110#u8, 118#u8, 109#u8, 45#u8, 118#u8, 49#u8])
  obtain ⟨v, hv, hvv⟩ := Library.to_vec core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) s
  obtain ⟨v1, hv1, hv1v⟩ := iv_preimage_loop_spec words.val words v rfl (by
    show v.val.length + _ ≤ _
    rw [hvv, hsv]
    exact h)
  obtain ⟨d, hd, hdv⟩ := Hash.keccak_hash_eq v1
  refine ⟨s, v, v1, d, by unfold layout.TAG; exact hs, hv, ?_, hd, ?_⟩
  · unfold bytecode.iv_preimage
    exact (bind_of_eq (Merkle.slice_into_iter words) _).trans hv1
  · have htag : bytes (Array.make 9#usize [108#u8, 101#u8, 97#u8, 110#u8, 118#u8, 109#u8, 45#u8,
        118#u8, 49#u8] (by decide) : Array Std.U8 9#usize).val = versionTag := by
      rw [versionTag_eq]; decide
    rw [hdv, hv1v, hvv, hsv, htag]
    rfl

end VerifierProofs.Bytecode
