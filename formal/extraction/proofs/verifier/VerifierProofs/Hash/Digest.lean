import VerifierProofs.Hash.Sponge

/-!
# Digests: bytes and words

A digest's 32 bytes and its four little-endian words determine each other (`lane_digestBytes`,
`digestBytes_lanes`); `Digest::words` reads the words (`words_spec`), and `eq` on byte arrays is
equality (`array_eq`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash
open Keccak256Proofs (lane64 toState bytes b8 leNat bind_of_eq)

namespace VerifierProofs.Hash

namespace Digest
open verifier

/-! ## A word and its eight bytes -/

/-- A word's bytes spell it. -/
theorem leNat_wordBytes (w : UInt64) : leNat (wordBytes w) = w.toNat := by
  have hw := w.toNat_lt
  simp [wordBytes, List.range_succ, leNat, Nat.shiftRight_eq_div_pow]
  omega

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

/-- The word of a word's bytes is the word. -/
theorem lane_wordBytes (w : UInt64) : littleEndianLane (wordBytes w) 0 = w := by
  apply UInt64.toNat_inj.mp
  rw [Keccak256Proofs.Hasher.lane_toNat _ _ (by simp [wordBytes_length]), Nat.mul_zero,
    List.drop_zero, List.take_of_length_le (by simp [wordBytes_length]), leNat_wordBytes]

/-- Byte strings of one length that spell the same number are equal. -/
theorem leNat_inj {l₁ l₂ : List UInt8} (h : l₁.length = l₂.length) (e : leNat l₁ = leNat l₂) :
    l₁ = l₂ := by
  rw [← Keccak256Proofs.littleEndianBytes_leNat _ l₁ rfl, e, h,
    Keccak256Proofs.littleEndianBytes_leNat _ l₂ rfl]

/-- The bytes of word `i` of a byte string are its bytes `8 i` to `8 i + 7`. -/
theorem wordBytes_lane (l : List UInt8) (i : ℕ) (h : 8 * i + 8 ≤ l.length) :
    wordBytes (littleEndianLane l i) = (l.drop (8 * i)).take 8 :=
  leNat_inj (by simp [wordBytes_length]; omega)
    (by rw [leNat_wordBytes, Keccak256Proofs.Hasher.lane_toNat l i h])

/-- Word `i` of a digest's bytes is its word `i`. -/
theorem lane_digestBytes (w : Digest256) (i : ℕ) (hi : i < 4) :
    littleEndianLane (digestBytes w) i = w[i] := by
  rw [Keccak256Proofs.Hasher.lane_slice, digestBytes, List.flatMap_def,
    Keccak256Proofs.flatten_chunk wordBytes 8 w.toList i (fun x _ ↦ wordBytes_length x)
      (by simpa using hi), lane_wordBytes]
  simp [hi]

/-- The bytes of the four words of 32 bytes are those bytes. -/
theorem digestBytes_lanes (l : List UInt8) (hl : l.length = 32) :
    digestBytes (Vector.ofFn fun i : Fin 4 ↦ littleEndianLane l i.val) = l := by
  rw [digestBytes, List.flatMap_def,
    Keccak256Proofs.flatten_of_chunks wordBytes 8 l _ 0 (fun i hi ↦ by
      have hi4 : i < 4 := by simpa using hi
      rw [Nat.zero_add, ← wordBytes_lane l i (by omega)]
      simp [hi4])]
  simp [hl]

/-! ## `Digest::words` -/

/-- The closure of `Digest::words`: word `i` of the digest's bytes, and the digest. -/
theorem words_closure (d : hash.Digest) (i : Std.Usize) (hi : i.val < 4) :
    ∃ x, hash.Digest.words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut d i =
        ok (x, d) ∧ lane64 x = littleEndianLane (bytes d.val) i.val := by
  have hmul : 8#usize * i ⦃ r => r.val = 8 * i.val ⦄ := by step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists hmul
  have hadd : i1 + 8#usize ⦃ r => r.val = 8 * i.val + 8 ⦄ := by step*
  obtain ⟨i2, hi2, hi2v⟩ := WP.spec_imp_exists hadd
  obtain ⟨s, hs, hsv⟩ :=
    Keccak256Proofs.Hasher.array_index_range d i1 i2 (by omega) (by simp; omega)
  have hlen : s.val.length = 8 := by simp [hsv, List.slice, hi1v, hi2v]; omega
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.Hasher.try_from_8 s hlen
  refine ⟨Aeneas.Std.core.num.U64.from_le_bytes a, ?_, ?_⟩
  · unfold hash.Digest.words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
    simp only [hi1, hi2, Aeneas.Std.bind_ok, hs, ha, core.result.Result.unwrap,
      core.num.U64.from_le_bytes, rust_primitives.arithmetic.from_le_bytes_u64]
  · apply UInt64.toNat_inj.mp
    rw [Keccak256Proofs.Hasher.from_le_bytes_toNat,
      Keccak256Proofs.Hasher.lane_toNat _ _ (by simp; omega), hav, hsv, hi1v, hi2v]
    simp [List.slice, bytes, List.map_take, List.map_drop]

/-- **`Digest::words`**: the four words of the digest's bytes. -/
theorem words_spec (d : hash.Digest) :
    ∃ w, hash.Digest.words d = ok w ∧
      ∀ i < 4, lane64 w.val[i]! = littleEndianLane (bytes d.val) i :=
  Keccak256Proofs.from_fn_pred 4#usize
    hash.Digest.words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 d
    (fun i x ↦ lane64 x = littleEndianLane (bytes d.val) i) (fun i hi ↦ words_closure d i hi)

/-! ## Equality of byte arrays -/

/-- The primitive under an array's element. -/
theorem array_index {α : Type} [Inhabited α] {N : Std.Usize} (a : Array α N) (i : Std.Usize)
    (h : i.val < N.val) : rust_primitives.slice.array_index a i = ok a.val[i.val]! := by
  have hs : (Array.to_slice a).index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
    step*
    rw [x_post1, getElem!_pos a.val i.val (by simpa using h)]
    simp
  obtain ⟨x, hx, rfl⟩ := WP.spec_imp_exists hs
  exact hx

/-- One turn of the loop of `[u8; N]`'s `eq`: on to the next byte when the two agree at `i`,
`false` when they differ, `true` past the end. -/
theorem eq_body {N : Std.Usize} (a b : Array Std.U8 N) (i : Std.Usize) (hi : i.val ≤ N.val) :
    ∃ r, core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body core.U8.Insts.CoreCmpPartialEqU8
        a b i = ok r ∧
      match r with
      | .cont i' => i'.val = i.val + 1 ∧ i.val < N.val ∧ a.val[i.val]! = b.val[i.val]!
      | .done r => if i.val < N.val then r = false ∧ a.val[i.val]! ≠ b.val[i.val]! else r = true := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
  by_cases hlt : i.val < N.val
  · have hlt' : i < N := by scalar_tac
    rw [ite_eq_left hlt', array_index a i hlt, Aeneas.Std.bind_ok, array_index b i hlt,
      Aeneas.Std.bind_ok]
    rw [show core.U8.Insts.CoreCmpPartialEqU8.eq a.val[i.val]! b.val[i.val]! =
      ok (a.val[i.val]! == b.val[i.val]!) from rfl, Aeneas.Std.bind_ok]
    generalize a.val[i.val]! = x
    generalize b.val[i.val]! = y
    by_cases heq : x = y
    · have hadd : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by step*
      obtain ⟨i', hi', hi'v⟩ := WP.spec_imp_exists hadd
      refine ⟨.cont i', ?_, hi'v, hlt, heq⟩
      rw [ite_eq_left (beq_iff_eq.mpr heq), hi', Aeneas.Std.bind_ok]
    · exact ⟨.done false, by rw [ite_eq_right (by simpa using heq)], by simp [hlt, heq]⟩
  · have hlt' : ¬ i < N := by scalar_tac
    exact ⟨.done true, by rw [ite_eq_right hlt'], by simp [hlt]⟩

/-- **`eq` on byte arrays** is equality. -/
theorem array_eq {N : Std.Usize} (a b : Array Std.U8 N) :
    ∃ r, core.Array.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 a b = ok r ∧
      (r = true ↔ a = b) := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  refine Keccak256Proofs.Permutation.loop_induct _
    (fun i : Std.Usize ↦ i.val ≤ N.val ∧ ∀ k < i.val, a.val[k]! = b.val[k]!)
    (fun r ↦ r = true ↔ a = b) (fun i ↦ N.val - i.val) ?_ 0#usize ⟨by simp, by simp⟩
  rintro i ⟨hi, hinv⟩
  obtain ⟨r, hr, hpost⟩ := eq_body a b i hi
  refine ⟨r, hr, ?_⟩
  cases r with
  | cont i' =>
    obtain ⟨hi', hlt, heq⟩ := hpost
    refine ⟨⟨by omega, fun k hk ↦ ?_⟩, by omega⟩
    by_cases hki : k = i.val
    · rw [hki, heq]
    · exact hinv k (by omega)
  | done r =>
    simp only at hpost ⊢
    split_ifs at hpost with hlt
    · obtain ⟨rfl, hne⟩ := hpost
      simp only [Bool.false_eq_true, false_iff]
      rintro rfl
      exact hne rfl
    · subst hpost
      simp only [true_iff]
      have hla : a.val.length = N.val := a.property
      have hlb : b.val.length = N.val := b.property
      refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (hla.trans hlb.symm) fun k h1 h2 ↦ ?_)
      have := hinv k (by omega)
      rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at this

end Digest

end VerifierProofs.Hash
