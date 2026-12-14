import Keccak256Proofs.Bytes
import Keccak256Proofs.Bind

/-!
# The tweakable hash, its address and the framing

`keccak256::th` is the truncated Keccak-256 of `P ‖ A ‖ x` (`th_spec`, from `HasherSpec`), and
`th_digests` the same over values laid end to end (`th_digests_spec`). `keccak256::adrs` lays out
FIPS 205's compressed address, the statement's `address` (`adrs_spec`), and `keccak256::frame` the
pure framing of a context, `0 ‖ len ‖ context` (`frame_spec`). Both schemes hash through these.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)

namespace Keccak256Proofs

/-! ## The address -/

/-- `a[i] = x`. -/
theorem array_update_eq {α : Type} {N : Std.Usize} (a : Array α N) (i : Std.Usize) (x : α)
    (h : i.val < N.val) : ∃ a', a.update i x = ok a' ∧ a'.val = a.val.set i.val x := by
  have hs : a.update i x ⦃ a' => a'.val = a.val.set i.val x ⦄ := by
    step*
  exact WP.spec_imp_exists hs

/-- Byte `i` of a number, as the statement's big-endian bytes take it. -/
theorem byte_extract {w : ℕ} (v : BitVec w) (i : ℕ) :
    UInt8.ofBitVec (v.extractLsb' (8 * i) 8) = (v.toNat / 256 ^ i).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem bigEndian_one (x : ℕ) : bigEndian 1 x = [x.toUInt8] := by
  simp [bigEndian]

/-- `u64::to_be_bytes` is the statement's `bigEndian 8`. -/
theorem bigEndian_u64_to_be_bytes (x : Std.U64) :
    bytes (Aeneas.Std.core.num.U64.to_be_bytes x).val = bigEndian 8 x.val := by
  have h : x.bv.toBEBytes = [x.bv.extractLsb' (8 * 7) 8, x.bv.extractLsb' (8 * 6) 8,
      x.bv.extractLsb' (8 * 5) 8, x.bv.extractLsb' (8 * 4) 8, x.bv.extractLsb' (8 * 3) 8,
      x.bv.extractLsb' (8 * 2) 8, x.bv.extractLsb' (8 * 1) 8, x.bv.extractLsb' (8 * 0) 8] := by
    simp [BitVec.toBEBytes, BitVec.toLEBytes]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_bits
  simp only [Aeneas.Std.core.num.U64.to_be_bytes, Array.from_val, h, bytes, List.map_cons,
    List.map_nil]
  show [UInt8.ofBitVec (x.bv.extractLsb' (8 * 7) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 6) 8),
    UInt8.ofBitVec (x.bv.extractLsb' (8 * 5) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 4) 8),
    UInt8.ofBitVec (x.bv.extractLsb' (8 * 3) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 2) 8),
    UInt8.ofBitVec (x.bv.extractLsb' (8 * 1) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 0) 8)] = _
  simp only [byte_extract]
  rfl

/-- `u32::to_be_bytes` is the statement's `bigEndian 4`. -/
theorem bigEndian_u32_to_be_bytes (x : Std.U32) :
    bytes (Aeneas.Std.core.num.U32.to_be_bytes x).val = bigEndian 4 x.val := by
  have h : x.bv.toBEBytes = [x.bv.extractLsb' (8 * 3) 8, x.bv.extractLsb' (8 * 2) 8,
      x.bv.extractLsb' (8 * 1) 8, x.bv.extractLsb' (8 * 0) 8] := by
    simp [BitVec.toBEBytes, BitVec.toLEBytes]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bits
  simp only [Aeneas.Std.core.num.U32.to_be_bytes, Array.from_val, h, bytes, List.map_cons,
    List.map_nil]
  show [UInt8.ofBitVec (x.bv.extractLsb' (8 * 3) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 2) 8),
    UInt8.ofBitVec (x.bv.extractLsb' (8 * 1) 8), UInt8.ofBitVec (x.bv.extractLsb' (8 * 0) 8)] = _
  simp only [byte_extract]
  rfl

/-- The writes of `adrs` into a zeroed array, as one list. -/
theorem adrs_layout {α : Type} (z i t : α) (A B C D : List α) (hA : A.length = 8)
    (hB : B.length = 4) (hC : C.length = 4) (hD : D.length = 4) :
    ((((((List.replicate 22 z).set 0 i).setSlice! 1 A).set 9 t).setSlice! 10 B).setSlice! 14 C).setSlice!
      18 D = [i] ++ A ++ [t] ++ B ++ C ++ D := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7,
      A = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match A, hA with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  have four : ∀ l : List α, l.length = 4 → ∃ a b c d, l = [a, b, c, d] := by
    intro l hl
    match l, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four B hB
  obtain ⟨c0, c1, c2, c3, rfl⟩ := four C hC
  obtain ⟨d0, d1, d2, d3, rfl⟩ := four D hD
  simp [List.setSlice!, List.replicate]

/-- **`adrs`** lays out the statement's `address`: the layer on one byte, the tree on eight, the
type on one, then the key pair and the two words on four each, big endian. The layer is cut to its
low byte by both. -/
theorem adrs_spec (layer : Std.Usize) (tree : Std.U64) (typ : Std.U8)
    (keypair word2 word3 : Std.U32) :
    ∃ a, keccak256.adrs layer tree typ keypair word2 word3 = ok a ∧
      bytes a.val = address layer.val tree.val typ.val keypair.val word2.val word3.val := by
  obtain ⟨out, hout, houtv⟩ := array_repeat 22#usize core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u8
  obtain ⟨out1, hout1, hout1v⟩ := array_update_eq out 0#usize (UScalar.cast .U8 layer) (by decide)
  obtain ⟨s, back, hidx, hsv, hback⟩ := array_index_mut_range out1 1#usize 9#usize (by decide)
    (by decide)
  have hc := copy_from_slice_u8 s (Aeneas.Std.core.num.U64.to_be_bytes tree).to_slice
    (by simp [Slice.length, hsv, List.slice])
  obtain ⟨out3, hout3, hout3v⟩ := array_update_eq (back (Aeneas.Std.core.num.U64.to_be_bytes tree).to_slice)
    9#usize typ (by decide)
  obtain ⟨s3, back1, hidx1, hs3v, hback1⟩ := array_index_mut_range out3 10#usize 14#usize
    (by decide) (by decide)
  have hc1 := copy_from_slice_u8 s3 (Aeneas.Std.core.num.U32.to_be_bytes keypair).to_slice
    (by simp [Slice.length, hs3v, List.slice])
  obtain ⟨s6, back2, hidx2, hs6v, hback2⟩ := array_index_mut_range
    (back1 (Aeneas.Std.core.num.U32.to_be_bytes keypair).to_slice) 14#usize 18#usize
    (by decide) (by decide)
  have hc2 := copy_from_slice_u8 s6 (Aeneas.Std.core.num.U32.to_be_bytes word2).to_slice
    (by simp [Slice.length, hs6v, List.slice])
  obtain ⟨s9, back3, hidx3, hs9v, hback3⟩ := array_index_mut_range
    (back2 (Aeneas.Std.core.num.U32.to_be_bytes word2).to_slice) 18#usize 22#usize
    (by decide) (by decide)
  have hc3 := copy_from_slice_u8 s9 (Aeneas.Std.core.num.U32.to_be_bytes word3).to_slice
    (by simp [Slice.length, hs9v, List.slice])
  refine ⟨back3 (Aeneas.Std.core.num.U32.to_be_bytes word3).to_slice, ?_, ?_⟩
  · unfold keccak256.adrs
    refine (bind_of_eq hout _).trans ?_
    refine (bind_of_eq (v := UScalar.cast .U8 layer) rfl _).trans ?_
    refine (bind_of_eq hout1 _).trans ?_
    refine (bind_of_eq hidx _).trans ?_
    refine (bind_of_eq (u64_to_be_bytes tree) _).trans ?_
    refine (bind_of_eq (v := (Aeneas.Std.core.num.U64.to_be_bytes tree).to_slice) rfl _).trans ?_
    refine (bind_of_eq hc _).trans ?_
    refine (bind_of_eq hout3 _).trans ?_
    refine (bind_of_eq hidx1 _).trans ?_
    refine (bind_of_eq (u32_to_be_bytes keypair) _).trans ?_
    refine (bind_of_eq (v := (Aeneas.Std.core.num.U32.to_be_bytes keypair).to_slice) rfl _).trans ?_
    refine (bind_of_eq hc1 _).trans ?_
    refine (bind_of_eq hidx2 _).trans ?_
    refine (bind_of_eq (u32_to_be_bytes word2) _).trans ?_
    refine (bind_of_eq (v := (Aeneas.Std.core.num.U32.to_be_bytes word2).to_slice) rfl _).trans ?_
    refine (bind_of_eq hc2 _).trans ?_
    refine (bind_of_eq hidx3 _).trans ?_
    refine (bind_of_eq (u32_to_be_bytes word3) _).trans ?_
    refine (bind_of_eq (v := (Aeneas.Std.core.num.U32.to_be_bytes word3).to_slice) rfl _).trans ?_
    exact (bind_of_eq hc3 _).trans rfl
  · have hl : b8 (UScalar.cast .U8 layer) = layer.val.toUInt8 := by
      apply UInt8.toNat_inj.mp
      show (UScalar.cast .U8 layer).val = _
      simp [UScalar.cast_val_eq]
    have ht : b8 typ = typ.val.toUInt8 := by
      apply UInt8.toNat_inj.mp
      show typ.val = _
      simp
    rw [hback3, hback2, hback1, hout3v, hback, hout1v, houtv]
    have e0 : (0#usize).val = 0 := rfl
    have e1 : (1#usize).val = 1 := rfl
    have e9 : (9#usize).val = 9 := rfl
    have e10 : (10#usize).val = 10 := rfl
    have e14 : (14#usize).val = 14 := rfl
    have e18 : (18#usize).val = 18 := rfl
    have e22 : (22#usize).val = 22 := rfl
    rw [e0, e1, e9, e10, e14, e18, e22]
    simp only [Array.to_slice, Slice.from_val]
    rw [adrs_layout _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)]
    simp only [bytes_append, bigEndian_u64_to_be_bytes, bigEndian_u32_to_be_bytes, address]
    simp only [bytes, List.map_cons, List.map_nil, hl, ht, bigEndian_one]

/-! ## The framing -/

/-- An element of a slice, by an index within it. -/
theorem slice_index_eq {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize)
    (h : i.val < s.length) : Slice.index_usize s i = ok (s.val[i.val]!) := by
  have hs : Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by
    step*
    rw [x_post1, getElem!_pos s.val i.val x_post]
  obtain ⟨x, hx, rfl⟩ := WP.spec_imp_exists hs
  exact hx

/-- Writing the first of the trailing fill. -/
theorem set_fill {α : Type} (p : List α) (z x : α) (m : ℕ) :
    (p ++ List.replicate (m + 1) z).set p.length x = p ++ [x] ++ List.replicate m z := by
  simp [List.replicate_succ]

/-- **`frame`'s loop** from byte `k`: the rest of the context copied after the two header bytes. -/
theorem frame_loop_spec {F : Std.Usize} (context : Slice Std.U8) (c : Std.U8)
    (out : Array Std.U8 F) (k : Std.Usize) (hk : k.val ≤ context.length)
    (hF : F.val = context.length + 2)
    (hout : out.val = [0#u8, c] ++ context.val.take k.val ++
      List.replicate (context.length - k.val) 0#u8) :
    ∃ a, keccak256.frame_loop context out k = ok a ∧ a.val = [0#u8, c] ++ context.val := by
  apply WP.spec_imp_exists
  unfold keccak256.frame_loop
  apply loop.spec_decr_nat (fun x : Array Std.U8 F × Std.Usize => context.length - x.2.val)
    (fun x => x.2.val ≤ context.length ∧ x.1.val = [0#u8, c] ++ context.val.take x.2.val ++
      List.replicate (context.length - x.2.val) 0#u8)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho
    have hcl : context.length = context.val.length := rfl
    apply spec_of_exists
    by_cases hlt : j.val < context.length
    · have hjl : j < context.len := by scalar_tac
      have hadd : 2#usize + j ⦃ r => r.val = 2 + j.val ⦄ := by step*
      obtain ⟨i2, hi2, hi2v⟩ := WP.spec_imp_exists hadd
      obtain ⟨o', ho', ho'v⟩ := array_update_eq o i2 context.val[j.val]! (by omega)
      have hadd1 : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄ := by step*
      obtain ⟨j1, hj1, hj1v⟩ := WP.spec_imp_exists hadd1
      refine ⟨.cont (o', j1), ?_, ⟨by show j1.val ≤ _; omega, ?_⟩, by show _ - j1.val < _ - j.val; omega⟩
      · unfold keccak256.frame_loop.body
        simp only [core.slice.Slice.len, rust_primitives.slice.slice_length]
        refine (bind_of_eq (v := context.len) rfl _).trans ?_
        simp only [hjl, ↓reduceIte]
        refine (bind_of_eq (slice_index_eq context j hlt) _).trans ?_
        refine (bind_of_eq hi2 _).trans ?_
        refine (bind_of_eq ho' _).trans ?_
        exact (bind_of_eq hj1 _).trans rfl
      · show o'.val = [0#u8, c] ++ context.val.take j1.val ++
          List.replicate (context.length - j1.val) 0#u8
        have hlen : ([0#u8, c] ++ context.val.take j.val).length = i2.val := by
          simp; omega
        rw [ho'v, ho, ← hlen, show context.length - j.val = (context.length - j1.val) + 1 by omega,
          set_fill, hj1v, List.take_succ_eq_append_getElem (by omega),
          getElem!_pos context.val j.val (by omega)]
        simp
    · have hjl : ¬ j < context.len := by scalar_tac
      refine ⟨.done o, ?_, ?_⟩
      · unfold keccak256.frame_loop.body
        simp only [core.slice.Slice.len, rust_primitives.slice.slice_length]
        refine (bind_of_eq (v := context.len) rfl _).trans ?_
        simp only [hjl, ↓reduceIte]
      · show o.val = _
        rw [ho, show context.length - j.val = 0 by omega, List.take_of_length_le (by omega)]
        simp
  · exact ⟨hk, hout⟩

/-- **`frame`**: `0 ‖ len(context) ‖ context`, for a context of fewer than 256 bytes into an array
two bytes longer. -/
theorem frame_spec (F : Std.Usize) (context : Slice Std.U8) (hF : F.val = context.length + 2)
    (hc : context.length < 256) :
    ∃ a, keccak256.frame F context = ok a ∧
      bytes a.val = [0, UInt8.ofNat context.length] ++ bytes context.val := by
  have hcl : context.length = context.val.length := rfl
  have hadd : context.len + 2#usize ⦃ r => r.val = context.length + 2 ∧ r = F ⦄ := by
    have := F.hBounds
    step*
  obtain ⟨i1, hi1, hi1v, rfl⟩ := WP.spec_imp_exists hadd
  have hlt : context.len < 256#usize := by scalar_tac
  obtain ⟨out, hout, houtv⟩ := array_repeat i1 core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u8
  obtain ⟨o1, ho1, ho1v⟩ := array_update_eq out 1#usize (UScalar.cast .U8 context.len) (by
    show 1 < i1.val; omega)
  obtain ⟨a, ha, hav⟩ := frame_loop_spec context (UScalar.cast .U8 context.len) o1 0#usize
    (by simp) hF (by
      rw [ho1v, houtv, hF]
      show (List.replicate (context.length + 2) 0#u8).set 1 _ = _
      simp [List.replicate_succ])
  refine ⟨a, ?_, ?_⟩
  · unfold keccak256.frame
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length]
    refine (bind_of_eq (v := context.len) rfl _).trans ?_
    refine (bind_of_eq hi1 _).trans ?_
    simp only [massert, ↓reduceIte, hlt]
    refine (bind_of_eq (v := ()) rfl _).trans ?_
    refine (bind_of_eq (v := ()) rfl _).trans ?_
    refine (bind_of_eq hout _).trans ?_
    refine (bind_of_eq (v := UScalar.cast .U8 context.len) rfl _).trans ?_
    exact (bind_of_eq ho1 _).trans ha
  · have hl : b8 (UScalar.cast .U8 context.len) = UInt8.ofNat context.length := by
      apply UInt8.toNat_inj.mp
      show (UScalar.cast .U8 context.len).val = _
      simp [UScalar.cast_val_eq]
    rw [hav]
    simp only [bytes, List.map_append, List.map_cons, List.map_nil, hl]
    rfl

/-! ## The tweakable hash -/

section
variable {π : KeccakState → KeccakState}

/-- **`th`**: the truncated Keccak-256 of `P ‖ A ‖ x`. -/
theorem th_spec (H : HasherSpec π) (p : Array Std.U8 18#usize) (a : Array Std.U8 22#usize)
    (x : Slice Std.U8) :
    ∃ d, keccak256.th p a x = ok d ∧
      toDigest d = truncateHash (Id.run (keccakHash (inId π)
        (hasherInput (toDigest p) (bytes a.val) (bytes x.val)))) := by
  obtain ⟨h0, hnew, habs0⟩ := H.new
  obtain ⟨h1, b1, hu1, habs1, -⟩ := H.update h0 [] p.to_slice habs0
  obtain ⟨h2, b2, hu2, habs2, -⟩ := H.update h1 _ a.to_slice habs1
  obtain ⟨h3, b3, hu3, habs3, -⟩ := H.update h2 _ x habs2
  obtain ⟨d, hf, hd⟩ := H.finalize h3 _ habs3
  obtain ⟨r, hr, hrv⟩ := truncate_eq d
  refine ⟨r, ?_, ?_⟩
  · simp [keccak256.th, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hnew, hu1,
      hu2, hu3, hf, hr]
  · have hin : hasherInput (toDigest p) (bytes a.val) (bytes x.val) =
        [] ++ bytes p.to_slice.val ++ bytes a.to_slice.val ++ bytes x.val := by
      simp [hasherInput, littleEndianBytes_toDigest, Array.to_slice]
    rw [hin]
    exact toDigest_truncate _ d r hd hrv

/-- **`th_digests`**: `th` of the values' bytes, one value after the other. -/
theorem th_digests_spec (H : HasherSpec π) {K : Std.Usize} (p : Array Std.U8 18#usize)
    (a : Array Std.U8 22#usize) (values : Array (Array Std.U8 18#usize) K)
    (hlen : 18 * K.val ≤ Usize.max) :
    ∃ d, keccak256.th_digests p a values = ok d ∧
      toDigest d = truncateHash (Id.run (keccakHash (inId π)
        (hasherInput (toDigest p) (bytes a.val) (bytes ((values.val.map Array.val).flatten))))) := by
  have hflat : ((values.val.map Array.val).flatten).length ≤ Usize.max := by
    rw [flat_length]; simpa using hlen
  obtain ⟨d, hd, hval⟩ := th_spec H p a (Slice.from _ hflat)
  refine ⟨d, ?_, ?_⟩
  · have hs : core.array.Array.as_slice values = ok values.to_slice := rfl
    unfold keccak256.th_digests
    rw [hs]
    simp only [Aeneas.Std.bind_ok]
    unfold core.slice.SliceArray.as_flattened
    have hv : values.to_slice.val = values.val := by simp [Array.to_slice]
    simp only [hv, hflat, ↓reduceDIte, Aeneas.Std.bind_ok]
    exact hd
  · rw [hval, slice_from_val]

end

end Keccak256Proofs
