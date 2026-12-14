import LeanSphincsProofs.Defs
import Keccak256Proofs.Bytes
import Keccak256Proofs.Path

/-!
# What the proofs share

Big-endian numbers and their bits, as the statement reads them out of a digest (`Sphincs.toNat`,
`bigEndian`); a byte string cut into records (`Sphincs.chunks`); and the statement's lists in `Id`.
The library models the extraction calls and the arithmetic of bytes read as numbers, which
leanXMSS's proofs use too, are in `Keccak256Proofs` (`../keccak256`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

/-! ## Big-endian numbers -/

/-- The big-endian number of a byte string is the little-endian number of its reverse. -/
theorem toNat_eq_leNat_reverse (l : List UInt8) : Sphincs.toNat l = leNat l.reverse := by
  simp [Sphincs.toNat, leNat, List.foldr_reverse, Nat.add_comm]

/-- Byte `q` of a byte string, read out of its big-endian number. -/
theorem toNat_byte (l : List UInt8) (q : ℕ) (hq : q < l.length) :
    Sphincs.toNat l / 256 ^ (l.length - 1 - q) % 256 = l[q].toNat := by
  have h := leNat_byte l.reverse (l.length - 1 - q) (by simp; omega)
  rw [List.getElem_reverse] at h
  rw [toNat_eq_leNat_reverse, h]
  congr 2
  omega

/-- `k` bits of a number, read from the byte that holds them. -/
theorem bits_of_byte (n q s k : ℕ) (h : s + k ≤ 8) :
    n / 2 ^ (8 * q + s) % 2 ^ k = n / 256 ^ q % 256 / 2 ^ s % 2 ^ k := by
  have h1 : ∀ x : ℕ, x / 2 ^ s % 2 ^ k = x % (2 ^ s * 2 ^ k) / 2 ^ s := fun x =>
    (Nat.mod_mul_right_div_self x (2 ^ s) (2 ^ k)).symm
  have hd : 2 ^ s * 2 ^ k ∣ 256 := by
    rw [← Nat.pow_add, show (256 : ℕ) = 2 ^ 8 by rfl]
    exact Nat.pow_dvd_pow 2 h
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul, show (2 : ℕ) ^ 8 = 256 by rfl, h1, h1,
    Nat.mod_mod_of_dvd _ hd]

/-- `k` bits of byte `q` of a string of `n` bytes, read out of its big-endian number. -/
theorem toNat_bits (l : List UInt8) (n q s k : ℕ) (hn : l.length = n) (hq : q < n)
    (h : s + k ≤ 8) :
    Sphincs.toNat l / 2 ^ (8 * (n - 1 - q) + s) % 2 ^ k = l[q]!.toNat / 2 ^ s % 2 ^ k := by
  subst hn
  rw [bits_of_byte _ _ _ _ h, toNat_byte l q hq, getElem!_pos l q hq]

/-- **`u32::to_be_bytes` is the statement's `bigEndian 4`.** -/
theorem bytes_u32_to_be_bytes (x : Std.U32) :
    bytes (Aeneas.Std.core.num.U32.to_be_bytes x).val = bigEndian 4 x.val := by
  have h : x.bv.toBEBytes = [x.bv.extractLsb' 24 8, x.bv.extractLsb' 16 8, x.bv.extractLsb' 8 8,
      x.bv.extractLsb' 0 8] := by
    simp [BitVec.toBEBytes, BitVec.toLEBytes]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bits
  simp only [Aeneas.Std.core.num.U32.to_be_bytes, Array.from_val, h, bytes, List.map_cons,
    List.map_nil, b8, bigEndian]
  have e : ∀ s : ℕ, UInt8.ofBitVec (x.bv.extractLsb' s 8) = (x.val / 2 ^ s).toUInt8 := fun s =>
    UInt8.toNat_inj.mp (by simp [Nat.shiftRight_eq_div_pow])
  simp [List.range, List.range.loop, e]

/-- The big-endian number of four bytes, on four bytes, is those bytes. -/
theorem bigEndian_toNat (l : List UInt8) (hl : l.length = 4) : bigEndian 4 (Sphincs.toNat l) = l := by
  match l, hl with
  | [a, b, c, d], _ =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    simp only [bigEndian, Sphincs.toNat, List.foldl_cons, List.foldl_nil, List.range,
      List.range.loop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega

/-- The number big-endian bytes spell, as Aeneas reads it. -/
theorem fromBEBytes_toNat (l : List Std.U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = Sphincs.toNat (bytes l) := by
  have h : ∀ l : List Std.U8, (l.map U8.bv).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      leNat (bytes l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, bytes, leNat_cons]; rfl
  rw [toNat_eq_leNat_reverse, BitVec.fromBEBytes, BitVec.toNat_cast, fromLEBytes_toNat,
    ← List.map_reverse, h, bytes, bytes, List.map_reverse]

/-- `u32::from_be_bytes`: the number the four bytes spell, most significant first. -/
theorem u32_from_be_bytes_val (a : Array Std.U8 4#usize) :
    (Aeneas.Std.core.num.U32.from_be_bytes a).val = Sphincs.toNat (bytes a.val) := by
  simp only [Aeneas.Std.core.num.U32.from_be_bytes, UScalar.val, BitVec.toNat_cast,
    fromBEBytes_toNat]

/-- `u64::from_be_bytes`: the number the eight bytes spell, most significant first. -/
theorem u64_from_be_bytes_val (a : Array Std.U8 8#usize) :
    (Aeneas.Std.core.num.U64.from_be_bytes a).val = Sphincs.toNat (bytes a.val) := by
  simp only [Aeneas.Std.core.num.U64.from_be_bytes, UScalar.val, BitVec.toNat_cast,
    fromBEBytes_toNat]

/-! ## Machine words -/

/-- `usize` has at least 32 bits. -/
theorem usize_size_ge : 2 ^ 32 ≤ Usize.size := by
  rw [Usize.size_def]
  exact Nat.pow_le_pow_right (by omega)
    (by cases System.Platform.numBits_eq <;> simp [Usize.numBits, *])

/-- A cast to `u32` of a number below `2^32` keeps it. -/
theorem cast_u32_val {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-! ## The layers' heights -/

theorem height_0 : Array.index_usize internals.LAYER_HEIGHTS 0#usize = ok 5#usize := by
  simp [internals.LAYER_HEIGHTS, Array.index_usize]

theorem height_1 : Array.index_usize internals.LAYER_HEIGHTS 1#usize = ok 5#usize := by
  simp [internals.LAYER_HEIGHTS, Array.index_usize]

theorem height_2 : Array.index_usize internals.LAYER_HEIGHTS 2#usize = ok 18#usize := by
  simp [internals.LAYER_HEIGHTS, Array.index_usize]

/-- `LAYER_HEIGHTS[l]` is the statement's height of layer `l`. -/
theorem layer_height (l : Std.Usize) (h : l.val < 3) :
    ∃ r : Std.Usize, Array.index_usize internals.LAYER_HEIGHTS l = ok r ∧
      r.val = layerHeights.getD l.val 0 := by
  have : l = 0#usize ∨ l = 1#usize ∨ l = 2#usize := by
    rcases (by omega : l.val = 0 ∨ l.val = 1 ∨ l.val = 2) with h | h | h
    · left; scalar_tac
    · right; left; scalar_tac
    · right; right; scalar_tac
  rcases this with rfl | rfl | rfl
  · exact ⟨_, height_0, rfl⟩
  · exact ⟨_, height_1, rfl⟩
  · exact ⟨_, height_2, rfl⟩

/-! ## Slices -/

/-- A slice of a slice, by a range within it. -/
theorem slice_index_range {T : Type} (s : Slice T) (r : core.ops.range.Range Std.Usize)
    (h1 : r.start.val ≤ r.«end».val) (h2 : r.«end».val ≤ s.length) :
    ∃ s', core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s r = ok s' ∧
      s'.val = List.slice r.start.val r.«end».val s.val := by
  have h1' : r.start ≤ r.«end» := by scalar_tac
  have h2' : r.«end».val ≤ s.val.length := h2
  simp [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, h1', h1,
    h2']

/-- A slice of an array, by a range within it. -/
theorem array_index_range {T : Type} {N : Std.Usize} (a : Array T N)
    (r : core.ops.range.Range Std.Usize) (h1 : r.start.val ≤ r.«end».val)
    (h2 : r.«end».val ≤ N.val) :
    ∃ s', core.Array.Insts.CoreOpsIndexIndex.index (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)) a r = ok s' ∧
      s'.val = List.slice r.start.val r.«end».val a.val := by
  obtain ⟨s, hs1, hs2⟩ := slice_index_range a.to_slice r h1 (by simpa [Slice.length] using h2)
  refine ⟨s, ?_, by simpa [Array.to_slice] using hs2⟩
  simp only [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, Aeneas.Std.bind_ok]
  exact hs1

/-! ## Records -/

/-- Hash values laid end to end, value by value. -/
theorem flat_eq (l : List (Array Std.U8 18#usize)) :
    flat l = (l.map fun a => bytes a.val).flatten := by
  simp [flat, bytes, List.map_flatten, Function.comp_def]

/-- Records of one length laid end to end, cut back into records. -/
theorem chunks_flatten {α : Type} [Inhabited α] (f : α → List UInt8) (k : ℕ) (hk : 0 < k)
    (l : List α) (h : ∀ x ∈ l, (f x).length = k) : chunks ((l.map f).flatten) k = l.map f := by
  have hn : ((l.map f).flatten.length + k - 1) / k = l.length := by
    rw [flatten_length_const f k l h, Nat.add_sub_assoc hk, Nat.mul_add_div hk,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  apply List.ext_getElem
  · rw [chunks, List.length_map, List.length_range, hn, List.length_map]
  · intro i h1 h2
    have hi : i < l.length := by simpa using h2
    simp only [chunks, List.getElem_map, List.getElem_range, flatten_chunk f k l i h hi,
      getElem!_pos l i hi]

/-- The chunks of hash values laid end to end are the values. -/
theorem chunks_flat (l : List (Array Std.U8 18#usize)) :
    chunks (flat l) 18 = l.map fun a => bytes a.val := by
  rw [flat_eq]
  exact chunks_flatten _ 18 (by decide) l (fun x _ => by simp)

/-- A byte of the statement's bytes is the Rust byte. -/
theorem bytes_getElem! (l : List Std.U8) (i : ℕ) (hi : i < l.length) :
    (bytes l)[i]!.toNat = (l[i]!).val := by
  rw [getElem!_pos (bytes l) i (by simpa using hi), getElem!_pos l i hi]
  simp [bytes, b8]

/-! ## The statement's lists, in `Id` -/

theorem id_mapM {α β : Type} (f : α → Id β) (l : List α) :
    Id.run (l.mapM f) = l.map fun a => Id.run (f a) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

end LeanSphincsProofs
