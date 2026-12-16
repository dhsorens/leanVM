import PcsProofs.Basis.Terms

/-!
# The bytes of an element of `E`

`F192::to_le_bytes` lays the three limbs out least significant byte first, so bit `b` of byte
`j` is coordinate `8j + b` of the element.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Basis

/-- The eight bytes of a limb, least significant first. -/
def limbBytes (x : Std.U64) : List Std.U8 := (List.range 8).map (Keccak256Proofs.Sponge.leByte x)

/-- `u64::to_le_bytes` is the limb's bytes. -/
theorem u64_le_bytes (x : Std.U64) :
    ∃ a, core.num.U64.to_le_bytes x = ok a ∧ a.val = limbBytes x :=
  Keccak256Proofs.array_from_fn_eq 8#usize
    core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 x
    (Keccak256Proofs.Sponge.leByte x) (fun i hi ↦ Keccak256Proofs.Sponge.to_le_bytes_closure x i hi)

/-- Three writes of eight over twenty-four. -/
theorem three_writes {α : Type} (A B C : List α) (z : α) (hA : A.length = 8) (hB : B.length = 8)
    (hC : C.length = 8) :
    (((List.replicate 24 z).setSlice! 0 A).setSlice! 8 B).setSlice! 16 C = A ++ B ++ C := by
  have h24 : List.replicate 24 z = [] ++ List.replicate 8 z ++ List.replicate 16 z := by
    rw [List.nil_append, ← List.replicate_add]
  have h16 : List.replicate 16 z = List.replicate 8 z ++ List.replicate 8 z :=
    List.replicate_add (n := 8) (m := 8) ..
  rw [h24, Keccak256Proofs.setSlice!_mid' _ _ _ _ 0 rfl (by simp [hA]), List.nil_append, h16,
    ← List.append_assoc, Keccak256Proofs.setSlice!_mid' _ _ _ _ 8 hA (by simp [hB]),
    ← List.append_nil (A ++ B ++ List.replicate 8 z),
    Keccak256Proofs.setSlice!_mid' _ _ _ _ 16 (by simp [hA, hB]) (by simp [hC]), List.append_nil]

/-- **`F192::to_le_bytes` is the bytes of the three limbs.** -/
theorem to_le_bytes_eq (x : F192) :
    ∃ a, stable_primitives.field.gf2_64x3.F192.to_le_bytes x = ok a ∧
      a.val = limbBytes x.c0 ++ limbBytes x.c1 ++ limbBytes x.c2 := by
  obtain ⟨bytes, hbytes, hbv⟩ := Keccak256Proofs.array_repeat 24#usize core.U8.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u8
  obtain ⟨a0, ha0, ha0v⟩ := u64_le_bytes x.c0
  obtain ⟨a1, ha1, ha1v⟩ := u64_le_bytes x.c1
  obtain ⟨a2, ha2, ha2v⟩ := u64_le_bytes x.c2
  have hl : ∀ y, (limbBytes y).length = 8 := fun y ↦ by simp [limbBytes]
  obtain ⟨s, back, hidx, hsv, hback⟩ := Keccak256Proofs.array_index_mut_range_to bytes 8#usize
    (by decide)
  have hc := Keccak256Proofs.copy_from_slice_u8 s a0.to_slice (by
    simp [Slice.length, hsv, hbv, ha0v, hl])
  obtain ⟨s3, back1, hidx1, hs3v, hback1⟩ := Keccak256Proofs.array_index_mut_range
    (back a0.to_slice) 8#usize 16#usize (by decide) (by decide)
  have hc1 := Keccak256Proofs.copy_from_slice_u8 s3 a1.to_slice (by
    simp [Slice.length, hs3v, List.slice, hback, hbv, ha0v, ha1v, hl, List.setSlice!])
  obtain ⟨s6, back2, hidx2, hs6v, hback2⟩ := Keccak256Proofs.array_index_mut_range_from
    (back1 a1.to_slice) 16#usize (by decide)
  have hc2 := Keccak256Proofs.copy_from_slice_u8 s6 a2.to_slice (by
    simp [Slice.length, hs6v, hback1, hback, hbv, ha0v, ha1v, ha2v, hl, List.setSlice!])
  refine ⟨back2 a2.to_slice, ?_, ?_⟩
  · unfold stable_primitives.field.gf2_64x3.F192.to_le_bytes
    rust_run [hbytes, hidx, ha0, (rfl : core.array.Array.as_slice a0 = ok a0.to_slice), hc,
      hidx1, ha1, (rfl : core.array.Array.as_slice a1 = ok a1.to_slice), hc1, hidx2, ha2,
      (rfl : core.array.Array.as_slice a2 = ok a2.to_slice), hc2]
  · have h0 : a0.to_slice.val = limbBytes x.c0 := by rw [Array.val_to_slice, ha0v]
    have h1 : a1.to_slice.val = limbBytes x.c1 := by rw [Array.val_to_slice, ha1v]
    have h2 : a2.to_slice.val = limbBytes x.c2 := by rw [Array.val_to_slice, ha2v]
    rw [hback2, hback1, hback, hbv, h0, h1, h2]
    exact three_writes _ _ _ _ (hl _) (hl _) (hl _)

/-- Bit `b` of byte `n` of a limb is bit `8n + b` of the limb. -/
theorem limbBytes_bit (c : Std.U64) (n b : ℕ) (hn : n < 8) (hb : b < 8) :
    ((limbBytes c)[n]!).val.testBit b = c.val.testBit (8 * n + b) := by
  have hget : (limbBytes c)[n]! = Keccak256Proofs.Sponge.leByte c n := by
    rw [getElem!_pos _ _ (by simp [limbBytes, hn])]
    simp [limbBytes]
  rw [hget, Keccak256Proofs.Sponge.leByte_val, show (256 : ℕ) = 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

/-- An entry of three lists of eight, end to end. -/
theorem append3_get {α : Type} [Inhabited α] (A B C : List α) (hA : A.length = 8)
    (hB : B.length = 8) (j : ℕ) :
    (A ++ B ++ C)[j]! = if j < 8 then A[j]! else if j < 16 then B[j - 8]! else C[j - 16]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_append, hA, hB]
  split_ifs <;> first | rfl | omega

/-- **Bit `b` of byte `j` of an element's bytes is its coordinate `8j + b`.** -/
theorem le_bytes_bit (x : F192) (l : List Std.U8)
    (hl : l = limbBytes x.c0 ++ limbBytes x.c1 ++ limbBytes x.c2) (j b : ℕ) (hj : j < 24)
    (hb : b < 8) : (l[j]!).val.testBit b = coordE (toE x) (8 * j + b) := by
  have h8 : ∀ y, (limbBytes y).length = 8 := fun y ↦ by simp [limbBytes]
  subst hl
  rw [coordE, append3_get _ _ _ (h8 _) (h8 _)]
  by_cases h0 : j < 8
  · have hd : (8 * j + b) / 64 = 0 := by omega
    have hm : (8 * j + b) % 64 = 8 * j + b := by omega
    rw [hd, hm, ite_eq_left h0, limbBytes_bit _ _ _ h0 hb]
    rfl
  · by_cases h1 : j < 16
    · have hd : (8 * j + b) / 64 = 1 := by omega
      have hm : (8 * j + b) % 64 = 8 * (j - 8) + b := by omega
      rw [hd, hm, ite_eq_right h0, ite_eq_left h1, limbBytes_bit _ _ _ (by omega) hb]
      rfl
    · have hd : (8 * j + b) / 64 = 2 := by omega
      have hm : (8 * j + b) % 64 = 8 * (j - 16) + b := by omega
      rw [hd, hm, ite_eq_right h0, ite_eq_right h1, limbBytes_bit _ _ _ (by omega) hb]
      rfl

end PcsProofs.Basis
