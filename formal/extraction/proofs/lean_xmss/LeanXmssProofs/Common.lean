import LeanXmssProofs.Defs
import Keccak256Proofs.Bytes
import Keccak256Proofs.Path
import Keccak256Proofs.Th

/-!
# What the proofs share

The library models only this crate's extraction calls, as equations: `u32::to_be_bytes` as the
statement's `bigEndian 4`, `u64::from_le_bytes` as the number its bytes spell, `&a[..e]`, an array's
iterator, and a loop with an invariant. What leanSPHINCS's proofs use too is in `Keccak256Proofs` (`../keccak256`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)
open lean_xmss
open Keccak256Proofs

namespace LeanXmssProofs

/-! ## Bytes of numbers -/

/-- **`u32::to_be_bytes` is the statement's `bigEndian 4`.** -/
theorem bytes_u32_to_be_bytes (x : Std.U32) :
    bytes (Aeneas.Std.core.num.U32.to_be_bytes x).val = bigEndian 4 x.val := by
  have h : x.bv.toBEBytes = [x.bv.extractLsb' 24 8, x.bv.extractLsb' 16 8, x.bv.extractLsb' 8 8,
      x.bv.extractLsb' 0 8] := by
    simp [BitVec.toBEBytes, BitVec.toLEBytes]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bits
  have hb : ∀ k, b8 ⟨x.bv.extractLsb' (8 * k) 8⟩ = (x.val / 256 ^ k).toUInt8 := by
    intro k
    apply UInt8.toNat_inj.mp
    show (x.bv.extractLsb' (8 * k) 8).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    simp
  simp only [Aeneas.Std.core.num.U32.to_be_bytes, Array.from_val, h, bytes, List.map_cons,
    List.map_nil, bigEndian]
  exact congrArg₂ List.cons (hb 3) (congrArg₂ List.cons (hb 2) (congrArg₂ List.cons (hb 1)
    (congrArg₂ List.cons (hb 0) rfl)))

/-- `u64::from_le_bytes`: the number its bytes spell. -/
theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (Aeneas.Std.core.num.U64.from_le_bytes a).val = leNat (bytes a.val) := by
  have h : ∀ l : List Std.U8, (l.map U8.bv).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      leNat (bytes l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, bytes, leNat_cons]; rfl
  simp only [Aeneas.Std.core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat, h]

/-- The number the bytes past the first `k` spell. -/
theorem leNat_drop : ∀ (l : List UInt8) (k : ℕ), leNat (l.drop k) = leNat l / 256 ^ k
  | l, 0 => by simp
  | [], k + 1 => by simp [leNat]
  | b :: bs, k + 1 => by
    have hb := b.toNat_lt
    rw [List.drop_succ_cons, leNat_drop bs k, leNat_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      show (b.toNat + 256 * leNat bs) / 256 = leNat bs by omega]

/-! ## The library models -/

/-- `&a[..e]`. -/
theorem array_index_range_to {α : Type} {N : Std.Usize} (a : Array α N) (e : Std.Usize)
    (he : e.val ≤ N.val) :
    ∃ s, core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α))
      a { «end» := e } = ok s ∧ s.val = a.val.take e.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, he]

/-- `&a[b..]`. -/
theorem array_index_range_from {α : Type} {N : Std.Usize} (a : Array α N) (b : Std.Usize)
    (hb : b.val ≤ N.val) :
    ∃ s, core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α))
      a { start := b } = ok s ∧ s.val = a.val.drop b.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, hb,
    List.slice]

/-- A loop whose body keeps an invariant and decreases a measure returns, with what the
invariant gives on leaving. -/
theorem loop_induct {α β : Type} (body : α → RustM (ControlFlow α β)) (inv : α → Prop)
    (Q : β → Prop) (μ : α → ℕ)
    (hstep : ∀ x, inv x → ∃ r, body x = ok r ∧
      (match r with
        | .cont x' => inv x' ∧ μ x' < μ x
        | .done y => Q y)) :
    ∀ x, inv x → ∃ y, loop body x = ok y ∧ Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    obtain ⟨r, hr, hpost⟩ := hstep x hx
    rw [loop.eq_def, hr, Aeneas.Std.bind_ok]
    cases r with
    | cont x' =>
      obtain ⟨hi, hlt⟩ := hpost
      exact ih _ (h ▸ hlt) x' rfl hi
    | done y => exact ⟨y, rfl, hpost⟩

/-- An array's iterator at its end gives nothing. -/
theorem into_iter_next_nil {α : Type} {N : Std.Usize} (it : core.array.iter.IntoIter α N)
    (h : it.val = []) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it = ok (.None, it) := by
  have h0 : Slice.len it = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [h]
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, h0]

/-- An array's iterator gives its next element and moves on. -/
theorem into_iter_next_cons {α : Type} {N : Std.Usize} (it : core.array.iter.IntoIter α N)
    (p : α) (ps : List α) (h : it.val = p :: ps) :
    ∃ it' : core.array.iter.IntoIter α N,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it = ok (.Some p, it') ∧
        it'.val = ps := by
  have h0 : Slice.len it ≠ 0#usize := by
    intro hc
    have := congrArg UScalar.val hc
    simp [h] at this
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, h0, rust_primitives.sequence.seq_remove, h]
  exact ⟨_, rfl, slice_from_val _ _⟩

/-- Writing `s` at `i` leaves what is before it, then `s`. -/
theorem take_setSlice! {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  have hl : l.take i ++ (l.drop i).take s.length ++ l.drop (i + s.length) = l := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hm := setSlice!_mid' (l.take i) ((l.drop i).take s.length) (l.drop (i + s.length)) s i
    (List.length_take_of_le (by omega))
    (by rw [List.length_take_of_le (by rw [List.length_drop]; omega)])
  rw [hl] at hm
  rw [hm, List.append_assoc, ← List.append_assoc, List.take_left' (by
    rw [List.length_append, List.length_take_of_le (by omega)])]

end LeanXmssProofs
