import VerifierProofs.KeccakGkr.Defs
import VerifierProofs.Multilinear

/-!
# The Keccak reduction's constants

`keccak.rs`'s constants and the sizes a `KeccakShape` gives, each as the value it evaluates to and,
where the statement has it, the statement's (`Statement/Verifier/Layout.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

/-- A `usize` computation that returns a value as large as `n` returns `n`. -/
theorem usize_ok_of_val {m : RustM Std.Usize} (n : Std.Usize) (h : m ⦃ r => r.val = n.val ⦄) :
    m = ok n := by
  obtain ⟨r, hr, hv⟩ := WP.spec_imp_exists h
  rw [hr, (UScalar.eq_equiv r n).2 hv]

theorem PACK_BITS_eq : keccak.PACK_BITS = 4#usize := by unfold keccak.PACK_BITS; rfl

theorem EMBED_BITS_eq : keccak.EMBED_BITS = 24#usize := by unfold keccak.EMBED_BITS; rfl

theorem STATE_LANES_eq : hash.STATE_LANES = 25#usize := by unfold hash.STATE_LANES; rfl

theorem ROUNDS_eq : hash.ROUNDS = 24#usize := by unfold hash.ROUNDS; rfl

theorem K_BITS_eq : layout.K_BITS = 64#usize := by unfold layout.K_BITS; rfl

/-- `PACK`: sixteen steps to a pack. -/
theorem PACK_eq : keccak.PACK = ok 16#usize := by
  obtain ⟨n, hn, hnv⟩ := Library.usize_shl_one 4#usize (by scalar_tac)
  unfold keccak.PACK keccak.PACK_BITS
  rw [hn, (UScalar.eq_equiv n 16#usize).2 hnv]

/-- `PRODUCT_BITS`: the statement's `productBits`. -/
theorem PRODUCT_BITS_eq : keccak.PRODUCT_BITS = ok 47#usize := by
  refine usize_ok_of_val _ ?_
  unfold keccak.PRODUCT_BITS keccak.EMBED_BITS
  step*

/-- `BITS`: the statement's `keccakBits`. -/
theorem BITS_eq : keccak.BITS = ok 1600#usize := by
  refine usize_ok_of_val _ ?_
  unfold keccak.BITS hash.STATE_LANES
  step*

/-- `OUTPUT_WORDS`: the statement's `keccakOutputWords`. -/
theorem OUTPUT_WORDS_eq : keccak.OUTPUT_WORDS = ok 35#usize := by
  have h26 : 25#usize + 1#usize = ok 26#usize := usize_ok_of_val _ (by step*)
  have h35 : 26#usize + keccak.WINDOW_OFFSETS.to_slice.len = ok 35#usize := by
    refine usize_ok_of_val _ ?_
    have h9 : keccak.WINDOW_OFFSETS.to_slice.len.val = 9 := by simp
    step*
  unfold keccak.OUTPUT_WORDS hash.STATE_LANES
  exact (bind_of_eq h26 _).trans ((bind_of_eq (v := keccak.WINDOW_OFFSETS.to_slice) rfl _).trans
    ((bind_of_eq (Library.slice_len _) _).trans h35))

/-- `QKECCAK_SLOTS`: the statement's `qkeccakSlots`. -/
theorem QKECCAK_SLOTS_eq : layout.QKECCAK_SLOTS = ok 50#usize := by
  refine usize_ok_of_val _ ?_
  unfold layout.QKECCAK_SLOTS hash.STATE_LANES hash.ROUNDS layout.KECCAK_DEPTH
  step*

/-- `FLAG_SLOT`: the statement's `flagSlot`. -/
theorem FLAG_SLOT_eq : keccak.FLAG_SLOT = ok 52#usize := by
  refine usize_ok_of_val _ ?_
  unfold keccak.FLAG_SLOT layout.KECCAK_FLAG_COL
  rw [QKECCAK_SLOTS_eq]
  step*

/-- `FILL_SLOT`: the statement's `fillSlot`. -/
theorem FILL_SLOT_eq : keccak.FILL_SLOT = ok 53#usize := by
  refine usize_ok_of_val _ ?_
  unfold keccak.FILL_SLOT layout.KECCAK_FILL1_COL
  rw [QKECCAK_SLOTS_eq]
  step*

theorem keccakSegments_eq : keccakSegments = 2 := by decide

theorem keccakSegmentBits_eq : keccakSegmentBits = 1 := by decide

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide

theorem keccakOutputWords_eq : keccakOutputWords = 35 := by decide

theorem keccakInputWords_eq : keccakInputWords = 21 := by decide

theorem flagSlot_eq : flagSlot = 52 := by decide

theorem fillSlot_eq : fillSlot = 53 := by decide

/-- `&v[b..]` within the vector. -/
theorem vec_index_from {T : Type} (v : Slice T) (b : Std.Usize) (h : b.val ≤ v.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
        (v : alloc.vec.Vec T) { start := b } = ok r ∧ r.val = v.val.drop b.val := by
  obtain ⟨r, hr, hrv⟩ := Library.slice_index_from v b h
  refine ⟨r, ?_, hrv⟩
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  exact (bind_of_eq (Library.vec_deref v) _).trans hr

end VerifierProofs.KeccakGkr
