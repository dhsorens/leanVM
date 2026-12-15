import VerifierProofs.Bytecode.EvalMath
import VerifierProofs.RingSwitch
import VerifierProofs.FieldExtra
import Keccak256Proofs.Hasher

/-!
# The loops of `Bytecode::evaluate`

`block_value` and its two loops, and `Bytecode::evaluate`'s loop over the blocks, as extracted
from `crates/verifier/src/bytecode.rs`: each returns the sum `VerifierProofs/Bytecode/EvalMath.lean`
names (`blockValue`, and the sum over the blocks of `Bytecode.multilinearEval_wordsOf`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bytecode

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A sum over a list's first items, one more item along. -/
theorem sum_take_succ {α : Type} (l : List α) (g : α → E) (k : ℕ) (x : α) (h : l[k]? = some x) :
    ((l.take (k + 1)).map g).sum = ((l.take k).map g).sum + g x := by
  rw [List.take_add_one, h]
  simp

theorem BLOCK_LOG_val : bytecode.BLOCK_LOG.val = blockLog := by
  unfold bytecode.BLOCK_LOG
  rfl

/-- The weight a `block_value` entry's positions hold at `i`, zero past the weights. -/
def weightAt (low_weights : Slice field.E) (i : ℕ) : E := (low_weights.val.map toE).getD i 0

/-- `block_value`'s inner loop: the weights at an entry's positions, summed from zero. The Rust
indexes the weights by each position. -/
theorem entry_weight (block : Slice (field.K × alloc.vec.Vec Std.U16)) (low_weights : Slice field.E)
    (member : Std.Usize) (entry : field.K × alloc.vec.Vec Std.U16)
    (hentry : Slice.index_usize block member = ok entry)
    (hpos : ∀ i ∈ entryPositions entry, i < low_weights.length) (zero : field.E)
    (hzero : toE zero = 0) :
    ∃ w, bytecode.block_value_loop0_loop0 { start := 0#usize, «end» := Slice.len entry.2 } block
        low_weights member zero = ok w ∧
      toE w = ((entryPositions entry).map (weightAt low_weights)).sum := by
  obtain ⟨word, at_⟩ := entry
  unfold bytecode.block_value_loop0_loop0
  refine Loops.range_loop _ (Slice.len at_)
    (fun k (acc : field.E) ↦
      toE acc = (((entryPositions (word, at_)).take k).map (weightAt low_weights)).sum) _ ?_ ?_
    0#usize zero (by scalar_tac) (by simpa using hzero)
  · intro k acc hk hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge k _ (by omega)) _).trans rfl
    · have hk2 : (entryPositions (word, at_)).length ≤ k.val := by
        simp only [entryPositions, List.length_map]
        simpa using hk.ge
      rw [hinv, List.take_of_length_le hk2]
  · intro k acc hk hinv
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k (Slice.len at_) hk
    obtain ⟨p, hp, hpv⟩ := Library.vec_index at_ k (by simpa using hk)
    have hpmem : p.val ∈ entryPositions (word, at_) :=
      List.mem_map.mpr ⟨p, List.mem_of_getElem? hpv, rfl⟩
    have hcast : (UScalar.cast .Usize p).val = p.val := U16.cast_Usize_val_eq p
    obtain ⟨e, he, hev⟩ := Library.slice_index low_weights (UScalar.cast .Usize p) (by
      rw [hcast]; exact hpos _ hpmem)
    obtain ⟨acc', hadd, hacc'⟩ := E.add_assign_spec acc e
    refine ⟨k', acc', hk', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hentry _).trans ((bind_of_eq hp _).trans
        ((bind_of_eq (v := UScalar.cast .Usize p) rfl _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hadd _).trans rfl)))))
    · have hget : (entryPositions (word, at_))[k.val]? = some p.val := by
        simp [entryPositions, hpv]
      rw [hk', sum_take_succ _ _ _ _ hget, hacc', hinv]
      congr 1
      simp [weightAt, hcast ▸ hev]

/-- **`block_value`** is `blockValue` of the block at the weights: for each entry, the weights
at its positions summed, times its word. Every listed position is among the weights, which the
Rust indexes. -/
theorem block_value_spec (block : Slice (field.K × alloc.vec.Vec Std.U16))
    (low_weights : Slice field.E)
    (hpos : ∀ entry ∈ block.val, ∀ i ∈ entryPositions entry, i < low_weights.length) :
    ∃ e, bytecode.block_value block low_weights = ok e ∧
      toE e = blockValue (low_weights.val.map toE) block.val := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold bytecode.block_value bytecode.block_value_loop0
  rust_steps [hzero, Library.slice_len block]
  refine Loops.range_loop _ (Slice.len block)
    (fun k (acc : field.E) ↦ toE acc = blockValue (low_weights.val.map toE) (block.val.take k)) _
    ?_ ?_ 0#usize zero (by scalar_tac) (by simpa [blockValue] using hzerov)
  · intro k acc hk hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge k _ (by omega)) _).trans rfl
    · have hk2 : block.val.length ≤ k.val := by simpa using hk.ge
      rw [hinv, List.take_of_length_le hk2]
  · intro k acc hk hinv
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k (Slice.len block) hk
    obtain ⟨entry, hentry, hentryv⟩ := Library.slice_index block k (by simpa using hk)
    obtain ⟨w, hw, hwv⟩ := entry_weight block low_weights k entry hentry
      (hpos entry (List.mem_of_getElem? hentryv)) zero hzerov
    obtain ⟨e, he, hev⟩ := E.mulK_spec w entry.1
    obtain ⟨acc', hadd, hacc'⟩ := E.add_assign_spec acc e
    refine ⟨k', acc', hk', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hentry _).trans
        ((bind_of_eq (Library.vec_len entry.2) _).trans ((bind_of_eq hw _).trans
        ((bind_of_eq hentry _).trans ((bind_of_eq he _).trans ((bind_of_eq hadd _).trans rfl))))))
    · rw [hk', hacc', hinv, hev, hwv]
      unfold blockValue
      rw [sum_take_succ _ _ _ _ hentryv]
      rfl

/-- The term of `Bytecode::evaluate`'s sum for block `j`: its high weight times its
`blockValue` at the low weights, zero past the blocks. -/
def blockTerm (blocks : List (alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16)))
    (low high : List E) (j : ℕ) : E :=
  high.getD j 0 * (blocks[j]?.map fun block ↦ blockValue low block.val).getD 0

/-- **`Bytecode::evaluate`'s loop**: the blocks' terms, summed from zero, over the blocks the
high weights reach. -/
theorem evaluate_loop_spec (blocks : alloc.vec.Vec (alloc.vec.Vec (field.K × alloc.vec.Vec Std.U16)))
    (low_weights high_weights : alloc.vec.Vec field.E) (count : Std.Usize)
    (hcount : count.val = min blocks.length high_weights.length)
    (hpos : ∀ block ∈ blocks.val, ∀ entry ∈ block.val, ∀ i ∈ entryPositions entry,
      i < low_weights.length)
    (zero : field.E) (hzero : toE zero = 0) :
    ∃ e, bytecode.Bytecode.evaluate_loop { start := 0#usize, «end» := count } blocks low_weights
        high_weights zero = ok e ∧
      toE e = ((List.range count.val).map
        (blockTerm blocks.val (low_weights.val.map toE) (high_weights.val.map toE))).sum := by
  unfold bytecode.Bytecode.evaluate_loop
  refine Loops.range_loop _ count
    (fun k (acc : field.E) ↦ toE acc = ((List.range k).map
      (blockTerm blocks.val (low_weights.val.map toE) (high_weights.val.map toE))).sum) _ ?_ ?_
    0#usize zero (by scalar_tac) (by simpa using hzero)
  · intro k acc hk hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge k _ (by omega)) _).trans rfl
    · rw [hinv, hk]
  · intro k acc hk hinv
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k count hk
    obtain ⟨h, hh, hhv⟩ := Library.vec_index high_weights k (by omega)
    obtain ⟨block, hblock, hblockv⟩ := Library.vec_index blocks k (by omega)
    obtain ⟨v, hv, hvv⟩ := block_value_spec block low_weights
      (hpos block (List.mem_of_getElem? hblockv))
    obtain ⟨e, he, hev⟩ := E.mul_spec h v
    obtain ⟨acc', hadd, hacc'⟩ := E.add_assign_spec acc e
    refine ⟨k', acc', hk', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hh _).trans ((bind_of_eq hblock _).trans
        ((bind_of_eq (Library.vec_deref block) _).trans
        ((bind_of_eq (Library.vec_deref low_weights) _).trans ((bind_of_eq hv _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hadd _).trans rfl)))))))
    · rw [hk', List.sum_range_succ, hacc', hinv, hev, hvv]
      congr 1
      simp [blockTerm, hhv, hblockv]

/-- The size check of `Bytecode::evaluate`. -/
theorem size_check (b : bytecode.Bytecode) (point : Slice field.E)
    (h : point.length < 64 → 2 ^ point.length ≤ Usize.max) :
    (if Slice.len point < 64#usize then do
        let i1 ← 1#usize <<< Slice.len point
        ok (b, decide (b.len = i1))
      else ok (b, false)) =
      ok (b, decide (point.length < 64 ∧ b.len.val = 2 ^ point.length)) := by
  by_cases hlt : point.val.length < 64
  · have hlt' : Slice.len point < 64#usize := by scalar_tac
    obtain ⟨z, hz, hzv⟩ := Library.usize_shl_one (Slice.len point) (by simpa using h hlt)
    rw [ite_eq_left hlt']
    refine (bind_of_eq hz _).trans ?_
    congr 2
    have : (b.len = z) ↔ b.len.val = 2 ^ point.val.length := by
      rw [UScalar.eq_equiv, hzv]; simp
    simp [Slice.length, this, hlt]
  · have hlt' : ¬ Slice.len point < 64#usize := by scalar_tac
    rw [ite_eq_right hlt']
    simp [Slice.length, hlt]

end VerifierProofs.Bytecode
