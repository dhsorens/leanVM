import VerifierProofs.Layout.Slot
import VerifierProofs.FieldExtra.Loops

/-!
# `stacked_blocks`: the columns with a block of their own in the stack

`stacked_blocks` against the columns the statement's `placementsOf` stacks, both as the columns
`isBlock` holds of.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.KeccakGkr (usize_ok_of_val)

/-- Whether a global column has a block of its own in the stack, by its number: it is no slot of
`q_keccak` and no `KECCAK` word. -/
def isBlock (column : ℕ) : Bool :=
  (slotOf column).isNone && !(decide (114 ≤ column) && decide (column < 170))

/-- The statement's `KECCAK` virtual columns, by their numbers. -/
theorem mem_keccakVirtualColumns (column : ℕ) :
    column ∈ keccakVirtualColumns ↔ 114 ≤ column ∧ column < 170 := by
  obtain ⟨-, hout, hcnt⟩ := keccak_cols
  have hbase : globalColumnBases.getD opKeccak 0 = 73 := by
    rw [globalColumnBases_eq]
    rfl
  simp only [keccakVirtualColumns, hbase, hout, hcnt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro h
    exact ⟨column - 114, by omega, by omega⟩

/-- **The columns the statement stacks** are those `isBlock` holds of. -/
theorem blockCols_eq (n : ℕ) :
    ((List.range n).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns) =
      (List.range n).filter isBlock := by
  refine List.filter_congr fun c _ ↦ ?_
  simp only [keccakSlot_eq, mem_keccakVirtualColumns, isBlock]
  by_cases h1 : (slotOf c).isNone <;> by_cases h2 : 114 ≤ c <;> by_cases h3 : c < 170 <;>
    simp [h1, h2, h3]

/-- One turn of `stacked_blocks`'s loop: the column is kept if it has a block of its own. -/
theorem stacked_blocks_body (base i i' e : Std.Usize) (hbase : base.val = 73)
    (blocks : alloc.vec.Vec Std.Usize) (hlen : blocks.length ≤ i.val) (hie : i.val < e.val)
    (hnext : core.IteratorRange.next core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e } =
      ok (some i, { start := i', «end» := e })) :
    ∃ blocks', layout.stacked_blocks_loop.body base { start := i, «end» := e } blocks =
        ok (.cont ({ start := i', «end» := e }, blocks')) ∧
      blocks'.val = if isBlock i.val then blocks.val ++ [i] else blocks.val := by
  obtain ⟨o, ho, hov⟩ := qkeccak_slot_spec i
  obtain ⟨lo, hlo, hlov⟩ := Multilinear.usize_add base 41#usize (by scalar_tac)
  obtain ⟨hi, hhi, hhiv⟩ := Multilinear.usize_add base 97#usize (by scalar_tac)
  have hlov' : lo.val = 114 := by rw [hlov, hbase]; rfl
  have hhiv' : hi.val = 170 := by rw [hhiv, hbase]; rfl
  have houtput : (if lo <= i then do
        let i2 ← layout.KECCAK_CNT
        let i3 ← base + i2
        ok (decide (i < i3))
      else ok false) = ok (decide (114 ≤ i.val) && decide (i.val < 170)) := by
    by_cases h : lo ≤ i
    · have h' : 114 ≤ i.val := by rw [← hlov']; exact h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), KECCAK_CNT_eq, Aeneas.Std.bind_ok, hhi,
        Aeneas.Std.bind_ok]
      simp [h', ← hhiv']
    · have h' : ¬ 114 ≤ i.val := by rw [← hlov']; exact h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      simp [h']
  have hnone : core.option.Option.is_none o = ok (slotOf i.val).isNone := by
    rw [← hov]
    cases o <;> simp [core.option.Option.is_none, core.option.Option.is_some]
  unfold layout.stacked_blocks_loop.body
  by_cases hb : isBlock i.val
  · obtain ⟨blocks', hpush, hpushv⟩ := Loops.vec_push blocks i (by scalar_tac)
    have hb' := hb
    simp only [isBlock, Bool.and_eq_true, Bool.not_eq_true'] at hb'
    refine ⟨blocks', ?_, by rw [hpushv, hb]; rfl⟩
    exact (bind_of_eq hnext _).trans ((bind_of_eq KECCAK_OUT_eq _).trans ((bind_of_eq hlo _).trans
      ((bind_of_eq houtput _).trans ((bind_of_eq ho _).trans ((bind_of_eq hnone _).trans (by
        simp only [hb'.1, hb'.2, ↓reduceIte, Bool.false_eq_true]
        exact (bind_of_eq hpush _).trans rfl))))))
  · refine ⟨blocks, ?_, by simp [hb]⟩
    refine (bind_of_eq hnext _).trans ((bind_of_eq KECCAK_OUT_eq _).trans ((bind_of_eq hlo _).trans
      ((bind_of_eq houtput _).trans ((bind_of_eq ho _).trans ((bind_of_eq hnone _).trans ?_)))))
    simp only [isBlock, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hb
    by_cases h1 : (slotOf i.val).isNone = true
    · simp [h1, hb h1]
    · simp [h1]

/-- **`stacked_blocks`**: the columns with a block of their own, in order. -/
theorem stacked_blocks_spec (columns : Std.Usize) :
    ∃ v, layout.stacked_blocks columns = ok v ∧
      v.val.map (·.val) = (List.range columns.val).filter isBlock := by
  obtain ⟨a, base, ha, hbase, hbasev⟩ := keccak_base
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new Std.Usize
  unfold layout.stacked_blocks layout.stacked_blocks_loop
  rust_steps [ha, hbase, hv0]
  refine Loops.range_loop _ columns
    (fun i (acc : alloc.vec.Vec Std.Usize) ↦
      acc.val.map (·.val) = (List.range i).filter isBlock) _ ?_ ?_ 0#usize v0 (by scalar_tac)
    (by simp [hv0v])
  · intro i acc hi hinv
    exact ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl,
      by rw [hinv, hi]⟩
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i columns hi
    have hlen : acc.length ≤ i.val := by
      have := congrArg List.length hinv
      rw [List.length_map] at this
      show acc.val.length ≤ _
      rw [this]
      exact (List.length_filter_le _ _).trans (by simp)
    obtain ⟨acc', hbody, hacc'⟩ := stacked_blocks_body base i i' columns hbasev acc hlen hi hnext
    refine ⟨i', acc', hi', hbody, ?_⟩
    rw [hacc', hi', List.range_succ, List.filter_append]
    by_cases hb : isBlock i.val
    · simp [hb, hinv]
    · simp [hb, hinv]

end VerifierProofs.Layout
