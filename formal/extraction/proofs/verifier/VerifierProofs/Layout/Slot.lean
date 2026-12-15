import VerifierProofs.Layout.Consts
import VerifierProofs.Layout.Library

/-!
# `qkeccak_slot`: the `q_keccak` slot of a global column

`qkeccak_slot` against the statement's `keccakSlot`, both as the same function of the column's
number (`slotOf`).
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

theorem QKECCAK_SPARE_eq : layout.QKECCAK_SPARE = ok 14#usize := by
  obtain ⟨lg, hlg, hlgv⟩ := Multilinear.log2_ceil_spec (UScalar.cast .U64 50#usize)
  have hv : lg.val = 6 := by
    rw [hlgv, show (UScalar.cast .U64 50#usize).val = 50 by scalar_tac]
    decide
  obtain ⟨p, hp, hpv⟩ := Library.usize_shl_one lg (by rw [hv]; scalar_tac)
  have hsub : p - 50#usize = ok 14#usize := by
    refine usize_ok_of_val _ ?_
    have : p.val = 64 := by rw [hpv, hv]; rfl
    step*
  unfold layout.QKECCAK_SPARE
  rw [KeccakGkr.QKECCAK_SLOTS_eq, Aeneas.Std.bind_ok]
  exact (bind_of_eq (v := UScalar.cast .U64 50#usize) rfl _).trans ((bind_of_eq hlg _).trans
    ((bind_of_eq hp _).trans hsub))

/-- `spare_local` below the input lanes: the column itself. -/
theorem spare_local_lt (k : Std.Usize) (h : k.val < 16) : layout.spare_local k = ok k := by
  unfold layout.spare_local
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [KECCAK_IN_eq]; scalar_tac))]

/-- The position of a local column among the spare slots' columns: itself below the spare
slots' count, none from there on. -/
theorem spare_position (val : Std.Usize) :
    ∃ it, core.iter.traits.iterator.Iterator.position.default
        (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator
          core.Usize.Insts.CoreIterRangeStep)
        layout.qkeccak_slot.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
        { start := 0#usize, «end» := 14#usize } val =
      ok (if val.val < 14 then some val else none, it) := by
  unfold core.iter.traits.iterator.Iterator.position.default
    core.iter.traits.iterator.iter_position core.iter.traits.iterator.iter_position_loop
  suffices main : ∃ r : Option Std.Usize × core.ops.range.Range Std.Usize,
      loop (fun x : core.ops.range.Range Std.Usize × Std.Usize × Std.Usize ↦
        core.iter.traits.iterator.iter_position_loop.body
          (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator
            core.Usize.Insts.CoreIterRangeStep)
          layout.qkeccak_slot.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool x.1 x.2.1 x.2.2)
        ({ start := 0#usize, «end» := 14#usize }, val, 0#usize) = ok r ∧
      r.1 = if val.val < 14 then some val else none by
    obtain ⟨r, hr, hpost⟩ := main
    exact ⟨r.2, by rw [← hpost]; exact hr⟩
  refine Keccak256Proofs.Hasher.loop_induct _
    (fun x : core.ops.range.Range Std.Usize × Std.Usize × Std.Usize ↦
      x.1.«end» = 14#usize ∧ x.2.1 = val ∧ x.1.start = x.2.2 ∧ x.2.2.val ≤ 14 ∧
        x.2.2.val ≤ val.val)
    (fun r : Option Std.Usize × core.ops.range.Range Std.Usize ↦
      r.1 = if val.val < 14 then some val else none)
    (fun x : core.ops.range.Range Std.Usize × Std.Usize × Std.Usize ↦ 14 - x.2.2.val) ?_
    ({ start := 0#usize, «end» := 14#usize }, val, 0#usize)
    ⟨rfl, rfl, rfl, by scalar_tac, by scalar_tac⟩
  rintro ⟨⟨s, e⟩, c, i⟩ ⟨he, hc, hs, hi, hiv⟩
  simp only at he hc hs hi hiv ⊢
  subst he hc hs
  unfold core.iter.traits.iterator.iter_position_loop.body
  by_cases hlt : s.val < 14
  · obtain ⟨s', hs', hnext⟩ := Keccak256Proofs.range_next_lt s 14#usize hlt
    have hcall : layout.qkeccak_slot.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        c s = ok (decide (s = c), c) := by
      unfold layout.qkeccak_slot.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
      rw [spare_local_lt s (by omega)]
      exact Aeneas.Std.bind_ok _ _
    by_cases heq : s = c
    · refine ⟨.done (some s, { start := s', «end» := 14#usize }), ?_, ?_⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hcall _).trans (by simp [heq]))
      · simp [← heq, hlt]
    · obtain ⟨i', hi', hi'v⟩ := Multilinear.usize_add s 1#usize (by scalar_tac)
      have hi'v' : i'.val = s.val + 1 := hi'v
      have hs'i : s' = i' := UScalar.eq_of_val_eq (by rw [hs', hi'v'])
      have hne : s.val ≠ c.val := fun h ↦ heq (UScalar.eq_of_val_eq h)
      refine ⟨.cont ({ start := s', «end» := 14#usize }, c, i'), ?_, ⟨rfl, rfl, hs'i, ?_, ?_⟩, ?_⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hcall _).trans
          (by simp [heq]; exact bind_of_eq hi' _))
      · show i'.val ≤ 14
        omega
      · show i'.val ≤ c.val
        omega
      · show 14 - i'.val < 14 - s.val
        omega
  · refine ⟨.done (none, { start := s, «end» := 14#usize }), ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge s 14#usize (by scalar_tac)) _).trans rfl
    · have : ¬ c.val < 14 := by omega
      simp [this]

/-- The `q_keccak` slot of a global column, by its number: past the `KECCAK` table's base, its
first fourteen columns ride the spare slots and its input lanes are the slots of their lanes. -/
def slotOf (column : ℕ) : Option ℕ :=
  if column < 73 then none
  else if column - 73 < 14 then some (50 + (column - 73))
  else if 16 ≤ column - 73 ∧ column - 73 < 41 then some (column - 73 - 16)
  else none

/-- The `KECCAK` table's first global column. -/
theorem keccak_base : ∃ a base, layout.GLOBAL_COLUMN_BASES = ok a ∧
    Array.index_usize a layout.OP_KECCAK = ok base ∧ base.val = 73 := by
  obtain ⟨a, ha, hav⟩ := GLOBAL_COLUMN_BASES_val
  obtain ⟨base, hbase, hbasev⟩ := array_index a layout.OP_KECCAK (by
    rw [OP_KECCAK_eq]
    simp)
  refine ⟨a, base, ha, hbase, ?_⟩
  have h5 : (5#usize : Std.Usize).val = 5 := rfl
  rw [OP_KECCAK_eq, h5] at hbasev
  have := congrArg (·[5]?) hav
  simp only [List.getElem?_map, hbasev, Option.map_some] at this
  simpa [bases] using this

/-- **`qkeccak_slot`**: the slot of the column's number. -/
theorem qkeccak_slot_spec (column : Std.Usize) :
    ∃ o, layout.qkeccak_slot column = ok o ∧
      Option.map (fun x : Std.Usize ↦ x.val) o = slotOf column.val := by
  obtain ⟨a, base, ha, hbase, hbasev⟩ := keccak_base
  unfold layout.qkeccak_slot
  rust_steps [ha, hbase]
  by_cases hlt : column.val < 73
  · refine ⟨none, ?_, by simp [slotOf, hlt]⟩
    exact (bind_of_eq (Whir.Config.checked_sub_none column base (by omega)) _).trans
      ((bind_of_eq Whir.Config.option_branch_none _).trans (Whir.Config.option_residual_none _))
  · obtain ⟨val, hval, hvalv⟩ := Whir.Config.checked_sub_some column base (by omega)
    obtain ⟨it, hpos⟩ := spare_position val
    rust_steps [hval, Whir.Config.option_branch_some val, QKECCAK_SPARE_eq, hpos]
    by_cases hspare : val.val < 14
    · obtain ⟨slot, hslot, hslotv⟩ := Multilinear.usize_add 50#usize val (by scalar_tac)
      refine ⟨some slot, ?_, ?_⟩
      · simp only [hspare, ↓reduceIte]
        exact (bind_of_eq KeccakGkr.QKECCAK_SLOTS_eq _).trans ((bind_of_eq hslot _).trans rfl)
      · have h50 : (50#usize : Std.Usize).val = 50 := rfl
        have hc : column.val - 73 < 14 := by omega
        simp [slotOf, hlt, hslotv, h50, hvalv, hbasev, hc]
    · simp only [hspare, ↓reduceIte]
      rust_steps [KECCAK_OUT_eq, range_contains layout.KECCAK_IN 41#usize val]
      have h16 : layout.KECCAK_IN.val = 16 := by rw [KECCAK_IN_eq]; rfl
      have h41 : (41#usize : Std.Usize).val = 41 := rfl
      have hc : ¬ column.val - 73 < 14 := by omega
      rw [h16, h41]
      by_cases hlane : 16 ≤ val.val ∧ val.val < 41
      · obtain ⟨d, hd, hdv⟩ := Multilinear.usize_sub val layout.KECCAK_IN (by omega)
        refine ⟨some d, ?_, ?_⟩
        · simp only [hlane, and_self, decide_true, core.bool.Bool.then, ↓reduceIte]
          exact (bind_of_eq hd _).trans rfl
        · have hlane' : 16 ≤ column.val - 73 ∧ column.val - 73 < 41 := by omega
          simp [slotOf, hlt, hc, hlane', hdv, h16, hvalv, hbasev]
      · refine ⟨none, ?_, ?_⟩
        · simp only [hlane, decide_false, core.bool.Bool.then]
          rfl
        · have hlane' : ¬ (16 ≤ column.val - 73 ∧ column.val - 73 < 41) := by omega
          simp only [slotOf, hlt, hc, hlane', ↓reduceIte]
          rfl

/-! ## The statement's -/

theorem globalColumnBases_eq : globalColumnBases = bases := by decide +kernel

theorem keccak_cols : keccakIn = 16 ∧ keccakOut = 41 ∧ keccakCnt = 97 := by decide +kernel

theorem spare_cols : keccakCommitted.take qkeccakSpare = List.range 14 := by decide +kernel

theorem qkeccakSlots_eq : qkeccakSlots = 50 := by decide

/-- The position of a column among the spare slots' columns. -/
theorem idxOf?_spare (l : ℕ) :
    (List.range 14).idxOf? l = if l < 14 then some l else none := by
  by_cases h : l < 14
  · interval_cases l <;> rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), List.idxOf?, List.findIdx?_eq_none_iff]
    intro x hx
    have : x < 14 := List.mem_range.mp hx
    exact beq_false_of_ne (by omega)

/-- **The statement's `keccakSlot`** is the slot of the column's number. -/
theorem keccakSlot_eq (column : ℕ) : keccakSlot column = slotOf column := by
  obtain ⟨hin, -, -⟩ := keccak_cols
  have hbase : globalColumnBases.getD opKeccak 0 = 73 := by
    rw [globalColumnBases_eq]
    rfl
  simp only [keccakSlot, keccakSlotOf, hbase, hin, spare_cols, qkeccakSlots_eq, idxOf?_spare,
    slotOf]
  by_cases hlt : column < 73
  · simp [hlt, show ¬ 73 ≤ column by omega]
  · simp only [hlt, show 73 ≤ column by omega, ↓reduceIte]
    by_cases hlane : 16 ≤ column - 73 ∧ column - 73 < 41
    · simp [hlane, show ¬ column - 73 < 14 by omega]
    · simp only [hlane, ↓reduceIte]
      by_cases hs : column - 73 < 14 <;> simp [hs]

end VerifierProofs.Layout
