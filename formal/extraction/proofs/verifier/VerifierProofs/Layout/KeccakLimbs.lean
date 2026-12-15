import VerifierProofs.Layout.Instr
import VerifierProofs.KeccakGkr.WindowsRuns
import VerifierProofs.KeccakGkr.Windows
import VerifierProofs.Bus.Forms

/-!
# The `KECCAK` table's limbs

The Rust computes the cells' lanes (`keccak_cell_lanes`), the columns of the value bytes
(`value_column`, `keccak_limb_terms`) and those of a placed write (`keccak_place_limb_columns`,
`placed_limb`), which the statement gives as tables (`cellLanes`, `keccakLimbTerms`,
`keccakPlaceLimb`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq spec_of_exists)
open Keccak256Proofs.Permutation (exists_of_spec)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep)
open VerifierProofs.Library

theorem KECCAK_STATE_CELLS_eq : layout.KECCAK_STATE_CELLS = ok 13#usize := by
  unfold layout.KECCAK_STATE_CELLS layout.KECCAK_READS layout.KECCAK_CAP_CELLS
  exact KeccakGkr.usize_ok_of_val _ (by step*)

/-- An optional column, as a number. -/
def optVal (o : Option Std.Usize) : Option ℕ := o.map (·.val)

/-! ## `keccak_cell_lanes` -/

/-- A cell's lanes where the layout puts lanes `2c - 1` and `2c` there, lane `0` alone in cell
`0`. -/
theorem cell_shifted (cell : Std.Usize) (h : cell.val < 13) :
    (do
      let (o2, i1) ←
        match cell.val with
        | 0 => ok (core.option.Option.None, 0#usize)
        | _ => do
          let i2 ← 2#usize * cell
          let i3 ← i2 - 1#usize
          ok (core.option.Option.Some i3, i2)
      ok (o2, core.option.Option.Some i1) : RustM (Option Std.Usize × Option Std.Usize))
      ⦃ p => (optVal p.1, optVal p.2) =
        if cell.val = 0 then (none, some 0)
        else (some (2 * cell.val - 1), some (2 * cell.val)) ⦄ := by
  split
  · next h0 => simp [optVal, h0]
  · next h0 =>
    step*
    simp only [optVal, Option.map_some, *]
    split_ifs with hz
    · exact absurd hz h0
    · rfl

/-- **A cell's lanes**: the statement's `cellLanes`. -/
theorem cell_pair (odd : Bool) (cell : Std.Usize) (h : cell.val < 13) :
    (if odd then do
        let (o2, i1) ←
          match cell.val with
          | 0 => ok (core.option.Option.None, 0#usize)
          | _ => do
            let i2 ← 2#usize * cell
            let i3 ← i2 - 1#usize
            ok (core.option.Option.Some i3, i2)
        ok (o2, core.option.Option.Some i1)
      else
        if 0#usize <= cell then
          if cell < 8#usize then do
            let i1 ← 2#usize * cell
            let i2 ← i1 + 1#usize
            ok (core.option.Option.Some i1, core.option.Option.Some i2)
          else
            match cell.val with
            | 8 => ok (core.option.Option.Some 16#usize, core.option.Option.None)
            | _ => do
              let (o2, i1) ←
                match cell.val with
                | 0 => ok (core.option.Option.None, 0#usize)
                | _ => do
                  let i2 ← 2#usize * cell
                  let i3 ← i2 - 1#usize
                  ok (core.option.Option.Some i3, i2)
              ok (o2, core.option.Option.Some i1)
        else
          match cell.val with
          | 8 => ok (core.option.Option.Some 16#usize, core.option.Option.None)
          | _ => do
            let (o2, i1) ←
              match cell.val with
              | 0 => ok (core.option.Option.None, 0#usize)
              | _ => do
                let i2 ← 2#usize * cell
                let i3 ← i2 - 1#usize
                ok (core.option.Option.Some i3, i2)
            ok (o2, core.option.Option.Some i1) :
        RustM (Option Std.Usize × Option Std.Usize))
      ⦃ p => (optVal p.1, optVal p.2) = cellLanes odd cell.val ⦄ := by
  obtain ⟨p, hp, hpv⟩ := exists_of_spec (cell_shifted cell h)
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · next h8 =>
        have h8' : cell.val < 8 := by scalar_tac
        step*
        simp only [optVal, Option.map_some, cellLanes, *]
        simp
        split_ifs <;> first | rfl | omega
      · next h8 =>
        have h8' : 8 ≤ cell.val := by scalar_tac
        split
        · next heq => simp [optVal, cellLanes, heq]
        · next hne =>
          refine spec_of_exists ⟨p, hp, ?_⟩
          have hne' : cell.val ≠ 8 := fun h ↦ hne h
          rw [hpv]
          simp only [cellLanes]
          simp
          split_ifs <;> first | rfl | omega
    · next h0 => exact absurd (by scalar_tac : 0#usize ≤ cell) h0
  · refine spec_of_exists ⟨p, hp, ?_⟩
    rw [hpv]
    simp only [cellLanes]
    simp
    split_ifs <;> first | rfl | omega

/-- One turn of `keccak_cell_lanes`' loop: the cell's lanes, written at the cell. -/
theorem cell_step (odd : Bool) (lanes : Array (Option Std.Usize × Option Std.Usize) 13#usize)
    (cell : Std.Usize) (h : cell.val < 13) :
    ∃ (a : Array (Option Std.Usize × Option Std.Usize) 13#usize) (c' : Std.Usize)
      (p : Option Std.Usize × Option Std.Usize), layout.keccak_cell_lanes_loop.body odd lanes cell = ok (.cont (a, c')) ∧
      c'.val = cell.val + 1 ∧ a.val = lanes.val.set cell.val p ∧
      (optVal p.1, optVal p.2) = cellLanes odd cell.val := by
  obtain ⟨p, hp, hpv⟩ := exists_of_spec (cell_pair odd cell h)
  obtain ⟨a, ha, hav⟩ := Layout.array_update lanes cell p (by
    rw [lanes.property]
    exact h)
  obtain ⟨c', hc', hc'v⟩ := Multilinear.usize_add cell 1#usize (by scalar_tac)
  refine ⟨a, c', p, ?_, hc'v, hav, hpv⟩
  unfold layout.keccak_cell_lanes_loop.body
  refine (bind_of_eq KECCAK_STATE_CELLS_eq _).trans ?_
  have hlt : cell < 13#usize := by scalar_tac
  simp only [hlt, ↓reduceIte]
  exact (bind_of_eq hp _).trans ((bind_of_eq ha _).trans ((bind_of_eq hc' _).trans rfl))

/-- **`keccak_cell_lanes`**: the statement's `cellLanes` at each cell. -/
theorem cell_lanes_spec (odd : Bool) :
    ∃ a : Array (Option Std.Usize × Option Std.Usize) 13#usize,
      layout.keccak_cell_lanes odd = ok a ∧
      ∀ c < 13, (optVal a.val[c]!.1, optVal a.val[c]!.2) = cellLanes odd c := by
  show ∃ a : Array (Option Std.Usize × Option Std.Usize) 13#usize,
    layout.keccak_cell_lanes_loop odd _ 0#usize = ok a ∧ _
  unfold layout.keccak_cell_lanes_loop
  refine Keccak256Proofs.Permutation.loop_induct _
    (fun x : Array (Option Std.Usize × Option Std.Usize) 13#usize × Std.Usize ↦ x.2.val ≤ 13 ∧
      ∀ c < x.2.val, (optVal x.1.val[c]!.1, optVal x.1.val[c]!.2) = cellLanes odd c)
    (fun a : Array (Option Std.Usize × Option Std.Usize) 13#usize ↦
      ∀ c < 13, (optVal a.val[c]!.1, optVal a.val[c]!.2) = cellLanes odd c)
    (fun x ↦ 13 - x.2.val) ?_ (_, 0#usize) ⟨by simp, fun c hc ↦ absurd hc (by simp)⟩
  rintro ⟨lanes, cell⟩ ⟨hle, hinv⟩
  change cell.val ≤ 13 at hle
  change ∀ c < cell.val, _ at hinv
  by_cases hlt : cell.val < 13
  · obtain ⟨a, c', p, hbody, hc', hav, hp⟩ := cell_step odd lanes cell hlt
    refine ⟨_, hbody, ⟨by simp only [hc']; omega, fun c hc ↦ ?_⟩, by simp only [hc']; omega⟩
    have hcl : cell.val < lanes.val.length := by
      rw [lanes.property]
      exact hlt
    change c < c'.val at hc
    rw [hc'] at hc
    show (optVal a.val[c]!.1, optVal a.val[c]!.2) = _
    rw [hav]
    by_cases hcc : c = cell.val
    · subst hcc
      rw [getElem!_pos _ _ (by rw [List.length_set]; exact hcl), List.getElem_set_self]
      exact hp
    · have hc13 : c < lanes.val.length := by omega
      rw [getElem!_pos _ _ (by rw [List.length_set]; exact hc13),
        List.getElem_set_ne (fun h ↦ hcc h.symm), ← getElem!_pos lanes.val c hc13]
      exact hinv c (by omega)
  · refine ⟨.done lanes, ?_, fun c hc ↦ hinv c (by omega)⟩
    show layout.keccak_cell_lanes_loop.body odd lanes cell = _
    unfold layout.keccak_cell_lanes_loop.body
    refine (bind_of_eq KECCAK_STATE_CELLS_eq _).trans ?_
    have hge : ¬ cell < 13#usize := by scalar_tac
    simp only [hge, ↓reduceIte]

/-! ## The value bytes' columns -/

/-- The column holding input bytes `f..t`: none of an empty run, the input lane of a whole lane,
and the input word of the run otherwise. -/
def valueCol (f t : ℕ) : Option ℕ :=
  if t ≤ f then none
  else if f % 8 = 0 ∧ t = f + 8 then some (16 + f / 8)
  else some (76 + (keccakFlagCount + KeccakGkr.valueRuns.idxOf (f, t)))

@[local step] theorem value_word_step («from» «to» : Std.Usize)
    (hr : («from».val, «to».val) ∈ KeccakGkr.valueRuns) :
    keccak.value_word «from» «to» ⦃ w =>
      w.val = keccakFlagCount + KeccakGkr.valueRuns.idxOf («from».val, «to».val) ⦄ :=
  spec_of_exists (KeccakGkr.value_word_spec «from» «to» hr)

@[local step] theorem is_multiple_of_step (x : Std.Usize) :
    core.num.Usize.is_multiple_of x 8#usize ⦃ b => b = decide (x.val % 8 = 0) ⦄ := by
  unfold core.num.Usize.is_multiple_of
  step*

/-- **`value_column`**: `valueCol`. -/
theorem value_column_spec («from» «to» : Std.Usize) (hb : «from».val ≤ 200 ∧ «to».val ≤ 100)
    (hr : «from».val < «to».val → ¬ («from».val % 8 = 0 ∧ «to».val = «from».val + 8) →
      («from».val, «to».val) ∈ KeccakGkr.valueRuns) :
    layout.value_column «from» «to» ⦃ o => optVal o = valueCol «from».val «to».val ⦄ := by
  unfold layout.value_column
  rw [KECCAK_IN_eq, KECCAK_INW_eq]
  step*
  · rename_i hge
    have hle : «to».val ≤ «from».val := by scalar_tac
    simp [optVal, valueCol, hle]
  · rename_i hge _ hbt _ heq _
    have hm : «from».val % 8 = 0 := by simpa [b_post] using hbt
    simp [optVal, valueCol, *]
  · have hidx : KeccakGkr.valueRuns.idxOf («from».val, «to».val) ≤ 5 := List.idxOf_le_length
    have hfc : keccakFlagCount = 13 := rfl
    scalar_tac
  · rename_i hge _ hbt _ hne _
    have hne' : «to».val ≠ «from».val + 8 := fun h ↦ hne (by scalar_tac)
    have hlt : ¬ «to».val ≤ «from».val := by scalar_tac
    simp [optVal, valueCol, *]
  · have hidx : KeccakGkr.valueRuns.idxOf («from».val, «to».val) ≤ 5 := List.idxOf_le_length
    have hfc : keccakFlagCount = 13 := rfl
    scalar_tac
  · rename_i hge _ hbf _
    have hm : ¬ «from».val % 8 = 0 := by simpa [b_post] using hbf
    have hlt : ¬ «to».val ≤ «from».val := by scalar_tac
    simp [optVal, valueCol, *]

/-- The lane a limb of a cell holds in the even layout. -/
def evenLane (cell : ℕ) (high : Bool) : Option ℕ :=
  if high then (cellLanes false cell).2 else (cellLanes false cell).1

/-- A limb's row of the table: the statement's `keccakLimbTerms` is the column of the bytes of
the limb's lane among the value's, bytes `40` to `75`. -/
def LimbRow (cell : ℕ) (high : Bool) : Prop :=
  (evenLane cell high = none ∧ keccakLimbTerms cell high = none) ∨
    ∃ l < 26, evenLane cell high = some l ∧
      valueCol (max (8 * l) 40) (min (8 * l + 8) 76) = keccakLimbTerms cell high ∧
      (max (8 * l) 40 < min (8 * l + 8) 76 →
        ¬ (max (8 * l) 40 % 8 = 0 ∧ min (8 * l + 8) 76 = max (8 * l) 40 + 8) →
        (max (8 * l) 40, min (8 * l + 8) 76) ∈ KeccakGkr.valueRuns)

instance (cell : ℕ) (high : Bool) : Decidable (LimbRow cell high) := by
  unfold LimbRow
  infer_instance

/-- Every limb's row holds. -/
theorem limb_terms_table : ∀ cell < 13, LimbRow cell false ∧ LimbRow cell true := by
  decide +kernel

/-- The column of a lane's bytes among the value's. -/
theorem limb_tail (lane : Std.Usize) (hl : lane.val ≤ 25)
    (hr : max (8 * lane.val) 40 < min (8 * lane.val + 8) 76 →
      ¬ (max (8 * lane.val) 40 % 8 = 0 ∧ min (8 * lane.val + 8) 76 = max (8 * lane.val) 40 + 8) →
      (max (8 * lane.val) 40, min (8 * lane.val + 8) 76) ∈ KeccakGkr.valueRuns) :
    ∃ o, (do
      let a1 ← keccak.VALUE_AT
      let start ← Array.index_usize a1 0#usize
      let i ← Array.index_usize a1 1#usize
      let «end» ← i + keccak.VALUE_BYTES
      let i1 ← 8#usize * lane
      let «from» ← if i1 > start then ok i1 else ok start
      let i2 ← i1 + 8#usize
      let «to» ← if i2 < «end» then i1 + 8#usize else ok «end»
      layout.value_column «from» «to») = ok o ∧
      optVal o = valueCol (max (8 * lane.val) 40) (min (8 * lane.val + 8) 76) := by
  have hend : 58#usize + keccak.VALUE_BYTES = ok 76#usize := by
    unfold keccak.VALUE_BYTES
    exact KeccakGkr.usize_ok_of_val _ (by step*)
  obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_mul 8#usize lane (by scalar_tac)
  obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_add i1 8#usize (by scalar_tac)
  replace hi1v : i1.val = 8 * lane.val := hi1v
  replace hi2v : i2.val = 8 * lane.val + 8 := by rw [hi2v, hi1v]; rfl
  obtain ⟨F, hF, hFv⟩ : ∃ F : Std.Usize, (if i1 > 40#usize then ok i1 else ok 40#usize :
      RustM Std.Usize) = ok F ∧ F.val = max (8 * lane.val) 40 := by
    by_cases h : i1 > 40#usize
    · have h' : i1.val > 40 := by scalar_tac
      exact ⟨i1, by simp only [h, ↓reduceIte], by omega⟩
    · have h' : ¬ i1.val > 40 := by scalar_tac
      exact ⟨40#usize, by simp only [h, ↓reduceIte], by
        show 40 = _
        omega⟩
  obtain ⟨T, hT, hTv⟩ : ∃ T : Std.Usize, (if i2 < 76#usize then i1 + 8#usize else ok 76#usize :
      RustM Std.Usize) = ok T ∧ T.val = min (8 * lane.val + 8) 76 := by
    by_cases h : i2 < 76#usize
    · have h' : i2.val < 76 := by scalar_tac
      exact ⟨i2, by simp only [h, ↓reduceIte]; exact hi2, by omega⟩
    · have h' : ¬ i2.val < 76 := by scalar_tac
      exact ⟨76#usize, by simp only [h, ↓reduceIte], by
        show 76 = _
        omega⟩
  obtain ⟨o, ho, hov⟩ := exists_of_spec (value_column_spec F T (by omega) (by
    rw [hFv, hTv]
    exact hr))
  rw [hFv, hTv] at hov
  exact ⟨o, (bind_of_eq VALUE_AT_eq _).trans ((bind_of_eq (cols_at _ 0#usize 40#usize rfl) _).trans
    ((bind_of_eq (cols_at _ 1#usize 58#usize rfl) _).trans ((bind_of_eq hend _).trans
    ((bind_of_eq hi1 _).trans ((bind_of_eq hF _).trans ((bind_of_eq hi2 _).trans
    ((bind_of_eq hT _).trans ho))))))), hov⟩

/-- **`keccak_limb_terms`**: the statement's `keccakLimbTerms`. -/
theorem limb_terms_spec (cell : Std.Usize) (high : Bool) (h : cell.val < 13) :
    ∃ o, layout.keccak_limb_terms cell high = ok o ∧
      optVal o = keccakLimbTerms cell.val high := by
  obtain ⟨a, ha, hav⟩ := cell_lanes_spec false
  obtain ⟨⟨lo, hi⟩, hp, hpv⟩ := Layout.array_index a cell (by
    rw [a.property]
    exact h)
  have hcell := hav cell.val h
  have hget : a.val[cell.val]! = (lo, hi) := by
    rw [List.getElem!_eq_getElem?_getD, hpv]
    rfl
  rw [hget] at hcell
  have htab : LimbRow cell.val high := by
    cases high
    · exact (limb_terms_table cell.val h).1
    · exact (limb_terms_table cell.val h).2
  have hlane : optVal (if high then hi else lo) = evenLane cell.val high := by
    rw [evenLane, ← hcell]
    cases high <;> rfl
  have hpick : (if high then ok hi else ok lo : RustM (Option Std.Usize)) =
      ok (if high then hi else lo) := by
    cases high <;> rfl
  unfold layout.keccak_limb_terms
  refine Library.bind_exists ha (Library.bind_exists hp (Library.bind_exists hpick ?_))
  cases hsel : (if high then hi else lo) with
  | none =>
    rw [hsel, optVal] at hlane
    rcases htab with ⟨-, hnone⟩ | ⟨l, -, hsome, -⟩
    · exact ⟨none, rfl, hnone.symm⟩
    · rw [← hlane] at hsome
      cases hsome
  | some lane =>
    rw [hsel, optVal] at hlane
    rcases htab with ⟨hnone, -⟩ | ⟨l, hl, hsome, hval, hr⟩
    · rw [← hlane] at hnone
      cases hnone
    obtain rfl : lane.val = l := Option.some_inj.mp (hlane.trans hsome)
    replace hl : lane.val ≤ 25 := by omega
    obtain ⟨o, ho, hov⟩ := limb_tail lane hl hr
    exact ⟨o, ho, hov.trans hval⟩

/-! ## A placed write's columns -/

/-- The offsets of the windows a placed write reads. -/
def placeOffsets : List ℤ := [0, -2, -4, -6, 8, 6, 4, 2, 16, 14, 12, 10]

theorem placeOffsets_windows : ∀ s ∈ placeOffsets,
    (s = 0 ∨ s = 8 ∨ s = 16 ∨ s ∈ windowOffsets) ∧ windowWord s ≤ 55 := by decide +kernel

/-- A small `usize` as an `isize`. -/
theorem usize_as_isize (x : Std.Usize) (h : x.val ≤ 2 ^ 16) :
    (UScalar.hcast .Isize x : Std.Isize).val = x.val := by
  have := (WP.spec_ok _).1 (UScalar.hcast_inBounds_spec .Isize x (by scalar_tac))
  omega

/-- The output word of a window, as a local column. -/
@[local step]
theorem place_window_step (s : Std.Isize) (hs : s.val ∈ placeOffsets) :
    layout.keccak_place_limb_columns.closure_1.Insts.CoreOpsFunctionFnTupleIsizeOptionUsize.call
      () s ⦃ o => optVal o = some (41 + windowWord s.val) ⦄ := by
  obtain ⟨hmem, hle⟩ := placeOffsets_windows s.val hs
  obtain ⟨w, hw, hwv⟩ := KeccakGkr.window_word_spec s hmem
  obtain ⟨i, hi, hiv⟩ := Multilinear.usize_add 41#usize w (by scalar_tac)
  refine spec_of_exists ⟨some i, ?_, ?_⟩
  · unfold
      layout.keccak_place_limb_columns.closure_1.Insts.CoreOpsFunctionFnTupleIsizeOptionUsize.call
    exact (bind_of_eq hw _).trans ((bind_of_eq KECCAK_OUT_eq _).trans ((bind_of_eq hi _).trans rfl))
  · show some i.val = _
    rw [hiv, hwv]
    rfl

/-- The column of the input word holding the low `x` bytes of `fill1`. -/
def lowCol (x : ℕ) : Option ℕ := if 0 < x ∧ x < 8 then some (93 + x / 2) else none

/-- The input word holding the low bytes of `fill1`, as a local column. -/
theorem place_low_spec (x : Std.Usize) :
    ∃ o, layout.keccak_place_limb_columns.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call
      () x = ok o ∧ optVal o = lowCol x.val := by
  unfold layout.keccak_place_limb_columns.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call
    core.bool.Bool.then lowCol
  by_cases h : 0 < x.val ∧ x.val < 8
  · have hb : (if x > 0#usize then ok (decide (x < 8#usize)) else ok false : RustM Bool) =
        ok true := by
      have h0 : x > 0#usize := by scalar_tac
      have h8 : x < 8#usize := by scalar_tac
      simp only [h0, h8, ↓reduceIte, decide_true]
    have hcall : layout.keccak_place_limb_columns.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
        x () ⦃ r => r.val = 93 + x.val / 2 ⦄ := by
      unfold layout.keccak_place_limb_columns.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
      simp only [KECCAK_INW_eq, KeccakGkr.IW_FILL_LO_eq]
      step*
    obtain ⟨r, hr, hrv⟩ := exists_of_spec hcall
    refine ⟨some r, (bind_of_eq hb _).trans ((bind_of_eq hr _).trans rfl), ?_⟩
    simp only [h, and_self, ↓reduceIte]
    exact congrArg some hrv
  · have hb : (if x > 0#usize then ok (decide (x < 8#usize)) else ok false : RustM Bool) =
        ok false := by
      by_cases h0 : x > 0#usize
      · have h8 : ¬ x < 8#usize := by scalar_tac
        simp only [h0, h8, ↓reduceIte, decide_false]
      · simp only [h0, ↓reduceIte]
    refine ⟨none, (bind_of_eq hb _).trans rfl, ?_⟩
    simp only [h, ↓reduceIte]
    rfl

/-- The rows of columns a placed write at byte `2c` reads, one per limb in the order of the
cells' bytes. -/
def placeRows (c : ℕ) : List (List (Option ℕ)) :=
  let o := 2 * (c % 4)
  [[some (41 + windowWord (-(o : ℤ))), lowCol o, none],
    [some (41 + windowWord (8 - (o : ℤ))), none, none],
    [some (41 + windowWord (16 - (o : ℤ))), if o + 2 < 8 then some 3 else none, lowCol (o + 2)],
    [some 15, none, none]]

/-- The row of limb `k`: the second cell's limbs follow the first's two, and a write at bytes
`8` on starts in the first cell's high limb. -/
def placeRow (c k : ℕ) : ℕ := if c < 4 then k else if k = 0 then 3 else k - 1

/-- The rows hold the statement's `keccakPlaceLimb`. -/
theorem placeRows_table : ∀ c < 8, ∀ k < 4,
    ((placeRows c).getD (placeRow c k) []).reduceOption = keccakPlaceLimb c k ∧
      ∀ x ∈ keccakPlaceLimb c k, x < 128 := by
  decide +kernel

/-- The row a limb reads, of four. -/
theorem place_pick (rows : Array (Array (Option Std.Usize) 3#usize) 4#usize) (c k : Std.Usize)
    (hk : k.val < 4) :
    ∃ a, (if c < 4#usize then Array.index_usize rows k
      else match k.val with
        | 0 => Array.index_usize rows 3#usize
        | _ => do
          let i8 ← k - 1#usize
          Array.index_usize rows i8) = ok a ∧
      rows.val[placeRow c.val k.val]? = some a := by
  unfold placeRow
  by_cases hc : c < 4#usize
  · have hc' : c.val < 4 := by scalar_tac
    obtain ⟨a, ha, hav⟩ := Layout.array_index rows k (by rw [rows.property]; exact hk)
    exact ⟨a, by simp only [hc, ↓reduceIte]; exact ha, by simp only [hc', ↓reduceIte]; exact hav⟩
  · have hc' : ¬ c.val < 4 := by scalar_tac
    simp only [hc, hc', ↓reduceIte]
    by_cases h0 : k.val = 0
    · obtain ⟨a, ha, hav⟩ := Layout.array_index rows 3#usize (by rw [rows.property]; decide)
      refine ⟨a, ?_, by simp only [h0, ↓reduceIte]; exact hav⟩
      rw [h0]
      exact ha
    · obtain ⟨i8, hi8, hi8v⟩ := Multilinear.usize_sub k 1#usize (by scalar_tac)
      obtain ⟨a, ha, hav⟩ := Layout.array_index rows i8 (by
        rw [rows.property, hi8v]
        scalar_tac)
      refine ⟨a, ?_, by simp only [h0, ↓reduceIte]; rw [← show i8.val = k.val - 1 from hi8v]; exact hav⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hn]
      exact (bind_of_eq hi8 _).trans ha

theorem getD_map_nil {α β : Type} (f : α → β) (L : List (List α)) (n : ℕ) :
    (L.getD n []).map f = (L.map (List.map f)).getD n [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[n]? <;> rfl

theorem reduceOption_vals (l : List (Option Std.Usize)) :
    l.reduceOption.map (·.val) = (l.map optVal).reduceOption := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | none => exact ih
    | some v => exact congrArg (v.val :: ·) ih

theorem reduceOption_app {α : Type} (a b : List (Option α)) :
    (a ++ b).reduceOption = a.reduceOption ++ b.reduceOption :=
  List.filterMap_append

/-- **`keccak_place_limb_columns`**: the statement's `keccakPlaceLimb`, the columns there are in
order. -/
theorem place_columns_spec (c k : Std.Usize) (hc : c.val < 8) (hk : k.val < 4) :
    ∃ a, layout.keccak_place_limb_columns c k = ok a ∧
      a.val.reduceOption.map (·.val) = keccakPlaceLimb c.val k.val := by
  obtain ⟨i, hi, hiv⟩ := exists_of_spec (show (c % 4#usize) ⦃ i => i.val = c.val % 4 ⦄ by step*)
  obtain ⟨o, ho, hov⟩ := Multilinear.usize_mul 2#usize i (by scalar_tac)
  replace hov : o.val = 2 * (c.val % 4) := by rw [hov, hiv]; rfl
  obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add o 2#usize (by scalar_tac)
  replace hi1v : i1.val = 2 * (c.val % 4) + 2 := by rw [hi1v, hov]; rfl
  have hcast : (UScalar.hcast .Isize o : Std.Isize).val = (o.val : ℤ) :=
    usize_as_isize o (by omega)
  obtain ⟨i3, hi3, hi3v⟩ := exists_of_spec
    (show (-. (UScalar.hcast .Isize o : Std.Isize)) ⦃ r => r.val = -(o.val : ℤ) ⦄ by
      step*)
  obtain ⟨i5, hi5, hi5v⟩ := exists_of_spec
    (show (8#isize - (UScalar.hcast .Isize o : Std.Isize)) ⦃ r => r.val = 8 - (o.val : ℤ) ⦄ by
      step*)
  obtain ⟨i7, hi7, hi7v⟩ := exists_of_spec
    (show (16#isize - (UScalar.hcast .Isize o : Std.Isize)) ⦃ r => r.val = 16 - (o.val : ℤ) ⦄ by
      step*)
  have hmem : ∀ c < 8, -((2 * (c % 4) : ℕ) : ℤ) ∈ placeOffsets ∧
      8 - ((2 * (c % 4) : ℕ) : ℤ) ∈ placeOffsets ∧
      16 - ((2 * (c % 4) : ℕ) : ℤ) ∈ placeOffsets := by decide
  obtain ⟨hm1, hm2, hm3⟩ := hmem c.val hc
  rw [← hov] at hm1 hm2 hm3
  obtain ⟨o1, ho1, ho1v⟩ := exists_of_spec (place_window_step i3 (by rw [hi3v]; exact hm1))
  obtain ⟨o2, ho2, ho2v⟩ := place_low_spec o
  obtain ⟨o3, ho3, ho3v⟩ := exists_of_spec (place_window_step i5 (by rw [hi5v]; exact hm2))
  obtain ⟨o4, ho4, ho4v⟩ := exists_of_spec (place_window_step i7 (by rw [hi7v]; exact hm3))
  obtain ⟨o5, ho5, ho5v⟩ := place_low_spec i1
  obtain ⟨fill1, hfill1, hfill1v⟩ : ∃ f : Option Std.Usize,
      core.bool.Bool.then_some (i1 < 8#usize) layout.KECCAK_FILL1_COL = ok f ∧
      optVal f = if 2 * (c.val % 4) + 2 < 8 then some 3 else none := by
    refine ⟨_, rfl, ?_⟩
    have h3 : layout.KECCAK_FILL1_COL = 3#usize := by unfold layout.KECCAK_FILL1_COL; rfl
    by_cases h : i1 < 8#usize
    · have h' : 2 * (c.val % 4) + 2 < 8 := by scalar_tac
      simp only [h, h', decide_true, ↓reduceIte, h3]
      rfl
    · have h' : ¬ 2 * (c.val % 4) + 2 < 8 := by scalar_tac
      simp only [h, h', decide_false, ↓reduceIte]
      rfl
  have h15 : layout.KECCAK_FILL0_COL = 15#usize := by unfold layout.KECCAK_FILL0_COL; rfl
  obtain ⟨a, ha, hav⟩ := place_pick (Array.make 4#usize [
    (Array.make 3#usize [o1, o2, none] : Array (Option Std.Usize) 3#usize),
    (Array.make 3#usize [o3, none, none] : Array (Option Std.Usize) 3#usize),
    (Array.make 3#usize [o4, fill1, o5] : Array (Option Std.Usize) 3#usize),
    (Array.make 3#usize [some layout.KECCAK_FILL0_COL, none, none] :
      Array (Option Std.Usize) 3#usize)]) c k hk
  refine ⟨a, ?_, ?_⟩
  · unfold layout.keccak_place_limb_columns
    exact (bind_of_eq hi _).trans ((bind_of_eq ho _).trans ((bind_of_eq hi1 _).trans
      ((bind_of_eq hfill1 _).trans ((bind_of_eq (lift_eq _) _).trans ((bind_of_eq hi3 _).trans
      ((bind_of_eq ho1 _).trans ((bind_of_eq ho2 _).trans ((bind_of_eq (lift_eq _) _).trans
      ((bind_of_eq hi5 _).trans ((bind_of_eq ho3 _).trans ((bind_of_eq (lift_eq _) _).trans
      ((bind_of_eq hi7 _).trans ((bind_of_eq ho4 _).trans ((bind_of_eq ho5 _).trans
      ha))))))))))))))
  · have hrow : a.val.map optVal = (placeRows c.val).getD (placeRow c.val k.val) [] := by
      have hmap := congrArg (Option.map fun r : Array (Option Std.Usize) 3#usize ↦
        r.val.map optVal) hav
      rw [← List.getElem?_map] at hmap
      rw [List.getD_eq_getElem?_getD, placeRows, ← hov, ← hi3v, ← hi5v, ← hi7v, ← ho1v, ← ho2v,
        ← ho3v, ← ho4v, hov, ← hi1v, ← ho5v, hi1v, ← hfill1v]
      have hrows : List.map (fun r : Array (Option Std.Usize) 3#usize ↦ r.val.map optVal)
          (Array.make 4#usize [
            (Array.make 3#usize [o1, o2, none] : Array (Option Std.Usize) 3#usize),
            (Array.make 3#usize [o3, none, none] : Array (Option Std.Usize) 3#usize),
            (Array.make 3#usize [o4, fill1, o5] : Array (Option Std.Usize) 3#usize),
            (Array.make 3#usize [some layout.KECCAK_FILL0_COL, none, none] :
              Array (Option Std.Usize) 3#usize)] :
            Array (Array (Option Std.Usize) 3#usize) 4#usize).val =
          [[optVal o1, optVal o2, none], [optVal o3, none, none],
            [optVal o4, optVal fill1, optVal o5], [some 15, none, none]] := by
        rw [h15]
        rfl
      rw [hrows] at hmap
      rw [hmap]
      rfl
    rw [reduceOption_vals, hrow]
    exact (placeRows_table c.val hc k.val hk).1

/-! ## A placed write's limbs -/

theorem sum_snoc (l : List Form) (f : Form) : Form.sum (l ++ [f]) = (Form.sum l).add f := by
  simp [Form.sum, List.foldl_append]

/-- **`placed_limb`'s inner loop**: the products of the flag with the columns there are. -/
theorem placed_inner_spec (place : Array Std.Usize 8#usize) (c fl : Std.Usize)
    (hfl : place.val[c.val]? = some fl) (hflw : fl.val < 128)
    (columns : Array (Option Std.Usize) 3#usize)
    (hcols : ∀ x ∈ columns.val.reduceOption, x.val < 128) (e : Std.Usize)
    (he : e.val = columns.val.length) {sum : layout.Form} (hsum : FormRep 128 sum {}) :
    ∃ r, layout.placed_limb_loop0_loop0 { start := 0#usize, «end» := e } place c columns sum =
        ok r ∧
      FormRep 128 r (Form.sum (columns.val.reduceOption.map fun col ↦
        Form.prod fl.val col.val)) := by
  unfold layout.placed_limb_loop0_loop0
  refine Loops.range_loop _ e
    (fun i (s : layout.Form) ↦ FormRep 128 s (Form.sum ((columns.val.take i).reduceOption.map
      fun col ↦ Form.prod fl.val col.val)))
    _ ?_ ?_ 0#usize sum (by scalar_tac) hsum
  · intro i s hi hinv
    refine ⟨s, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rwa [List.take_of_length_le (by omega)] at hinv
  · intro i s hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    obtain ⟨x, hx, hxv⟩ := Layout.array_index columns i (by omega)
    have hpl : Array.index_usize place c = ok fl := by
      have hlt : c.val < place.val.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hfl
        cases hfl
      obtain ⟨y, hy, hyv⟩ := Layout.array_index place c hlt
      rw [hy, Option.some_inj.mp (hyv.symm.trans hfl)]
    cases x with
    | none =>
      refine ⟨i', s, hi', ?_, ?_⟩
      · show layout.placed_limb_loop0_loop0.body place c columns _ s = _
        unfold layout.placed_limb_loop0_loop0.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans rfl)
      · rw [hi', List.take_add_one, hxv, reduceOption_app]
        have h1 : ([none] : List (Option Std.Usize)).reduceOption = [] := rfl
        rw [Option.toList_some, h1, List.append_nil]
        exact hinv
    | some col =>
      have hcolw : col.val < 128 :=
        hcols col (List.mem_filterMap.2 ⟨some col, List.mem_of_getElem? hxv, rfl⟩)
      obtain ⟨f, hf, hfr⟩ := prod_spec fl col 0#u64 128 hflw hcolw
      obtain ⟨s1, hs1, hs1r⟩ := add_rep hinv hfr
      refine ⟨i', s1, hi', ?_, ?_⟩
      · show layout.placed_limb_loop0_loop0.body place c columns _ s = _
        unfold layout.placed_limb_loop0_loop0.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq hpl _).trans
          ((bind_of_eq hf _).trans ((bind_of_eq hs1 _).trans rfl))))
      · rw [hi', List.take_add_one, hxv, reduceOption_app]
        have h1 : [some col].reduceOption = [col] := rfl
        rw [Option.toList_some, h1, List.map_append, List.map_singleton, sum_snoc]
        exact hs1r

/-- The statement's limb of a placed write, over the flags `place` of the bytes it may start
at. -/
def placedForm (place : List ℕ) (k : ℕ) (base : Form) : Form :=
  place.zipIdx.foldl (fun form (fl, j) ↦
    (form.add (Form.prod fl (41 + k))).add
      (Form.sum ((keccakPlaceLimb j k).map fun col ↦ Form.prod fl col))) base

theorem zipIdx_take_succ {α : Type} (l : List α) (i : ℕ) (x : α) (h : l[i]? = some x) :
    l.zipIdx.take (i + 1) = l.zipIdx.take i ++ [(x, i)] := by
  rw [List.take_add_one]
  simp [h]

/-- **`placed_limb`**: the statement's limb of a placed write. -/
theorem placed_limb_spec {base : layout.Form} {Base : Form} (hbase : FormRep 128 base Base)
    (k : Std.Usize) (hk : k.val < 4) (place : Array Std.Usize 8#usize)
    (hplace : ∀ x ∈ place.val, x.val < 128) :
    ∃ r, layout.placed_limb base k place = ok r ∧
      FormRep 128 r (placedForm (place.val.map (·.val)) k.val Base) := by
  obtain ⟨r, hr, hrr⟩ : ∃ r, layout.placed_limb_loop0
      { start := 0#usize, «end» := Slice.len (Array.to_slice place) } k place base = ok r ∧
      FormRep 128 r (placedForm (place.val.map (·.val)) k.val Base) := by
    have hlen : (Slice.len (Array.to_slice place)).val = 8 := by
      simp [Slice.len, Array.to_slice, place.property]
    unfold layout.placed_limb_loop0
    refine Loops.range_loop _ (Slice.len (Array.to_slice place))
      (fun i (form : layout.Form) ↦ FormRep 128 form
        (((place.val.map (·.val)).zipIdx.take i).foldl (fun form (fl, j) ↦
          (form.add (Form.prod fl (41 + k.val))).add
            (Form.sum ((keccakPlaceLimb j k.val).map fun col ↦ Form.prod fl col))) Base))
      _ ?_ ?_ 0#usize base (by scalar_tac) hbase
    · intro i form hi hinv
      refine ⟨form, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
      rwa [List.take_of_length_le (by
        rw [List.length_zipIdx, List.length_map, place.property]
        scalar_tac)] at hinv
    · intro i form hi hinv
      obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
      have hi8 : i.val < 8 := by omega
      obtain ⟨fl, hfl, hflv⟩ := Layout.array_index place i (by rw [place.property]; exact hi8)
      have hflw : fl.val < 128 := hplace fl (List.mem_of_getElem? hflv)
      obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_add 41#usize k (by scalar_tac)
      obtain ⟨f, hf, hfr⟩ := prod_spec fl i2 0#u64 128 hflw (by
        rw [hi2v]
        show 41 + k.val < 128
        omega)
      obtain ⟨form1, hform1, hform1r⟩ := add_rep hinv hfr
      obtain ⟨columns, hcolumns, hcolumnsv⟩ := place_columns_spec i k hi8 hk
      obtain ⟨z, hz, hzr⟩ := default_rep 128
      have htable := (placeRows_table i.val hi8 k.val hk).2
      obtain ⟨sum1, hsum1, hsum1r⟩ := placed_inner_spec place i fl hflv hflw columns (by
        intro x hx
        exact htable x.val (by
          rw [← hcolumnsv]
          exact List.mem_map_of_mem hx)) (Slice.len (Array.to_slice columns)) (by
        simp [Slice.len, Array.to_slice]) hzr
      obtain ⟨form2, hform2, hform2r⟩ := add_rep hform1r hsum1r
      refine ⟨i', form2, hi', ?_, ?_⟩
      · show layout.placed_limb_loop0.body k place _ form = _
        unfold layout.placed_limb_loop0.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hfl _).trans
          ((bind_of_eq KECCAK_OUT_eq _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq hf _).trans
          ((bind_of_eq hform1 _).trans ((bind_of_eq hcolumns _).trans ((bind_of_eq hz _).trans
          ((bind_of_eq (v := Array.to_slice columns) rfl _).trans
          ((bind_of_eq (Library.slice_len _) _).trans ((bind_of_eq hsum1 _).trans
          ((bind_of_eq hform2 _).trans rfl)))))))))))
      · have hget : (place.val.map (·.val))[i.val]? = some fl.val := by
          rw [List.getElem?_map, hflv]
          rfl
        rw [hi', zipIdx_take_succ _ _ _ hget, List.foldl_append]
        have hcols : (columns.val.reduceOption.map fun col : Std.Usize ↦
            Form.prod fl.val col.val) =
            (keccakPlaceLimb i.val k.val).map fun col ↦ Form.prod fl.val col := by
          rw [← hcolumnsv, List.map_map]
          rfl
        rw [hcols, show i2.val = 41 + k.val from hi2v] at hform2r
        exact hform2r
  unfold layout.placed_limb
  exact ⟨r, (bind_of_eq (v := Array.to_slice place) rfl _).trans
    ((bind_of_eq (Library.slice_len _) _).trans hr), hrr⟩

end VerifierProofs.Layout
