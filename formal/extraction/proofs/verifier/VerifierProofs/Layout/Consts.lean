import VerifierProofs.KeccakGkr.Consts
import VerifierProofs.Whir.Config

/-!
# The layout's constants

`layout.rs`'s constants, each as the value it evaluates to, and the statement's that they are
(`Statement/Verifier/Layout.lean`).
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

/-! ## The Rust's -/

theorem OP_KECCAK_eq : layout.OP_KECCAK = 5#usize := by unfold layout.OP_KECCAK; rfl

theorem N_TABLES_eq : layout.N_TABLES = 6#usize := by unfold layout.N_TABLES; rfl

theorem KECCAK_IN_eq : layout.KECCAK_IN = 16#usize := by unfold layout.KECCAK_IN; rfl

theorem QKECCAK_eq : layout.QKECCAK = 5#usize := by unfold layout.QKECCAK; rfl

theorem KECCAK_DEPTH_eq : layout.KECCAK_DEPTH = 12#usize := by unfold layout.KECCAK_DEPTH; rfl

theorem MIN_STACKED_LOG_eq : layout.MIN_STACKED_LOG = 16#usize := by
  unfold layout.MIN_STACKED_LOG; rfl

theorem KECCAK_OUT_eq : layout.KECCAK_OUT = ok 41#usize := by
  refine usize_ok_of_val _ ?_
  unfold layout.KECCAK_OUT layout.KECCAK_IN hash.STATE_LANES
  step*

theorem VALUE_AT_eq : keccak.VALUE_AT = ok (Array.make 2#usize [40#usize, 58#usize]) := by
  have h : 40#usize + 18#usize = ok 58#usize := usize_ok_of_val _ (by step*)
  unfold keccak.VALUE_AT keccak.VALUE_BYTES
  exact bind_of_eq h _

theorem VALUE_WORDS_ok : ∃ a, keccak.VALUE_WORDS = ok a := by
  have h1 : (Array.make 2#usize [40#usize, 58#usize]).index_usize 1#usize = ok 58#usize := rfl
  have h0 : (Array.make 2#usize [40#usize, 58#usize]).index_usize 0#usize = ok 40#usize := rfl
  have h : keccak.VALUE_WORDS ⦃ _ => True ⦄ := by
    unfold keccak.VALUE_WORDS keccak.VALUE_BYTES
    rw [VALUE_AT_eq]
    simp only [Aeneas.Std.bind_ok, h1, h0]
    step*
  obtain ⟨a, ha, -⟩ := WP.spec_imp_exists h
  exact ⟨a, ha⟩

theorem INPUT_WORDS_eq : keccak.INPUT_WORDS = ok 21#usize := by
  obtain ⟨a, ha⟩ := VALUE_WORDS_ok
  have h18 : 13#usize + a.to_slice.len = ok 18#usize := by
    refine usize_ok_of_val _ ?_
    have h5 : a.to_slice.len.val = 5 := by simp
    step*
  have h21 : 18#usize + 3#usize = ok 21#usize := usize_ok_of_val _ (by step*)
  unfold keccak.INPUT_WORDS keccak.IW_FILL_LO layout.KECCAK_FLAGS
  rw [ha]
  exact (bind_of_eq (v := 18#usize) ((bind_of_eq (v := a) rfl _).trans
    ((bind_of_eq (v := a.to_slice) rfl _).trans ((bind_of_eq (Library.slice_len _) _).trans h18)))
    _).trans h21

theorem KECCAK_INW_eq : layout.KECCAK_INW = ok 76#usize := by
  refine usize_ok_of_val _ ?_
  unfold layout.KECCAK_INW
  rw [KECCAK_OUT_eq, KeccakGkr.OUTPUT_WORDS_eq]
  step*

theorem KECCAK_CNT_eq : layout.KECCAK_CNT = ok 97#usize := by
  refine usize_ok_of_val _ ?_
  unfold layout.KECCAK_CNT
  rw [KECCAK_INW_eq, INPUT_WORDS_eq]
  step*

theorem KECCAK_CNT_BC_eq : layout.KECCAK_CNT_BC = ok 127#usize := by
  refine usize_ok_of_val _ ?_
  unfold layout.KECCAK_CNT_BC layout.KECCAK_COUNTS layout.KECCAK_READ_CELLS
    layout.KECCAK_STATE_CELLS layout.KECCAK_READS layout.KECCAK_CAP_CELLS layout.KECCAK_SLOT_CELLS
  rw [KECCAK_CNT_eq]
  step*

theorem TABLE_WIDTHS_eq : layout.TABLE_WIDTHS =
    ok (Array.make 6#usize [15#usize, 15#usize, 8#usize, 15#usize, 14#usize, 128#usize]) := by
  have h : 127#usize + 1#usize = ok 128#usize := usize_ok_of_val _ (by step*)
  unfold layout.TABLE_WIDTHS
  rw [KECCAK_CNT_BC_eq]
  exact (bind_of_eq (v := 127#usize) rfl _).trans (bind_of_eq h _)

/-- `a[i]` within the array. -/
theorem array_index {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < a.val.length) : ∃ x, Array.index_usize a i = ok x ∧ a.val[i.val]? = some x := by
  have hs : Array.index_usize a i ⦃ x => a.val[i.val]? = some x ⦄ := by
    step*
    simp [x_post1]
  exact WP.spec_imp_exists hs

/-- `a[i] = x` within the array. -/
theorem array_update {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize) (x : T)
    (h : i.val < a.val.length) :
    ∃ a', Array.update a i x = ok a' ∧ a'.val = a.val.set i.val x := by
  have hs : Array.update a i x ⦃ a' => a'.val = a.val.set i.val x ⦄ := by
    step*
  exact WP.spec_imp_exists hs

/-- The tables' first global columns, as numbers. -/
def bases : List ℕ := [6, 21, 36, 44, 59, 73]

/-- The tables' widths, as numbers. -/
def widths : List ℕ := [15, 15, 8, 15, 14, 128]

theorem TABLE_WIDTHS_val : ∃ a, layout.TABLE_WIDTHS = ok a ∧ a.val.map (·.val) = widths :=
  ⟨_, TABLE_WIDTHS_eq, rfl⟩

/-- One turn of `GLOBAL_COLUMN_BASES`'s loop: the next table starts where the one before it
ends. -/
theorem bases_step (a : Array Std.Usize 6#usize) (table : Std.Usize) (h1 : 1 ≤ table.val)
    (h6 : table.val < 6)
    (ha : a.val.map (·.val) = (List.range 6).map fun j ↦ if j < table.val then bases.getD j 0 else 6) :
    ∃ a' table', layout.GLOBAL_COLUMN_BASES_loop.body a table = ok (.cont (a', table')) ∧
      table'.val = table.val + 1 ∧
      a'.val.map (·.val) =
        (List.range 6).map fun j ↦ if j < table'.val then bases.getD j 0 else 6 := by
  have hlen : a.val.length = 6 := by simp
  obtain ⟨i, hi, hiv⟩ := Multilinear.usize_sub table 1#usize h1
  have hiv' : i.val = table.val - 1 := hiv
  obtain ⟨b, hb, hbv⟩ := array_index a i (by omega)
  obtain ⟨w, hw, hwv⟩ := TABLE_WIDTHS_val
  have hwlen : w.val.length = 6 := by simp
  obtain ⟨x, hx, hxv⟩ := array_index w i (by omega)
  have hbval : b.val = bases.getD (table.val - 1) 0 := by
    have := congrArg (·[table.val - 1]?) ha
    simp only [List.getElem?_map, ← hiv', hbv, Option.map_some] at this
    rw [List.getElem?_range (by omega)] at this
    rw [← hiv']
    simpa [show i.val < table.val by omega] using this
  have hxval : x.val = widths.getD (table.val - 1) 0 := by
    have := congrArg (·[table.val - 1]?) hwv
    simp only [List.getElem?_map, ← hiv', hxv, Option.map_some] at this
    simp [List.getD_eq_getElem?_getD, ← hiv', ← this]
  have hnext : bases.getD (table.val - 1) 0 + widths.getD (table.val - 1) 0 =
      bases.getD table.val 0 := by
    have : table.val = 1 ∨ table.val = 2 ∨ table.val = 3 ∨ table.val = 4 ∨ table.val = 5 := by
      omega
    rcases this with h | h | h | h | h <;> rw [h] <;> rfl
  have hbound : bases.getD table.val 0 ≤ 73 := by
    have : table.val = 1 ∨ table.val = 2 ∨ table.val = 3 ∨ table.val = 4 ∨ table.val = 5 := by
      omega
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨s, hs, hsv⟩ := Multilinear.usize_add b x (by rw [hbval, hxval, hnext]; scalar_tac)
  obtain ⟨a', ha', ha'v⟩ := array_update a table s (by omega)
  obtain ⟨table', ht', ht'v⟩ := Multilinear.usize_add table 1#usize (by scalar_tac)
  have ht'v' : table'.val = table.val + 1 := ht'v
  refine ⟨a', table', ?_, ht'v', ?_⟩
  · unfold layout.GLOBAL_COLUMN_BASES_loop.body
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [N_TABLES_eq]; scalar_tac))]
    exact (bind_of_eq hi _).trans ((bind_of_eq hb _).trans ((bind_of_eq hw _).trans
      ((bind_of_eq hx _).trans ((bind_of_eq hs _).trans ((bind_of_eq ha' _).trans
      ((bind_of_eq ht' _).trans rfl))))))
  · rw [ha'v, List.map_set, ha, hsv, hbval, hxval, hnext, ht'v']
    refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
    have hj : j < 6 := by simpa using h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases hjt : table.val = j
    · simp [hjt]
    · simp only [hjt, ↓reduceIte]
      by_cases hlt : j < table.val
      · simp [hlt, show j < table.val + 1 by omega]
      · simp [hlt, show ¬ j < table.val + 1 by omega]

/-- `GLOBAL_COLUMN_BASES`: each table's first global column. -/
theorem GLOBAL_COLUMN_BASES_val :
    ∃ a, layout.GLOBAL_COLUMN_BASES = ok a ∧ a.val.map (·.val) = bases := by
  obtain ⟨a0, ha0, ha0v⟩ := Keccak256Proofs.array_repeat 6#usize core.Usize.Insts.CoreCloneClone
    (fun _ ↦ rfl) layout.NUM_GLOBAL_COLUMNS
  unfold layout.GLOBAL_COLUMN_BASES layout.GLOBAL_COLUMN_BASES_loop
  rust_steps [ha0]
  refine Keccak256Proofs.Hasher.loop_induct
    (fun x : Array Std.Usize 6#usize × Std.Usize ↦ layout.GLOBAL_COLUMN_BASES_loop.body x.1 x.2)
    (fun x ↦ 1 ≤ x.2.val ∧ x.2.val ≤ 6 ∧ x.1.val.map (·.val) =
      (List.range 6).map fun j ↦ if j < x.2.val then bases.getD j 0 else 6)
    (fun a ↦ a.val.map (·.val) = bases) (fun x ↦ 6 - x.2.val) ?_ (a0, 1#usize)
    ⟨by scalar_tac, by scalar_tac, ?_⟩
  · rintro ⟨a, table⟩ ⟨h1, h6, ha⟩
    simp only at h1 h6 ha ⊢
    by_cases hlt : table.val < 6
    · obtain ⟨a', table', hbody, ht', ha'⟩ := bases_step a table h1 hlt ha
      refine ⟨_, hbody, ⟨?_, ?_, ha'⟩, ?_⟩
      · show 1 ≤ table'.val
        omega
      · show table'.val ≤ 6
        omega
      · show 6 - table'.val < 6 - table.val
        omega
    · refine ⟨.done a, ?_, ?_⟩
      · unfold layout.GLOBAL_COLUMN_BASES_loop.body
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [N_TABLES_eq]; scalar_tac))]
      · show a.val.map (·.val) = bases
        rw [ha, show table.val = 6 by omega]
        rfl
  · show a0.val.map (·.val) = _
    rw [ha0v]
    unfold layout.NUM_GLOBAL_COLUMNS
    rfl

end VerifierProofs.Layout
