import VerifierProofs.Layout.Defs
import VerifierProofs.Layout.Consts
import VerifierProofs.Field
import VerifierProofs.Whir.Subspace
import VerifierProofs.FieldExtra.Loops
import VerifierProofs.Multilinear

/-!
# A table's operations: `gpow`, `Table::width`, `jump_constraints`, `Table::constraints`, `Table::n_constraints`

Against the statement's `gpow`, `Table.width`, `jumpConstraints`, `Table.constraints` and
`Table.nConstraints`. The Rust reads a table's constraints off its opcode
(`patches/pre/02-table-constraints-by-opcode.patch`), the statement off the table: they agree on
the statement's `tables` (`constraints_of_mem`), so a Rust table that stands for one of them in
every field (`TableFull`) stands for it as the bus reads it (`TableFull.rep`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep TableRep LayoutRep)

/-- **`gpow`**: the statement's `gpow`. -/
theorem gpow_spec (index : Std.U64) :
    ∃ e, layout.gpow index = ok e ∧ toE e = gpow index.val := by
  obtain ⟨g, hg, hgv⟩ := E.GEN_spec
  obtain ⟨e, he, hev⟩ := E.pow_spec g index
  exact ⟨e, (bind_of_eq hg _).trans he, by rw [hev, hgv, gpow]⟩


theorem jump_cols : columnIndexByName jumpColumns "v_cond" = 5 ∧
    columnIndexByName jumpColumns "w" = 12 ∧ columnIndexByName jumpColumns "b" = 13 := by
  decide

/-- **`jump_constraints`**: the statement's `jumpConstraints`, on a row that has the `JUMP`
table's columns. -/
theorem jump_constraints_spec (columns : Slice field.E) (h : 14 ≤ columns.length) :
    ∃ v, layout.jump_constraints columns = ok v ∧
      v.val.map toE = jumpConstraints (columns.val.map toE) := by
  obtain ⟨condition, hc, hcv⟩ := Library.slice_index columns layout.JUMP_CONDITION_COL
    (by unfold layout.JUMP_CONDITION_COL; scalar_tac)
  obtain ⟨inverse, hi, hiv⟩ := Library.slice_index columns layout.JUMP_INVERSE_COL
    (by unfold layout.JUMP_INVERSE_COL; scalar_tac)
  obtain ⟨flag, hf, hfv⟩ := Library.slice_index columns layout.JUMP_FLAG_COL
    (by unfold layout.JUMP_FLAG_COL; scalar_tac)
  obtain ⟨e, he, hev⟩ := E.mul_spec condition inverse
  obtain ⟨e1, he1, he1v⟩ := E.add_spec flag e
  obtain ⟨e2, he2, he2v⟩ := E.ONE_spec
  obtain ⟨e3, he3, he3v⟩ := E.add_spec flag e2
  obtain ⟨e4, he4, he4v⟩ := E.mul_spec condition e3
  unfold layout.jump_constraints
  rust_steps [hc, hi, hf, he, he1, he2, he3, he4]
  refine ⟨_, (bind_of_eq (v := (Array.make 2#usize [e1, e4] : Array field.E 2#usize).to_slice)
    rfl _).trans (Whir.into_vec_ok _), ?_⟩
  obtain ⟨h1, h2, h3⟩ := jump_cols
  have hJ1 : layout.JUMP_CONDITION_COL.val = 5 := by unfold layout.JUMP_CONDITION_COL; rfl
  have hJ2 : layout.JUMP_INVERSE_COL.val = 12 := by unfold layout.JUMP_INVERSE_COL; rfl
  have hJ3 : layout.JUMP_FLAG_COL.val = 13 := by unfold layout.JUMP_FLAG_COL; rfl
  rw [hJ1] at hcv
  rw [hJ2] at hiv
  rw [hJ3] at hfv
  simp only [jumpConstraints, h1, h2, h3, List.getD_eq_getElem?_getD, List.getElem?_map, hcv, hiv,
    hfv, Option.map_some, Option.getD_some]
  show [toE e1, toE e4] = _
  rw [he1v, he4v, hev, he3v, he2v]

/-! ## The statement's tables -/

/-- What every one of the statement's tables satisfies. -/
theorem forall_tables (P : Table → Prop)
    (h0 : P ⟨opXor, arithColumns, flushesArith opXor false, fun _ ↦ []⟩)
    (h1 : P ⟨opMul, arithColumns, flushesArith opMul true, fun _ ↦ []⟩)
    (h2 : P ⟨opSet, setColumns, flushesSet, fun _ ↦ []⟩)
    (h3 : P ⟨opDeref, derefColumns, flushesDeref, fun _ ↦ []⟩)
    (h4 : P ⟨opJump, jumpColumns, flushesJump, jumpConstraints⟩)
    (h5 : P ⟨opKeccak, keccakColumns, flushesKeccak, fun _ ↦ []⟩) : ∀ T ∈ tables, P T := by
  intro T hT
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The tables' widths. -/
theorem tableWidths_eq : tables.map Table.width = [15, 15, 8, 15, 14, 128] := by
  decide +kernel

/-- A table's opcode is its index among the tables. -/
theorem tables_opcode : ∀ T ∈ tables, tables[T.opcode]? = some T :=
  forall_tables _ rfl rfl rfl rfl rfl rfl

/-- The statement's tables have the constraints the Rust reads off the opcode: `JUMP`'s, of a
table as wide as `JUMP`'s, and none. -/
theorem constraints_of_mem : ∀ T ∈ tables,
    (T.opcode = opJump → T.constraints = jumpConstraints ∧ T.width = 14) ∧
      (T.opcode ≠ opJump → T.constraints = fun _ ↦ []) := by
  refine forall_tables _ ?_ ?_ ?_ ?_ ?_ ?_ <;> first
    | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ rfl⟩
    | exact ⟨fun _ ↦ ⟨rfl, by decide⟩, fun h ↦ absurd rfl h⟩

/-- A table of the statement's has an opcode below the tables' number. -/
theorem opcode_lt {T : Table} (hT : T ∈ tables) : T.opcode < 6 := by
  have h := tables_opcode T hT
  by_contra hn
  rw [List.getElem?_eq_none (by
    have : tables.length = 6 := rfl
    omega)] at h
  cases h

/-- **`Table::width`**: the width of the statement's table of the same opcode. The Rust reads it
off `TABLE_WIDTHS` by the opcode. -/
theorem Table.width_spec (t : layout.Table) (T : Table) (hT : T ∈ tables)
    (hop : t.opcode.val = T.opcode) :
    ∃ w, layout.Table.width t = ok w ∧ w.val = T.width := by
  obtain ⟨a, ha, hav⟩ := TABLE_WIDTHS_val
  have hlt := opcode_lt hT
  obtain ⟨w, hw, hwv⟩ := array_index a t.opcode (by
    have := congrArg List.length hav
    rw [List.length_map] at this
    rw [this, hop]
    exact hlt)
  refine ⟨w, (bind_of_eq ha _).trans hw, ?_⟩
  have h1 := congrArg (·[T.opcode]?) tableWidths_eq
  have h2 := congrArg (·[T.opcode]?) hav
  simp only [List.getElem?_map, tables_opcode T hT, Option.map_some] at h1
  simp only [List.getElem?_map, ← hop, hwv, Option.map_some] at h2
  rw [← hop] at h1
  exact Option.some.inj (h2.trans h1.symm)

/-! ## A table's constraints -/

theorem OP_JUMP_val : layout.OP_JUMP.val = opJump := by
  unfold layout.OP_JUMP
  rfl

/-- **`Table::constraints`**: the constraints of the statement's table of the same opcode, on a
row of its width. -/
theorem Table.constraints_spec (t : layout.Table) (T : Table) (hT : T ∈ tables)
    (hop : t.opcode.val = T.opcode) (evaluations : Slice field.E)
    (hw : evaluations.length = T.width) :
    ∃ v, layout.Table.constraints t evaluations = ok v ∧
      v.val.map toE = T.constraints (evaluations.val.map toE) := by
  obtain ⟨hjump, hother⟩ := constraints_of_mem T hT
  unfold layout.Table.constraints
  by_cases h : t.opcode = layout.OP_JUMP
  · obtain ⟨hc, hwidth⟩ := hjump (by rw [← hop, h, OP_JUMP_val])
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), hc]
    exact jump_constraints_spec evaluations (by omega)
  · have hne : T.opcode ≠ opJump := by
      intro heq
      exact h (UScalar.eq_of_val_eq (by rw [hop, heq, OP_JUMP_val]))
    obtain ⟨v, hv, hvv⟩ := Loops.vec_new field.E
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), hother hne]
    exact ⟨v, hv, by rw [hvv]; rfl⟩

/-- **`Table::n_constraints`**: the statement's `Table.nConstraints`. -/
theorem Table.n_constraints_spec (t : layout.Table) (T : Table) (hT : T ∈ tables)
    (hop : t.opcode.val = T.opcode) :
    ∃ n, layout.Table.n_constraints t = ok n ∧ n.val = T.nConstraints := by
  obtain ⟨w, hw, hwv⟩ := Table.width_spec t T hT hop
  obtain ⟨z, hz, hzv⟩ := E.ZERO_spec
  obtain ⟨row, hrow, hrowv⟩ := Library.from_elem field.E.Insts.CoreCloneClone
    Multilinear.E.clone_eq z w
  have hlen : row.length = T.width := by
    show row.val.length = _
    rw [hrowv, List.length_replicate, hwv]
  obtain ⟨v, hv, hvv⟩ := Table.constraints_spec t T hT hop row hlen
  unfold layout.Table.n_constraints
  rust_steps [hw, hz, hrow, Library.vec_deref row, hv]
  refine ⟨Slice.len v, Library.vec_len v, ?_⟩
  have := congrArg List.length hvv
  rw [List.length_map, hrowv, List.map_replicate, hzv, hwv] at this
  rw [Table.nConstraints, ← this]
  rfl

/-- **A Rust table that stands for one of the statement's tables in every field stands for it as
the bus reads it.** -/
theorem TableFull.rep {t : layout.Table} {T : Table} (h : TableFull t T) (hT : T ∈ tables) :
    TableRep t T where
  width := Table.width_spec t T hT h.opcode
  padding := h.padding
  n_constraints := Table.n_constraints_spec t T hT h.opcode
  constraints := fun evaluations hw ↦ Table.constraints_spec t T hT h.opcode evaluations hw

end VerifierProofs.Layout
