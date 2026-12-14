import VerifierProofs.StackOpening

/-!
# How the Rust bus's values stand for the statement's

The representation the bus layer's theorems (`VerifierProofs/Bus.lean`) are stated through.

A Rust `Form` is a `BTreeMap`, which the extraction's library models as an opaque type with opaque
operations, and `Form::evaluate` is still opaque in the extraction. So no function can read the
statement's `Form` off a Rust one: a Rust form *stands for* a statement's form when it evaluates
as it (`FormRep`), which is all the verifier does with a form. What the bus needs of the
operations that build forms (`Form::default`, `Form::clone`, `constant`, `Form::add_scaled`) is
then a fact about each relative to `Form::evaluate`, with no statement's form in it (`FormOps`):
the hypothesis the bus's theorems take in place of those bodies.

A table (`TableRep`), a bus block (`BlockRep`), the forms of every table (`FormsRep`), the layout
(`LayoutRep`, the fields the bus reads) and the bus's result (`BusResultRep`) follow.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.Bus

/-! ## Forms -/

/-- The statement's row a Rust row of evaluations stands for, as a function of the column: zero
past the row's end. -/
def rowOf (evaluations : Slice field.E) : ℕ → E := fun i ↦ (evaluations.val.map toE).getD i 0

/-- **A Rust form stands for a statement's form over rows of at least `width` columns**: on such
a row `Form::evaluate` returns, and returns the statement's value. (On a shorter row the Rust may
index past the end, where the statement reads zero.) -/
def FormRep (width : ℕ) (f : layout.Form) (F : Form) : Prop :=
  ∀ evaluations : Slice field.E, width ≤ evaluations.length →
    ∃ e, layout.Form.evaluate f evaluations = ok e ∧ toE e = F.evaluate (rowOf evaluations)

/-- **What the bus assumes of the operations that build a Rust form**, each relative to
`Form::evaluate`. They stand for the bodies of `Form::default`, `Form::clone`, `constant` and
`Form::add_scaled`, which rest on `BTreeMap`'s opaque operations, and for `Form::evaluate`'s, which
the extraction leaves opaque. -/
structure FormOps : Prop where
  /-- `Form::default()` evaluates to zero on every row. -/
  default : ∃ f, layout.Form.Insts.CoreDefaultDefault.default = ok f ∧
    ∀ evaluations, ∃ e, layout.Form.evaluate f evaluations = ok e ∧ toE e = 0
  /-- `Form::clone` returns a form that evaluates as the one cloned. -/
  clone : ∀ f, ∃ f', layout.Form.Insts.CoreCloneClone.clone f = ok f' ∧
    ∀ evaluations, layout.Form.evaluate f' evaluations = layout.Form.evaluate f evaluations
  /-- `constant(value)` evaluates to `value` on every row. -/
  constant : ∀ value, ∃ f, layout.constant value = ok f ∧
    ∀ evaluations, ∃ e, layout.Form.evaluate f evaluations = ok e ∧ toE e = toE value
  /-- `a.add_scaled(&b, weight)` returns, and evaluates to `a + weight · b` on every row both
  evaluate on. -/
  add_scaled : ∀ a b weight, ∃ c, layout.Form.add_scaled a b weight = ok c ∧
    ∀ evaluations ea eb, layout.Form.evaluate a evaluations = ok ea →
      layout.Form.evaluate b evaluations = ok eb →
      ∃ ec, layout.Form.evaluate c evaluations = ok ec ∧ toE ec = toE ea + toE weight * toE eb

/-! ## Tables, blocks, layouts -/

/-- **A Rust table stands for a statement's table**: as wide, the same padding row, and
`Table::n_constraints` (opaque in the extraction) and `Table::constraints` (which calls the opaque
`jump_constraints`) return the statement's. -/
structure TableRep (t : layout.Table) (T : Table) : Prop where
  width : ∃ w, layout.Table.width t = ok w ∧ w.val = T.width
  padding : t.padding.val.map toE = T.padding
  n_constraints : ∃ n, layout.Table.n_constraints t = ok n ∧ n.val = T.nConstraints
  constraints : ∀ evaluations : Slice field.E, evaluations.length = T.width →
    ∃ v, layout.Table.constraints t evaluations = ok v ∧
      v.val.map toE = T.constraints (evaluations.val.map toE)

/-- **A Rust bus block stands for a statement's block**: the same sizes and owner, and each
coordinate standing for the statement's over the owner's rows. -/
structure BlockRep (b : layout.BusBlock) (B : BusBlock) : Prop where
  logRows : B.logRows = b.log_rows.val
  rows : B.rows = b.rows.val
  owner : B.owner = b.owner.val
  coordinates : List.Forall₂ (FormRep (tables.getD B.owner default).width) b.coordinates.val
    B.coordinates

/-- **The Rust forms of every table stand for the statement's**: a row of forms per statement's
table, each form standing for the statement's over that table's rows. -/
structure FormsRep (fs : List (alloc.vec.Vec layout.Form)) (Fs : List (List Form)) : Prop where
  length : fs.length = tables.length
  length' : Fs.length = tables.length
  rows : ∀ i f F, fs[i]? = some f → Fs[i]? = some F →
    List.Forall₂ (FormRep (tables.getD i default).width) f.val F

/-- The statement's bus layout a Rust `BusLayout` stands for. -/
def toBusLayout (l : bus.BusLayout) : BusLayout :=
  ⟨l.depth.val, l.framework.val.map Multilinear.toPlacement,
    l.tables.val.map Multilinear.toPlacement⟩

/-- The statement's column claim a Rust `ColumnClaim` stands for. -/
def toColumnClaim (c : bus.ColumnClaim) : ColumnClaim :=
  ⟨c.column.val, toEs c.point, toE c.value⟩

/-- **A Rust layout stands for a statement's layout, in the fields the bus reads**: the sizes,
the stack's, the three sides' blocks and the tables. -/
structure LayoutRep (l : layout.Layout) (L : Layout) : Prop where
  logMemory : L.logMemory = l.log_memory.val
  logBytecode : L.logBytecode = l.log_bytecode.val
  push : List.Forall₂ BlockRep l.push.val L.push
  pull : List.Forall₂ BlockRep l.pull.val L.pull
  count : List.Forall₂ BlockRep l.count.val L.count
  stackLog : L.stackLog = l.stack_log.val
  tables : List.Forall₂ TableRep l.tables.val tables

/-- **What the bus's arithmetic needs of a layout**, where the Rust would panic or overflow and
the statement returns a value: sizes that are shift amounts and a stacked cube that fits a `u64`
(`stack_offsets`), a side's blocks and the framework's three counted by a `usize` on any
platform (`bus_block_sizes`), the push tree no deeper than the stack (the `debug_assert!`), every block's
rows within the push tree's depth (`eq_above` and `&point[..log_rows]` on the GKR point), its owner
a table (`forms[owner]`, `tables[owner]`), and no more coordinates than its side has weights
(`side_weights[slot]`). -/
structure LayoutFits (L : Layout) : Prop where
  logMemory : L.logMemory < 64
  logBytecode : L.logBytecode < 64
  logRows : ∀ B ∈ L.push ++ L.pull ++ L.count, B.logRows < 64
  pushBlocks : L.push.length + 3 < 2 ^ 32
  pullBlocks : L.pull.length + 3 < 2 ^ 32
  pushCube : 2 ^ 0 + 2 ^ L.logMemory + 2 ^ L.logBytecode +
    (L.push.map fun B ↦ 2 ^ B.logRows).sum < 2 ^ 64
  pullCube : 2 ^ 0 + 2 ^ L.logMemory + 2 ^ L.logBytecode +
    (L.pull.map fun B ↦ 2 ^ B.logRows).sum < 2 ^ 64
  countCube : (L.count.map fun B ↦ 2 ^ B.logRows).sum < 2 ^ 64
  depth : (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ≤ L.stackLog
  within : ∀ B ∈ L.pull ++ L.count,
    B.logRows ≤ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth
  owner : ∀ B ∈ L.push ++ L.pull ++ L.count, B.owner < tables.length
  slots : ∀ B ∈ L.push ++ L.pull, B.coordinates.length ≤ 2 ^ busBits
  countSlots : ∀ B ∈ L.count, B.coordinates.length ≤ 1

/-- **A Rust bus result stands for a statement's**: field by field, the forms as `FormsRep`. -/
structure BusResultRep (r : bus.BusResult) (R : BusResult) : Prop where
  claims : R.claims = r.claims.val.map toColumnClaim
  bytecodePoint : R.bytecodePoint = toEs r.bytecode_point
  bytecodeValue : R.bytecodeValue = toE r.bytecode_value
  point : R.point = toEs r.point
  forms : FormsRep r.forms.val R.forms
  totals : R.totals = toEs r.totals

/-- **A Rust result agrees with a run of the statement, up to a relation on the value**: `Ok`
with a value standing (`R`) for the one the run returns, and a transcript standing for the state
it returns; an error where the run rejects. `Agrees f` is `AgreesRel fun a b ↦ b = f a`. -/
def AgreesRel {α β : Type} (R : α → β → Prop) (roots : List (Digest256 × Nat × Nat × Nat))
    (r : core.result.Result α VerifierError) (t' : transcript.Transcript)
    (o : Option (β × VerifierProgramState)) : Prop :=
  match r with
  | .Ok a => ∃ b, o = some (b, toVState roots t') ∧ R a b
  | .Err _ => o = none

/-- The rows a Rust `Vec<(Vec<E>, Vec<E>)>` stands for: each table's point and evaluations. -/
def toTableRows (rows : alloc.vec.Vec (alloc.vec.Vec field.E × alloc.vec.Vec field.E)) :
    List (List E × List E) :=
  rows.val.map fun row ↦ (toEs row.1, toEs row.2)

end VerifierProofs.Bus
