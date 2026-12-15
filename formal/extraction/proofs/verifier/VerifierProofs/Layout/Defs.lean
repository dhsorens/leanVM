import VerifierProofs.Bus.Defs

/-!
# How the Rust layout stands for the statement's, in full

`Bus/Defs.lean` relates the fields of a layout the bus reads (`LayoutRep`) and what the bus reads
of a table (`TableRep`). The layout layer needs more of a table to build the layout from it (its
opcode, its padding row, its flushes: `TableFull`), and the walk reads the rest of the layout
(the placements, the committed lanes, the tables' heights, the Keccak shape: `LayoutFull`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep TableRep LayoutRep)

/-- **Rust tuples of forms stand for the statement's**, over rows of at least `width` columns. -/
def TuplesRep (width : ℕ) (fs : List (alloc.vec.Vec layout.Form)) (Fs : List (List Form)) : Prop :=
  List.Forall₂ (fun f F ↦ List.Forall₂ (FormRep width) f.val F) fs Fs

/-- **A Rust table stands for a statement's table, in every field**: the same opcode, the same padding row, and each flushed tuple standing for the statement's over the table's
rows. -/
structure TableFull (t : layout.Table) (T : Table) : Prop where
  opcode : t.opcode.val = T.opcode
  padding : t.padding.val.map toE = T.padding
  push : TuplesRep T.width t.flushes.push.val T.flushes.push
  pull : TuplesRep T.width t.flushes.pull.val T.flushes.pull

/-- **A Rust layout stands for a statement's layout, in every field** but the bytecode: the
fields the bus reads (`LayoutRep`), the placements, the committed lanes, the tables' heights and
the Keccak shape. -/
structure LayoutFull (l : layout.Layout) (L : Layout) : Prop extends LayoutRep l L where
  placements : L.placements = l.placements.val.map (Option.map Multilinear.toPlacement)
  stackLanes : L.stackLanes = l.stack_lanes.val
  tableLogHeights : L.tableLogHeights = l.table_log_heights.val.map (·.val)
  keccakLogSteps : l.keccak.log_steps.val = L.tableLogHeights.getD opKeccak 0
  keccakDepth : l.keccak.depth.val = keccakDepth

end VerifierProofs.Layout
