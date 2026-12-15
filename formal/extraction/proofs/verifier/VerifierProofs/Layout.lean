import VerifierProofs.Layout.Build

/-!
# The layout: `layout.rs` computes `Statement/Verifier/Layout.lean`

What the layers above take of `layout.rs`, each against the statement's:

* `formOps`: what the bus assumes of the operations that build and evaluate a Rust `Form`
  (`Bus.FormOps`);
* `build_layout_spec`: `build_layout` returns the statement's `buildLayout`, as `LayoutFull` (which
  extends the bus's `LayoutRep`), with what the bus's arithmetic needs of it (`Bus.LayoutFits`),
  and an error exactly where the statement gives none.

The representation is in `Layout/Defs.lean`, the proofs in `Layout/Form.lean` and
`Layout/Build.lean`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.Layout

/-- **The operations that build and evaluate a Rust form** are what the bus assumes of them. -/
theorem formOps : Bus.FormOps := form_ops

/-- **`build_layout`** returns the statement's `buildLayout` of the bytecode's words, the
announced memory size and the announced row counts, one per table (the walk reads one per table;
on fewer the Rust panics and on more it ignores the rest, where the statement gives none): `Ok`
of a layout standing for the statement's in every field, which fits the bus's arithmetic, and an
error where the statement gives none. The Rust reads the bytecode's length off its `len` field. -/
theorem build_layout_spec (bytecode1 : bytecode.Bytecode) (words : List K)
    (log_memory : Std.U64) (table_rows : Slice Std.U64)
    (hwords : bytecode1.len.val = words.length) (hrows : table_rows.length = tables.length) :
    ∃ r, layout.build_layout bytecode1 log_memory table_rows = ok r ∧
      match buildLayout words log_memory.val (table_rows.val.map (·.val)) with
      | some L => ∃ l, r = .Ok l ∧ l.bytecode = bytecode1 ∧ LayoutFull l L ∧ Bus.LayoutFits L
      | none => ∃ e, r = .Err e :=
  build_layout_full bytecode1 words log_memory table_rows hwords hrows

end VerifierProofs.Layout
