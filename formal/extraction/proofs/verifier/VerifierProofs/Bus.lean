import VerifierProofs.Bus.Balance
import VerifierProofs.Bus.Table

/-!
# The bus: `bus.rs` computes `Statement/Verifier/Bus.lean`

What the walk calls of `bus.rs`, each against the statement's:

* `verify_bus_balance` runs `verifyBusBalance` (`Bus.verify_bus_balance_spec`, in `Bus/Balance.lean`):
  the GKR grand products (`Bus/Gkr.lean`), the layouts and the framework's fingerprints
  (`Bus/Layout.lean`), and the three sides' leaf decompositions (`Bus/Side.lean`);
* `xi_form_base`, `n_xi_powers` and `xi_offsets` count the tables' constraints, and
  `table_sumcheck` runs `tableSumcheck` (`Bus/Table.lean`).

The representation is in `Bus/Defs.lean`. `layout.rs`'s forms are opaque in the extraction (a
`Form` is a `BTreeMap`), so a Rust form stands for a statement's by what `Form::evaluate` returns
(`FormRep`), and the operations that build forms are taken by what they evaluate to (`FormOps`).
-/
