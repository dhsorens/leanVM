import PcsProofs.Multilinear.Eq
import PcsProofs.Multilinear.Mle
import PcsProofs.Multilinear.Sumcheck

/-!
# `stable_primitives::multilinear`: tables and the tail sumcheck

The multilinear helpers the WHIR prover calls, against the statement's tables on arrays
(`formal/Statement/Prover/Mle.lean`): `eq_table` is `eqTable`, `mle_eval_par` is `mleK` of the
stack with its absent lanes zero, `fold` binds the lowest variable of a table of rows, and
`product_sumcheck` at width one and scale one is the script's fold rounds (`foldRoundsA`) against
the program's plain sumcheck of degree two.

`eq_table`, `mle_eval_par` and `dot` run on the pool above a size, so their theorems rest on
`PoolSpec.lean`.

The proofs are in `Multilinear/`: the statement's tables entry by entry (`Tables.lean`), what the
proofs share (`Lib.lean`), then a file per Rust function (`Eq.lean`, `Fold.lean`, `Mle.lean`,
`Sumcheck.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_primitives

namespace PcsProofs.Multilinear

/-- **`eq_table_serial` is `eqTable`**: the `2^n` equality weights of a point of `n`
coordinates, the first coordinate the lowest bit. -/
theorem eq_table_serial_spec (r : Slice F192) (h : 2 ^ r.length ≤ Usize.max) :
    ∃ v, multilinear.eq_table_serial r = ok v ∧ tableE v.val = eqTable (es r.val) :=
  eq_table_serial_eq r h

/-- **`eq_table` is `eqTable`**, on the pool from sixteen coordinates. -/
theorem eq_table_spec (r : Slice F192) (h : 2 ^ r.length ≤ Usize.max) :
    ∃ v, multilinear.eq_table r = ok v ∧ tableE v.val = eqTable (es r.val) :=
  eq_table_eq r.length r rfl h

/-- **`mle_eval` is `mleK`** of a table of `2^n` words at a point of `n` coordinates: the Rust
asserts the length. -/
theorem mle_eval_spec (table : Slice F64) (point : Slice F192)
    (hlen : table.length = 2 ^ point.length) (h : 2 ^ point.length ≤ Usize.max) :
    ∃ y, multilinear.mle_eval table point = ok y ∧
      toE y = mleK (padK (2 ^ point.length) table.val) (es point.val) :=
  mle_eval_eq table point hlen h

/-- **`mle_eval_par` is `mleK`** of the table with zeros past its end: the stack's multilinear
at the out-of-domain point. The table is a whole number of rows of `2^min(n, 10)` words, which
the Rust asserts. -/
theorem mle_eval_par_spec (table : Slice F64) (point : Slice F192)
    (hlen : table.length ≤ 2 ^ point.length) (h : 2 ^ point.length ≤ Usize.max)
    (hrows : 2 ^ min point.length 10 ∣ table.length) :
    ∃ y, multilinear.mle_eval_par table point = ok y ∧
      toE y = mleK (padK (2 ^ point.length) table.val) (es point.val) :=
  mle_eval_par_eq table point hlen h hrows

/-- **`fold` binds the row index's lowest variable**: of a table of rows of `width`, rows `2i`
and `2i + 1` become `a·(1 + r) + b·r`, entry by entry. Two rows fit a `usize`: the Rust
computes `2 * width`. -/
theorem fold_spec (table : Slice F192) (width : Std.Usize) (r : F192) (hw : 0 < width.val)
    (hw2 : 2 * width.val ≤ Usize.max) :
    ∃ v, multilinear.fold table width r = ok v ∧
      v.length = table.length / (2 * width.val) * width.val ∧
      ∀ i j, i < table.length / (2 * width.val) → j < width.val →
        (tableE v.val).getD (i * width.val + j) 0 =
          (tableE table.val).getD (2 * i * width.val + j) 0 * (1 + toE r) +
            (tableE table.val).getD ((2 * i + 1) * width.val + j) 0 * toE r := by
  obtain ⟨v, hv, hvv⟩ := fold_eq table width r hw hw2
  have hvl : v.val.length = table.length / (2 * width.val) * width.val := by
    have := congrArg List.length hvv
    simpa [es] using this
  refine ⟨v, hv, hvl, fun i j hi hj ↦ ?_⟩
  have hin : i * width.val + j < table.length / (2 * width.val) * width.val := by
    have := Nat.mul_le_mul_right width.val (show i + 1 ≤ _ from hi)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨hd, hm⟩ := row_div_mod i j width.val hj
  have hget : (tableE v.val).getD (i * width.val + j) 0 =
      foldAt (tableE table.val) width.val (toE r) (i * width.val + j) := by
    simp [tableE, hvv, Array.getD_eq_getD_getElem?, hin]
  rw [hget, foldAt, hd, hm]

/-- **`fold` at width one is `foldPairsA`.** -/
theorem fold_one_spec (table : Slice F192) (r : F192) :
    ∃ v, multilinear.fold table 1#usize r = ok v ∧
      tableE v.val = foldPairsA (toE r) (tableE table.val) :=
  fold_one table r

variable {α β : Type}

/-- **`product_sumcheck` at width one and scale one is the script's fold rounds against the
program's plain sumcheck**, of a round per variable of the tables: `a` the folded polynomial and
`b` the weight, of `2^mu` entries each. The program's challenges and final claim are its own. -/
theorem product_sumcheck_at (fuel : Nat) (ps : PS) (a b : alloc.vec.Vec F192) (one : F192)
    (mu : Nat) (claim : E) (ha : a.length = 2 ^ mu) (hb : b.length = 2 ^ mu) (hone : toE one = 1)
    (kP : List E × E → VerifierProgram α) (kS : Array E × Array E → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((sumcheck claim 3 (List.replicate mu none)).bind kP)
      ((foldRoundsA mu (tableE b.val) (tableE a.val)).bind kS) cs proof) :
    ∃ r ps' out st, multilinear.product_sumcheck ps a b 1#usize one = ok (r, ps') ∧
      At fuel ps' (kP out) (kS st) cs proof := by
  obtain ⟨point, hpoint, hpointv⟩ := VerifierProofs.Loops.vec_new F192
  rw [foldRoundsA, script_bind_assoc] at h
  obtain ⟨r, out, st, hr, hat⟩ := sumcheck_rounds fuel one hone cs proof mu ps a b point claim kP
    (fun st ↦ kS st.2) ha hb (by
      have hmax : a.val.length ≤ Usize.max := a.property
      have hal : a.val.length = 2 ^ mu := ha
      have hpl : point.length = 0 := by
        show point.val.length = 0
        rw [hpointv]
        rfl
      have := Nat.lt_two_pow_self (n := mu)
      omega) h
  refine ⟨(r.2.1, r.2.2.1, r.2.2.2), r.1, out, st.2, ?_, hat⟩
  unfold multilinear.product_sumcheck
  exact (Keccak256Proofs.bind_of_eq hpoint _).trans ((Keccak256Proofs.bind_of_eq hr _).trans rfl)

end PcsProofs.Multilinear
