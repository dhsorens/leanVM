import PcsProofs.Run
import Statement.Prover.Prove

/-!
# How the prover's structures stand for the statement's

The representations the layers' theorems are stated through. Each is a definition to be read.

* A Merkle tree (`merkle::MerkleTree`) and a committed oracle (`whir::ProverData`) stand for the
  statement's `Tree` (`TreeIs`, `DataIs`): the same digests level by level, and in the codeword
  the rows the proof carries, the last `row` words of each of the statement's.
* The NTT's table (`ntt::AdditiveNttF64`) holds the normalized subspace polynomials on the basis,
  the statement's `hatRow` (`NttIs`).
* A level's fold rounds (`whir::FoldRounds`) stand for the statement's sumcheck on the product of
  a weight table and a polynomial table (`Rounds`). The relation is by what the Rust object
  does, not by what it holds: its message is the round polynomial of the tables, and after a
  fold at any challenge it stands for the tables folded there. Level 0 holds the weight as terms
  and the stack in lanes (`whir_lanes::LaneRounds`), a deeper level the two tables in the clear
  (`whir::Dense`), and one theorem about `fold_rounds` serves both.
* The weight's terms and table that `initial_basis` returns stand for the statement's weight
  table (`BasisIs`): the rounds built from them on any stack are the rounds of that table
  against the stack's.
* The opening's claims: a Rust point claim, an offset and a point, stands for a column claim
  placed by the layout (`ColumnIs`), and the ring-switched claims for the one on `q_keccak`
  (`RingIs`).

The last section names the two sides of the end theorem: the verifier's last two steps
(`openingProgram`) and the honest script's (`openingScript`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs

/-! ## Trees and committed oracles -/

/-- The statement's Merkle tree of a matrix, over Keccak-f[1600]. -/
def treeOf (height : Nat) (word : Word) : Tree := Id.run (buildTreeM perm height word)

/-- **A Rust Merkle tree stands for the statement's**: the same digests, level by level, the
`2^height` leaves first and the root alone last. -/
structure TreeIs (m : merkle.MerkleTree) (t : Tree) : Prop where
  /-- The digests. -/
  levels : m.levels.val.map (fun l ↦ l.val.map VerifierProofs.toDigest) =
    t.levels.toList.map Array.toList
  /-- A level per height. -/
  count : t.levels.size = t.height + 1
  /-- Level `l` has `2^(height - l)` nodes. -/
  sizes : ∀ l, l ≤ t.height → (t.levels.getD l #[]).size = 2 ^ (t.height - l)

/-- **A committed oracle stands for the statement's tree, the proof carrying `row` words a
row**: the tree is the statement's, and row `q` of the codeword is the last `row` words of the
statement's row `q`. -/
structure DataIs (d : whir.ProverData) (t : Tree) (row : Nat) : Prop where
  /-- The tree. -/
  tree : TreeIs d.tree t
  /-- The row's width. -/
  width : d.row_words.val = row ∧ 0 < row
  /-- A row per leaf. -/
  length : d.codeword.length = row * 2 ^ t.height
  /-- The rows. -/
  rows : ∀ q, q < 2 ^ t.height →
    ks ((d.codeword.val.drop (q * row)).take row) = (t.word q).drop ((t.word q).length - row)

/-! ## The NTT's table -/

/-- **The NTT's table holds the normalized subspace polynomials on the basis**: row `i` holds
`Ŵ_i(e_j)` for `i < j < dim`, the rows end to end. -/
def NttIs (n : ntt.AdditiveNttF64) : Prop :=
  n.dim.val ≤ 63 ∧ n.rows.length = n.dim.val * (n.dim.val - 1) / 2 ∧
    ∀ i j, i < j → j < n.dim.val →
      (tableK n.rows.val).getD (i * n.dim.val - i * (i + 1) / 2 + (j - i - 1)) 0 =
        (hatRow i).getD j 0

/-! ## Fold rounds -/

/-- **A Rust object of fold rounds stands for the sumcheck on the product of the weight table
`st.1` and the polynomial table `st.2`, with `k` rounds to go**: its message is the round
polynomial's constant and `X²` coefficients (`prodRound`), and folded at any challenge it stands
for the tables folded there (`prodFold`), with one round less to go; with none to go, `done`
holds of it. -/
def Rounds {T : Type} (inst : whir.FoldRounds T) (done : T → Array E × Array E → Prop) :
    Nat → T → Array E × Array E → Prop
  | 0, l, st => done l st
  | k + 1, l, st => ∃ m l', inst.message l = ok (m, l') ∧
      (es m.val).getD 0 0 = (prodRound st).getD 0 0 ∧
      (es m.val).getD 1 0 = (prodRound st).getD 2 0 ∧
      ∀ alpha, ∃ l'', inst.fold l' alpha = ok l'' ∧
        Rounds inst done k l'' (prodFold st (toE alpha))

/-- Level 0's rounds, on the weight's terms. -/
noncomputable abbrev laneRounds : whir.FoldRounds whir_lanes.LaneRounds :=
  whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds

/-- A deeper level's rounds, on the two tables. -/
noncomputable abbrev denseRounds : whir.FoldRounds whir.Dense :=
  whir.Dense.Insts.Stable_pcsWhirFoldRounds

/-- Level 0 after its rounds: `finish` returns the folded polynomial and the weight lifted over
it, which are the tables. -/
def LaneDone (l : whir_lanes.LaneRounds) (st : Array E × Array E) : Prop :=
  ∃ p w, whir_lanes.LaneRounds.finish l = ok (p, w) ∧ tableE p.val = st.2 ∧ tableE w.val = st.1

/-- A deeper level holds the two tables. -/
def DenseIs (d : whir.Dense) (st : Array E × Array E) : Prop :=
  tableE d.w.val = st.1 ∧ tableE d.f.val = st.2

/-! ## The weight and its claims -/

/-- The statement's stack a Rust stack of `2^μ` words stands for: the lanes it holds, then
zeros. -/
def stackOf (μ : Nat) (stack : List F64) : Array K := padK (2 ^ μ) stack

/-- **The terms and table `initial_basis` returns stand for the weight table `W` on a stack of
`2^μ` words**: the rounds `LaneRounds::new` builds from them on any stack of whole lanes are
the six rounds of `W` against the stack's table, ending in `finish`. -/
def BasisIs (μ : Nat) (terms : stack_open.basis.Terms) (a : alloc.vec.Vec F192) (W : Array E) :
    Prop :=
  ∀ (stack : alloc.vec.Vec F64) (lanes : Nat), 1 ≤ lanes → lanes ≤ 2 ^ Whir.initialFold →
    stack.length = lanes * 2 ^ (μ - Whir.initialFold) →
    ∃ l, whir_lanes.LaneRounds.new stack terms a = ok l ∧
      Rounds laneRounds LaneDone Whir.initialFold l (W, stackTableA μ (stackOf μ stack.val))

/-- **A Rust point claim stands for a column claim the layout places**: the claim's point, of
the column's variables, at the first position of the column's block of the stack. -/
structure ColumnIs (layout : Layout) (c : stack_open.StackClaim) (d : ColumnClaim) : Prop where
  /-- The point. -/
  point : es c.low_point.val = d.point
  /-- It is of the column's variables. -/
  arity : d.point.length = (layout.placement d.column).variableCount
  /-- The column lies inside the stack. -/
  inside : (layout.placement d.column).variableCount ≤ layout.stackLog
  /-- The block's first position. -/
  offset : c.offset.val = blockOff layout.stackLog (layout.placement d.column).variableCount
    (layout.placement d.column).index

/-- **The Rust ring-switched claims stand for the statement's one claim on `q_keccak`** at the
Keccak reduction's point: one point, of `q_keccak`'s variables, at the first position of its
block of the stack. -/
structure RingIs (layout : Layout) (ring : stack_open.RingSwitchOpen) (point : List E) : Prop where
  /-- One claim, at the point. -/
  points : ring.points.val.map (fun p ↦ es p.val) = [point]
  /-- It is of `q_keccak`'s variables. -/
  arity : point.length = (layout.placement qkeccak).variableCount
  /-- `q_keccak` lies inside the stack. -/
  inside : (layout.placement qkeccak).variableCount ≤ layout.stackLog
  /-- The block's first position. -/
  offset : ring.offset.val = blockOff layout.stackLog (layout.placement qkeccak).variableCount
    (layout.placement qkeccak).index

/-! ## The two sides of the end theorem -/

/-- The claims after the ring-switched one, as the opening receives them: the column claims,
then the commitment's out-of-domain claim. -/
def restClaims (layout : Layout) (columns : List ColumnClaim) (z : List E) (value : E) :
    List ClaimDesc :=
  columns.map (ClaimDesc.column layout) ++ [.ood z value]

/-- **The verifier's side**: step 7 of `verifyExecution`, ring switching at the Keccak
reduction's point and slices, then the stacked opening of the ring-switched claim, the column
claims and the out-of-domain claim. -/
def openingProgram (layout : Layout) (R : Nat) (point slices : List E)
    (columns : List ColumnClaim) (z : List E) (value : E) : VerifierProgram Unit :=
  (ringSwitch point slices).bind fun tw ↦
    verifyStackedOpening layout.stackLog R
      (ringSwitchClaim layout tw.1 tw.2 ::
        (restClaims layout columns z value).map ClaimDesc.denote)

/-- **The honest prover's side**: the last two lines of `honestScript`, `ringFast` then
`openingFast` on the stack and the same claims. -/
def openingScript (layout : Layout) (R : Nat) (stack : Array K) (point slices : List E)
    (columns : List ColumnClaim) (z : List E) (value : E) : Script Unit :=
  (ringFast point slices).bind fun r ↦
    openingFast layout.stackLog R stack (r.claim layout :: restClaims layout columns z value)

end PcsProofs
