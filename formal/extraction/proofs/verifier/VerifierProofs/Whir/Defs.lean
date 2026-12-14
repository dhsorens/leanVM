import VerifierProofs.Transcript
import VerifierProofs.RingSwitch
import Statement.Verifier.Lib

/-!
# How the Rust WHIR opening's values stand for the statement's

The representation the WHIR layer's theorems are stated through (`VerifierProofs/Whir.lean`,
`VerifierProofs/StackOpening.lean`).

* A configuration (`whir.WhirConfig`, or the three vectors `level_shapes` returns) stands for the
  statement's ladder, a `Whir.Level` per index (`toLevels`).
* A `whir.Subspace` built for `mu` holds the statement's `subspaceRoots mu` and their inverses
  (`Subspace.Rep`).
* The weights the patched Rust holds as data (`StackWeight`, `whir.GluedWeight`) stand for the
  statement's weight functions `List E → E` (`toWeight`, `toGluedWeight`), each constructor the
  closure the source built. Evaluating one panics on a point of the wrong length (`eq_eval` and
  `ring_weight` assert the lengths equal), so each comes with the lengths it takes (`Fits`).
* A `whir.Opening`, what `verify_whir`'s loop carries, stands for the statement's `WhirState`
  (`toWhirState`); the root it holds is the statement's last commitment (`LevelInv`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs

/-! ## The configuration -/

/-- The statement's ladder three Rust lists of fold counts, rate exponents and query counts stand
for: a level per index, to the shortest. -/
def toLevels (folds rates queries : List Std.Usize) : List Whir.Level :=
  List.zipWith (fun (g : Nat × Nat) q ↦ ⟨g.1, g.2, q⟩)
    ((folds.map (·.val)).zip (rates.map (·.val))) (queries.map (·.val))

/-- The positions a Rust `Vec<u64>` of queries stands for. -/
def toQueries (queries : List Std.U64) : List Nat := queries.map (·.val)

/-! ## The subspace -/

/-- A Rust `Subspace` is the one `Subspace::new(mu)` builds: the statement's `subspaceRoots mu`
and their inverses. -/
def Subspace.Rep (s : whir.Subspace) (mu : Nat) : Prop :=
  s.roots.val.map toK = subspaceRoots mu ∧
    s.inverses.val.map toK = (subspaceRoots mu).map fun root ↦ root⁻¹

/-! ## Opened rows -/

/-- An opened row's lanes in `eqKernel` order, the statement's `lanesOf` of `whirLevels`: level
0's leaf image reversed, a deeper level's regrouped. -/
def lanesOf (index : Nat) (row : List K) : List E :=
  if index = 0 then row.reverse.map ofK else extRow row

/-! ## The weights -/

/-- The statement's weight a Rust `RingWeight` stands for: `ringSwitch`'s closure. -/
def toRingWeight (w : ring_switch.RingWeight) : List E → E :=
  fun rPrime ↦ ringWeight (toEs w.point) rPrime (toEs w.coefficients)

/-- **The statement's weight function a Rust `StackWeight` stands for**: `Eq(point)` is
`readOod`'s and `ColumnClaim.onStack`'s `eqEval point`, `Ring(weight)` the ring switch's weight,
`Placed(placement, weight)` `ringSwitchClaim`'s. -/
def toWeight : StackWeight → List E → E
  | .Eq point => fun x ↦ eqEval (toEs point) x
  | .Ring weight => toRingWeight weight
  | .Placed placement weight => fun x ↦
    (Multilinear.toPlacement placement).eqAbove x *
      toRingWeight weight (x.take (Multilinear.toPlacement placement).variableCount)

/-- The points a Rust `StackWeight` is evaluated at without a panic are those of `n` coordinates:
`eq_eval` and `ring_weight` assert their two points as long as each other, and `eq_above` slices
the point at the placement's variables and shifts by them. -/
def StackWeight.Fits : StackWeight → Nat → Prop
  | .Eq point, n => point.length = n
  | .Ring weight, n => weight.point.length = n
  | .Placed placement weight, n =>
    placement.variables.val < 64 ∧ placement.variables.val ≤ n ∧
      n - placement.variables.val ≤ 64 ∧ weight.point.length = placement.variables.val

/-- The statement's stack claim a Rust `StackClaim` stands for. -/
def toStackClaim (c : StackWeight × field.E) : StackClaim := (toWeight c.1, toE c.2)

/-- The statement's stack claims a Rust slice of them stands for. -/
def toStackClaims (claims : List (StackWeight × field.E)) : List StackClaim :=
  claims.map toStackClaim

/-- The basis `verifyStackedOpening` hands `verifyWhir`: the claims' weights at a point, batched
by the scales. -/
def stackedBasis (scales : List E) (claims : List StackClaim) : List E → E :=
  fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

/-- **The statement's weight function a Rust `GluedWeight` stands for**: `Ood(point)` is
`glueLevel`'s `eqEval point`, `Queries(mu, queries, weights)` its `inducedWeight`. -/
def toGluedWeight : whir.GluedWeight → List E → E
  | .Ood oodPoint => fun x ↦ eqEval (toEs oodPoint) x
  | .Queries mu queries queryWeights => inducedWeight mu.val (toQueries queries.val)
      (toEs queryWeights)

/-- The points a Rust `GluedWeight` is evaluated at without a panic: an out-of-domain claim's
are as long as its point; a query batch's subspace takes `mu < 64` (`1u64 << mu`). -/
def GluedWeight.Fits : whir.GluedWeight → Nat → Prop
  | .Ood oodPoint, n => oodPoint.length = n
  | .Queries mu _ _, _ => mu.val < 64

/-- The statement's glued claim a Rust `GluedClaim` stands for. -/
def toGlued (g : whir.GluedClaim) : GluedClaim :=
  ⟨toE g.scalar, g.fold_start.val, toGluedWeight g.weight⟩

/-! ## The level loop -/

/-- **The statement's running state a Rust `Opening` stands for**: the claim, the folds and the
glued claims. The root and the `finished` flag are the loop's (`LevelInv`). -/
def toWhirState (o : whir.Opening) : WhirState :=
  ⟨toE o.claim, toEs o.folds, o.glued.val.map toGlued⟩

/-- The shape of the commitment level `i` opens, as the statement recorded it when the root was
read: `commitStack`'s for level 0 (`2^fold` words a leaf, `lanes` of them carried), `whirLevels`'
for a deeper level (`3 · 2^fold` words, all carried); `muBefore` the variables left before the
level's folds. -/
def rootShape (lanes i muBefore : Nat) (level : Whir.Level) : Nat × Nat × Nat :=
  (levelHeight muBefore level, if i = 0 then 2 ^ level.fold else 3 * 2 ^ level.fold,
    if i = 0 then lanes else 3 * 2 ^ level.fold)

/-- **What `verify_whir`'s loop keeps** before level `i` of the ladder `config` of a
`logN`-variable stack: the transcript is well formed and checked, with no grind's challenge
waiting and room for the openings still to record; the folds so far are the levels' before `i`;
the statement's roots are exactly the `i + 1` read so far, the last the root the `Opening` holds,
with the shape level `i` opens it at; and the glued claims are two a level, each weight taking
the terminal point from its level on. -/
structure LevelInv (logN lanes : Nat) (config : List Whir.Level) (i : Nat)
    (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) (o : whir.Opening) :
    Prop where
  wf : Transcript.WF t
  checked : t.checked = true
  ground : t.sponge.ground = none
  openings : t.read.openings.val.length + (config.length - i) ≤ Usize.max
  folds : o.folds.val.length = ((config.take i).map (·.fold)).sum
  roots_length : roots.length = i + 1
  root : ∀ level, config[i]? = some level →
    roots[i]? = some (toDigest o.root, rootShape lanes i (logN - o.folds.val.length) level)
  glued_length : o.glued.val.length = 2 * i
  glued : ∀ g ∈ o.glued.val, g.fold_start.val ≤ o.folds.val.length ∧
    GluedWeight.Fits g.weight (logN - g.fold_start.val)

end VerifierProofs
