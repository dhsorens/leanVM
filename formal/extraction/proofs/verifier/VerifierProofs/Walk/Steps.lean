import VerifierProofs.Walk.Loops
import VerifierProofs.Walk.Library
import VerifierProofs.Walk.LayoutFacts
import VerifierProofs.Walk.Run
import VerifierProofs.Bytecode
import VerifierProofs.Layout
import VerifierProofs.KeccakGkr
import VerifierProofs.Bus
import VerifierProofs.RingSwitch

/-!
# The walk's steps on the statement's side

`walk` (`crates/verifier/src/lib.rs`) is the statement's `verifyExecution`
(`formal/Statement/Verifier/Lib.lean`) step by step. Here are the statement's steps from each
point on (`verifyRest`, `afterBus`, `afterTables`, `afterPublic`, `afterKeccak`), what each step's
run returns once the Rust's reads are known, and the facts the later steps' preconditions follow
from: a framework column's placement, the shape of every column claim (`claims_shape`), the
openings read so far.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq bytes)
open verifier

namespace VerifierProofs.Walk

open VerifierProofs.Bus (toColumnClaim toTableRows)

/-- The statement's steps after the announced sizes. -/
def verifyRest (publicInput : Digest256) (layout : Layout) (logInverseRate : ℕ) :
    VerifierProgram Unit := do
  commitStack layout.stackLog logInverseRate layout.stackLanes
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance layout
  let evaluations ← tablePhase layout bus
  let claims := bus.claims ++ tableColumnClaims evaluations
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  let (opening, slices) ← keccakPhase layout evaluations
  let (target, weight) ← ringSwitch opening slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  computedBytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-- The statement's steps after the bus. -/
def afterBus (publicInput : Digest256) (layout : Layout) (logInverseRate : ℕ) (ood : StackClaim)
    (bus : BusResult) : VerifierProgram Unit := do
  let evaluations ← tablePhase layout bus
  let claims := bus.claims ++ tableColumnClaims evaluations
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  let (opening, slices) ← keccakPhase layout evaluations
  let (target, weight) ← ringSwitch opening slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  computedBytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-- The statement's steps after the table sumcheck. -/
def afterTables (publicInput : Digest256) (layout : Layout) (logInverseRate : ℕ) (ood : StackClaim)
    (bus : BusResult) (evaluations : List (List E × List E)) : VerifierProgram Unit := do
  let claims := bus.claims ++ tableColumnClaims evaluations
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  let (opening, slices) ← keccakPhase layout evaluations
  let (target, weight) ← ringSwitch opening slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  computedBytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-- The statement's steps after the public input's claims. -/
def afterPublic (layout : Layout) (logInverseRate : ℕ) (ood : StackClaim) (bus : BusResult)
    (evaluations : List (List E × List E)) (claims : List ColumnClaim) : VerifierProgram Unit := do
  let (opening, slices) ← keccakPhase layout evaluations
  let (target, weight) ← ringSwitch opening slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  computedBytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-- A framework column's placement, as the Rust indexes it: there, the statement's, of the
column's log-size, within the stack. -/
theorem placement_index {W : List K} {l : layout.Layout} {L : Layout}
    (hfull : Layout.LayoutFull l L) (hshape : LayoutShape W L) (c : Std.Usize)
    (hc : c.val < globalColumnCount) :
    ∃ p, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (core.option.Option multilinear.Placement))
        l.placements c = ok (some p) ∧
      l.placements.val[c.val]? = some (some p) ∧
      L.placement c.val = Multilinear.toPlacement p ∧
      p.variables.val = (columnKappas L.logMemory L.logBytecode L.tableLogHeights).getD c.val 0 ∧
      p.variables.val ≤ L.stackLog := by
  obtain ⟨P, hP⟩ := hshape.framework c.val hc
  have hlen : c.val < l.placements.length := by
    have h1 := congrArg List.length hfull.placements
    rw [List.length_map, hshape.placements] at h1
    show c.val < l.placements.val.length
    omega
  obtain ⟨o, ho, hov⟩ := Library.vec_index l.placements c hlen
  have hP' := hP
  rw [hfull.placements, List.getElem?_map, hov] at hP'
  cases o with
  | none => cases hP'
  | some p =>
    have hPp : P = Multilinear.toPlacement p := by
      simpa using hP'.symm
    obtain ⟨hk, hs⟩ := hshape.placed c.val P hP
    refine ⟨p, ho, hov, ?_, ?_, ?_⟩
    · rw [Layout.placement, List.getD_eq_getElem?_getD, hP, hPp]; rfl
    · rw [← hk, hPp]; rfl
    · rw [hPp] at hs; exact hs

/-- The tables' claims are at most one per evaluation. -/
theorem tableColumnClaims_length_le (rows : List (List E × List E)) :
    (tableColumnClaims rows).length ≤ (rows.map (·.2.length)).sum := by
  unfold tableColumnClaims
  generalize globalColumnBases = bases
  induction rows generalizing bases with
  | nil => simp
  | cons row rows ih =>
    cases bases with
    | nil => simp
    | cons base bases =>
      rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (by simp) (ih bases)

/-- The public input's phase, once its challenge is sampled. -/
theorem runV_publicInputPhase (L : Layout) (publicInput : Digest256) {s s' : VerifierProgramState}
    {c : E} (h : runV VerifierProgram.sampleChallenge s = some (c, s')) :
    runV (publicInputPhase L publicInput) s =
      some (List.zipWith
        (fun column value ↦ (⟨column,
          c :: List.replicate ((L.placement memory0).variableCount - 1) 0, value⟩ : ColumnClaim))
        [memory0, memory1, memory2]
        (([0, 1, 2] : List (Fin 3)).map fun limb ↦ multilinearEval
          [ofK ((Protocol.KeccakHash.digestHalves publicInput).1.limb limb),
            ofK ((Protocol.KeccakHash.digestHalves publicInput).2.limb limb)] [c]), s') := by
  rw [show publicInputPhase L publicInput = VerifierProgram.sampleChallenge >>= _ from rfl,
    Whir.runV_some_bind h]
  rfl

/-- The public input's claims, from the limbs of the two halves the Rust reads. -/
theorem publicClaims_eq (point : List E) (c : E) (first second : field.E)
    (halves : E × E) (h : (toE first, toE second) = halves) :
    List.zipWith (fun column value ↦ (⟨column, point, value⟩ : ColumnClaim))
        [memory0, memory1, memory2]
        (([0, 1, 2] : List (Fin 3)).map fun limb ↦ multilinearEval
          [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [c]) =
      publicClaims point c [(first.c0, second.c0), (first.c1, second.c1), (first.c2, second.c2)] := by
  subst h
  rfl

/-- The statement's steps after the Keccak reduction. -/
def afterKeccak (layout : Layout) (logInverseRate : ℕ) (ood : StackClaim) (bus : BusResult)
    (claims : List ColumnClaim) (opening slices : List E) : VerifierProgram Unit := do
  let (target, weight) ← ringSwitch opening slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  computedBytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-- An entry of a list bounded entry by entry, or the default `0`. -/
theorem getD_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x ≤ n) (i : ℕ) : l.getD i 0 ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact Nat.zero_le n
  | some x => exact h x (List.mem_of_getElem? hi)

/-- The Keccak phase on the `KECCAK` table's row: its claims, then the reduction. -/
theorem keccakPhase_eq (L : Layout) (evaluations : List (List E × List E)) (point values : List E)
    (h : evaluations.getD opKeccak ([], []) = (point, values)) :
    keccakPhase L evaluations =
      (keccakClaims ((List.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
        ((List.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0) >>= fun x ↦
        verifyKeccak (L.tableLogHeights.getD opKeccak 0) point x.1 x.2) := by
  unfold keccakPhase
  rw [h]

/-- A window of a list, entry by entry. -/
theorem slice_map_eq_range {α β : Type} (f : α → β) (d : β) (l : List α) (a n : ℕ)
    (h : a + n ≤ l.length) :
    (List.slice a (a + n) l).map f = (List.range n).map fun w ↦ (l.map f).getD (a + w) d := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.slice, List.length_map, List.length_take, List.length_drop, List.length_range]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.slice, List.getElem_map, List.getElem_take, List.getElem_drop,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-- **Every column claim the walk collects is on a column of the layout, at a point as long as
the column's log-size**: the bus's on the memory and the bytecode, the tables' at their tables'
points, the public input's on the memory. -/
theorem claims_shape {W : List K} {L : Layout} (hshape : LayoutShape W L) {R : BusResult}
    {s s' : VerifierProgramState} (hbus : runV (verifyBusBalance L) s = some (R, s'))
    (hpoint : R.point.length = (busLayout [0, L.logMemory, L.logBytecode] L.push).depth)
    {rows : List (List E × List E)} (hpoints : rows.map (·.1.length) = L.tableLogHeights)
    (hwidths : rows.map (·.2.length) = tableWidths) {point : List E} {c : E}
    {pairs : List (Std.U64 × Std.U64)} (hpublic : point.length = L.logMemory) :
    ∀ C ∈ R.claims ++ tableColumnClaims rows ++ publicClaims point c pairs,
      C.column < globalColumnCount + tableWidths.sum ∧
        C.point.length =
          (columnKappas L.logMemory L.logBytecode L.tableLogHeights).getD C.column 0 := by
  intro C hC
  rw [List.mem_append, List.mem_append] at hC
  rcases hC with (hC | hC) | hC
  · rcases (runV_verifyBusBalance_shape hbus).1 C hC with ⟨hcol, hpt⟩ | ⟨hcol, hpt⟩
    · have hcol' : C.column < 4 := hcol
      refine ⟨by rw [tableWidths_val]; show _ < 6 + _; omega, ?_⟩
      rw [hpt, List.length_take, hpoint, Nat.min_eq_left hshape.depthMemory]
      interval_cases h : C.column <;> rfl
    · have hcol' : C.column = 4 := hcol
      refine ⟨by rw [tableWidths_val]; show _ < 6 + _; omega, ?_⟩
      rw [hpt, List.length_take, hpoint, Nat.min_eq_left hshape.depthBytecode, hcol']
      rfl
  · have hrows : rows.length = tables.length := by
      have := congrArg List.length hwidths
      rw [List.length_map, tableWidths_val] at this
      exact this
    obtain ⟨i, column, hi, hcolumn, hcol, hpt⟩ := mem_tableColumnClaims hrows hC
    have hw : (rows.getD i ([], [])).2.length = tableWidths.getD i 0 := by
      have := congrArg (·.getD i 0) hwidths
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hrows ▸ hi)]
        using this
    have hp : (rows.getD i ([], [])).1.length = L.tableLogHeights.getD i 0 := by
      have := congrArg (·.getD i 0) hpoints
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hrows ▸ hi)]
        using this
    rw [hw] at hcolumn
    refine ⟨?_, ?_⟩
    · rw [hcol]
      rw [tableWidths_val] at hcolumn ⊢
      rw [globalColumnBases_val]
      have hi' : i < 6 := hi
      interval_cases i <;>
        simp [List.getD_eq_getElem?_getD, globalColumnCount] at hcolumn ⊢ <;> omega
    · rw [hcol, hpt, hp]
      exact (columnKappas_table _ _ _ i column hi hcolumn).symm
  · obtain ⟨column, hcolumn, pair, rfl⟩ := exists_of_mem_zipWith _ hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcolumn
    have hlt : column < 3 := by rcases hcolumn with rfl | rfl | rfl <;> decide
    refine ⟨by rw [tableWidths_val]; show column < 6 + 195; omega, ?_⟩
    show point.length = _
    rw [hpublic]
    rcases hcolumn with rfl | rfl | rfl <;> rfl

/-- The steps after the Keccak reduction: the ring switch, the stacked opening, the bytecode's
value. -/
theorem afterKeccak_eq (L : Layout) (rate : ℕ) (ood : StackClaim) (R : BusResult)
    (claims : List ColumnClaim) (opening slices : List E) :
    afterKeccak L rate ood R claims opening slices =
      ringSwitch opening slices >>= fun x ↦
        (verifyStackedOpening L.stackLog rate
          (ringSwitchClaim L x.1 x.2 :: claims.filterMap (·.onStack L) ++ [ood]) >>= fun _ ↦
          computedBytecodeValue L.bytecode R.bytecodePoint R.bytecodeValue) := rfl

/-- The ring switch, once its challenges are sampled. -/
theorem runV_ringSwitch (opening slices : List E) {s s' : VerifierProgramState} {ch : List E}
    (h : runV (VerifierProgram.sampleChallenges 16) s = some (ch, s')) :
    runV (ringSwitch opening slices) s =
      some ((ringTarget slices (ch.take ringMapWidth) (ch.drop ringMapWidth),
        fun rPrime ↦ ringWeight opening rPrime
          (ringCoefficients (ch.take ringMapWidth) (ch.drop ringMapWidth))), s') := by
  have h' : runV (VerifierProgram.sampleChallenges (2 * ringMapWidth)) s = some (ch, s') := h
  rw [show ringSwitch opening slices =
    VerifierProgram.sampleChallenges (2 * ringMapWidth) >>= _ from rfl, Whir.runV_some_bind h']
  rfl

/-- A step that opens no commitment leaves as many openings read. -/
theorem openings_step {α : Type} {p : VerifierProgram α} (hp : Whir.NoQuery p)
    {roots roots' : List (Digest256 × Nat × Nat × Nat)} {t t' : transcript.Transcript} {a : α}
    (h : runV p (toVState roots t) = some (a, toVState roots' t')) :
    t'.read.openings.length = t.read.openings.length := by
  rw [← Whir.toVState_openings_length roots' t', ← Whir.toVState_openings_length roots t,
    Whir.runV_openings hp h]

/-- The statement's run accepts: it returns with every byte read, as `runProof` asks. -/
def Accepts (o : Option (Unit × VerifierProgramState)) : Prop :=
  ∃ s, o = some ((), s) ∧ s.proof.isEmpty = true

/-- A rejected run against a Rust error: neither accepts. -/
theorem rejects {e : VerifierError} {o : Option (Unit × VerifierProgramState)} (h : o = none) :
    (∃ summary : Summary, (core.result.Result.Err e : core.result.Result Summary VerifierError) =
      .Ok summary) ↔ Accepts o := by
  subst h
  constructor
  · rintro ⟨_, h⟩
    cases h
  · rintro ⟨_, h, _⟩
    cases h

/-- A run of `pure`. -/
theorem runV_pure {α : Type} (a : α) (s : VerifierProgramState) :
    runV (pure a : VerifierProgram α) s = some (a, s) := runV_ret a s

/-- The announced sizes, once read: the checks `readAnnouncedSizes` makes of them, in order. -/
theorem runV_readAnnouncedSizes (W : List K) {s s' : VerifierProgramState} {announced : List E}
    (h : runV (VerifierProgram.readScalars (2 + tables.length)) s = some (announced, s')) :
    runV (readAnnouncedSizes W) s =
      if (announced.all fun value ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) = true then
        if 1 ≤ kToNat ((announced.getLastD 0).limb 0) ∧
            kToNat ((announced.getLastD 0).limb 0) ≤ 4 then
          match buildLayout W (kToNat ((announced.headD 0).limb 0))
              (((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)) with
          | some L =>
            if Whir.minLogStack ≤ L.stackLog ∧ L.stackLog ≤ Whir.maxLogStack then
              some ((L, kToNat ((announced.getLastD 0).limb 0)), s')
            else none
          | none => none
        else none
      else none := by
  unfold readAnnouncedSizes
  rw [Whir.runV_some_bind h]
  simp only [runV_bind, Whir.runV_require]
  split_ifs with h1 h2
  · simp only [Option.bind_some]
    cases hL : buildLayout W (kToNat ((announced.headD 0).limb 0))
        (((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)) with
    | none => rfl
    | some L =>
      simp only [Protocol.Verifier.liftOption, runV_ret, Option.bind_some]
      split_ifs with h3
      · simp only [Option.bind_some, runV_pure]
      · rfl
  · rfl
  · rfl
  · rfl

/-- Within the stack sizes and rates the walk accepts, the ladder has a first level. -/
theorem ladder_cons {logN rate : ℕ} (h : 16 ≤ logN ∧ logN ≤ 30) (hr : 1 ≤ rate ∧ rate ≤ 4) :
    ∃ queries rest, Whir.ladder logN rate = some (⟨6, rate, queries⟩ :: rest) := by
  have := Whir.Config.factsOk_ladder (logN - 16) (List.mem_range.mpr (by omega)) (rate - 1)
    (List.mem_range.mpr (by omega))
  rw [show logN - 16 + 16 = logN by omega, show rate - 1 + 1 = rate by omega] at this
  cases hl : Whir.ladder logN rate with
  | none => rw [hl] at this; cases this
  | some config =>
    obtain ⟨queries, rest, rfl⟩ := (Whir.ladder_facts hl).head
    exact ⟨queries, rest, rfl⟩

/-- `commitStack` reads the root of the ladder's first level. -/
theorem runV_commitStack {logN rate lanes : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (h : Whir.ladder logN rate = some (level :: rest)) (s : VerifierProgramState) :
    runV (commitStack logN rate lanes) s =
      runV (VerifierProgram.readCommitment (levelHeight logN level) (2 ^ level.fold) lanes) s := by
  unfold commitStack
  rw [h]
  rfl

/-- `?` on an `Err`, where the statement's run rejects. -/
syntax "rust_err " term : tactic
macro_rules
  | `(tactic| rust_err $e) => `(tactic|
    refine ⟨.Err $e, (bind_of_eq (Multilinear.branch_err $e) _).trans
      (Multilinear.from_residual_err _ $e), rejects ?_⟩)

/-- The number the statement reads off an announced value is the Rust value's first limb. -/
theorem kToNat_limb0 (e : field.E) : kToNat ((toE e).limb 0) = e.c0.val := rfl


/-- A run that returns at a Rust transcript's state accepts exactly when the transcript has no
byte left. -/
theorem accepts_iff (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) :
    Accepts (some ((), toVState roots t)) ↔ (bytes t.proof.val).isEmpty = true := by
  constructor
  · rintro ⟨s, hs, hempty⟩
    obtain rfl : toVState roots t = s := (Prod.mk.inj (Option.some.inj hs)).2
    exact hempty
  · exact fun h ↦ ⟨_, rfl, h⟩

end VerifierProofs.Walk
