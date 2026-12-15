import VerifierProofs.Bus.Table
import VerifierProofs.Whir.Run

/-!
# What the walk reads of the statement's runs

Facts about the statement's verifier programs (`formal/Statement/Verifier/`) alone, with no Rust
in them: the phases before the stacked opening open no commitment (`NoQuery`), and the shape of
what the bus and the table sumcheck return. The walk (`VerifierProofs/Walk.lean`) discharges with
them the side conditions of the layers it calls.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

namespace VerifierProofs.Walk

open VerifierProofs.Whir (NoQuery)

/-! ## The phases that open nothing -/

theorem NoQuery.require (c : Prop) {inst : Decidable c} :
    NoQuery (@VerifierProgram.require c inst) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem NoQuery.liftOption {α : Type} (o : Option α) : NoQuery (liftOption o) := by
  cases o <;> trivial

theorem NoQuery.fail {α : Type} : NoQuery (VerifierProgram.fail : VerifierProgram α) := trivial

/-- Close a `NoQuery` goal on a program built, by binds, matches and conditionals, from programs
with a `NoQuery` lemma here, in `VerifierProofs/Whir/Run.lean` or among the terms given. -/
syntax "no_query" "[" term,* "]" : tactic

macro_rules
  | `(tactic| no_query [$hs,*]) => do
    let hs := hs.getElems
    `(tactic| repeat' first
      | with_reducible exact NoQuery.require _
      | with_reducible exact NoQuery.liftOption _
      | with_reducible exact NoQuery.readScalar
      | with_reducible exact NoQuery.readScalars _
      | with_reducible exact NoQuery.sampleChallenge
      | with_reducible exact NoQuery.sampleChallenges _
      | with_reducible exact NoQuery.sumcheck _ _ _
      | with_reducible exact NoQuery.readCommitment _ _ _
      | with_reducible exact NoQuery.pure _
      | with_reducible exact NoQuery.fail
      $[| with_reducible exact $hs]*
      | with_reducible refine NoQuery.bind ?_ (fun _ ↦ ?_)
      | fail_if_no_progress (conv => zeta)
      | split)

theorem NoQuery.readAnnouncedSizes (bytecode : List K) : NoQuery (readAnnouncedSizes bytecode) := by
  unfold LeanVM.Protocol.Verifier.readAnnouncedSizes
  no_query []

theorem NoQuery.commitStack (logN logInvRate lanes : ℕ) :
    NoQuery (commitStack logN logInvRate lanes) := by
  unfold LeanVM.Protocol.Verifier.commitStack
  no_query []

theorem NoQuery.readOod (stackLog : ℕ) : NoQuery (readOod stackLog) := by
  unfold LeanVM.Protocol.Verifier.readOod
  no_query []

theorem NoQuery.gkrStep (step : ℕ) (state : GkrState) : NoQuery (gkrStep step state) := by
  unfold LeanVM.Protocol.Verifier.gkrStep
  no_query []

theorem NoQuery.gkrLayers (depth : ℕ) : ∀ state : GkrState, NoQuery (gkrLayers depth state) := by
  induction depth using Nat.strong_induction_on with
  | _ depth ih =>
    intro state
    match depth, ih with
    | 0, _ =>
      unfold LeanVM.Protocol.Verifier.gkrLayers
      exact NoQuery.pure _
    | 1, ih =>
      unfold LeanVM.Protocol.Verifier.gkrLayers
      no_query [NoQuery.gkrStep _ _, ih 0 (by omega) _]
    | n + 2, ih =>
      unfold LeanVM.Protocol.Verifier.gkrLayers
      no_query [NoQuery.gkrStep _ _, ih (n + 1) (by omega) _, ih n (by omega) _]

theorem NoQuery.verifyGkrGrandProducts (depth : ℕ) : NoQuery (verifyGkrGrandProducts depth) := by
  unfold LeanVM.Protocol.Verifier.verifyGkrGrandProducts
  no_query [NoQuery.gkrLayers _ _]

theorem NoQuery.bytecodeShare (weights bytecodeLow : List E) :
    NoQuery (bytecodeShare weights bytecodeLow) := by
  unfold LeanVM.Protocol.Verifier.bytecodeShare
  no_query []

theorem NoQuery.verifyBusBalance (layout : Layout) : NoQuery (verifyBusBalance layout) := by
  unfold LeanVM.Protocol.Verifier.verifyBusBalance
  no_query [NoQuery.verifyGkrGrandProducts _, NoQuery.bytecodeShare _ _]

theorem NoQuery.tableTerms (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E),
      NoQuery (tableTerms constraintPowers formPowers point rows cursor final)
  | [], _, _ => trivial
  | (table, height, forms, weight) :: rest, cursor, final => by
    unfold LeanVM.Protocol.Verifier.tableTerms
    no_query [NoQuery.tableTerms constraintPowers formPowers point rest _ _]

theorem NoQuery.tableSumcheck (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    NoQuery (tableSumcheck heights busForms constraintPowers formPowers equalityPoint target) := by
  unfold LeanVM.Protocol.Verifier.tableSumcheck
  no_query [NoQuery.tableTerms _ _ _ _ _ _]

theorem NoQuery.tablePhase (layout : Layout) (bus : BusResult) :
    NoQuery (tablePhase layout bus) := by
  unfold LeanVM.Protocol.Verifier.tablePhase
  no_query [NoQuery.tableSumcheck _ _ _ _ _ _]

theorem NoQuery.publicInputPhase (layout : Layout) (publicInput : Digest256) :
    NoQuery (publicInputPhase layout publicInput) := by
  unfold LeanVM.Protocol.Verifier.publicInputPhase
  no_query []

theorem NoQuery.keccakClaims (out input : List E) : NoQuery (keccakClaims out input) := by
  unfold LeanVM.Protocol.Verifier.keccakClaims
  no_query []

theorem NoQuery.verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    NoQuery (verifyKeccakLayer logSteps step claim) := by
  unfold LeanVM.Protocol.Verifier.verifyKeccakLayer
  no_query []

theorem NoQuery.keccakLayers (logSteps : ℕ) (steps : List ℕ) :
    ∀ claim : KeccakClaim, NoQuery (keccakLayers logSteps steps claim) := by
  induction steps with
  | nil =>
    intro claim
    unfold LeanVM.Protocol.Verifier.keccakLayers
    exact NoQuery.pure _
  | cons step steps ih =>
    intro claim
    unfold LeanVM.Protocol.Verifier.keccakLayers
    no_query [NoQuery.verifyKeccakLayer _ _ _, ih _]

theorem NoQuery.verifyKeccak (logSteps : ℕ) (inst : List E) (output inputs : List E × E) :
    NoQuery (verifyKeccak logSteps inst output inputs) := by
  unfold LeanVM.Protocol.Verifier.verifyKeccak
  no_query [NoQuery.keccakLayers _ _ _]

theorem NoQuery.keccakPhase (layout : Layout) (evaluations : List (List E × List E)) :
    NoQuery (keccakPhase layout evaluations) := by
  unfold LeanVM.Protocol.Verifier.keccakPhase
  no_query [NoQuery.keccakClaims _ _, NoQuery.verifyKeccak _ _ _ _]

theorem NoQuery.ringSwitch (point s : List E) : NoQuery (ringSwitch point s) := by
  unfold LeanVM.Protocol.Verifier.ringSwitch
  no_query []

/-! ## What a run that returns ran -/

/-- A program then another whose run returns: the first's run returned, and the second's from
there returned the same. -/
theorem runV_bind_some {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s : VerifierProgramState} {r : β × VerifierProgramState} (h : runV (p >>= f) s = some r) :
    ∃ a s1, runV p s = some (a, s1) ∧ runV (f a) s1 = some r := by
  rw [runV_bind] at h
  cases hp : runV p s with
  | none => rw [hp] at h; cases h
  | some q => rw [hp] at h; exact ⟨q.1, q.2, rfl, h⟩

/-- A program that returns a value runs to it, leaving the state. -/
theorem runV_pure_some {α : Type} {a : α} {s : VerifierProgramState}
    {r : α × VerifierProgramState} (h : runV (pure a : VerifierProgram α) s = some r) :
    r = (a, s) := by
  rw [show (pure a : VerifierProgram α) = .ret a from rfl, runV_ret] at h
  exact (Option.some.inj h).symm

/-! ## What the bus returns -/

/-- The bytecode's point is the low coordinates it is given, then a coordinate per slot bit. -/
theorem runV_bytecodeShare_length {weights bytecodeLow : List E} {s s' : VerifierProgramState}
    {r : E × List E × E} (h : runV (bytecodeShare weights bytecodeLow) s = some (r, s')) :
    r.2.1.length = bytecodeLow.length + busBits := by
  unfold LeanVM.Protocol.Verifier.bytecodeShare at h
  obtain ⟨share, s1, -, h⟩ := runV_bind_some h
  obtain ⟨p, s2, hp, h⟩ := runV_bind_some h
  obtain ⟨value, s3, -, h⟩ := runV_bind_some h
  obtain ⟨_, s4, -, h⟩ := runV_bind_some h
  have hlen := Whir.runV_sumcheck_length _ _ _ hp
  cases runV_pure_some h
  rw [List.length_append, hlen, List.length_replicate]

/-- A member of a `zipWith` is the function at a member of the first list. -/
theorem exists_of_mem_zipWith {α β γ : Type} (f : α → β → γ) {c : γ} :
    ∀ {l : List α} {m : List β}, c ∈ List.zipWith f l m → ∃ a ∈ l, ∃ b, c = f a b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, rfl⟩
    · obtain ⟨a', ha', b', rfl⟩ := exists_of_mem_zipWith f h
      exact ⟨a', by simp [ha'], b', rfl⟩

/-- The bus's claims are on the framework's first five columns: the memory's three limbs and its
final counters at the low coordinates of the GKR point the memory spans, the bytecode's final
counters at those the bytecode spans. And the bytecode's point is those, then a coordinate per
slot bit. -/
theorem runV_verifyBusBalance_shape {layout : Layout} {s s' : VerifierProgramState}
    {bus : BusResult} (h : runV (verifyBusBalance layout) s = some (bus, s')) :
    (∀ c ∈ bus.claims,
      (c.column < bytecodeFinalCounters ∧ c.point = bus.point.take layout.logMemory) ∨
      (c.column = bytecodeFinalCounters ∧ c.point = bus.point.take layout.logBytecode)) ∧
    bus.bytecodePoint.length = (bus.point.take layout.logBytecode).length + busBits := by
  unfold LeanVM.Protocol.Verifier.verifyBusBalance at h
  conv at h => zeta
  obtain ⟨weights, s1, -, h⟩ := runV_bind_some h
  obtain ⟨beta, s2, -, h⟩ := runV_bind_some h
  obtain ⟨gkr, s3, -, h⟩ := runV_bind_some h
  obtain ⟨_, s4, -, h⟩ := runV_bind_some h
  obtain ⟨memory, s5, -, h⟩ := runV_bind_some h
  obtain ⟨memoryFinal, s6, -, h⟩ := runV_bind_some h
  obtain ⟨bytecodeFinal, s7, -, h⟩ := runV_bind_some h
  obtain ⟨share, s8, hshare, h⟩ := runV_bind_some h
  have hlen := runV_bytecodeShare_length hshare
  cases runV_pure_some h
  refine ⟨fun c hc ↦ ?_, hlen⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a, ha, b, rfl⟩ := exists_of_mem_zipWith _ hc
    refine .inl ⟨?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (by decide : memory0 < bytecodeFinalCounters)
    · exact (by decide : memory1 < bytecodeFinalCounters)
    · exact (by decide : memory2 < bytecodeFinalCounters)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl ⟨(by decide : memoryFinalCounters < bytecodeFinalCounters), rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-! ## What the table sumcheck returns -/

/-- Each row the statement's `readRows` reads is at its table's point. -/
theorem runV_readRows_points (point : List E) :
    ∀ (tables : List (Table × ℕ)) {s s' : VerifierProgramState} {rows : List (List E × List E)},
      runV (Bus.readRows point tables) s = some (rows, s') →
        rows.map (·.1) = tables.map fun t ↦ point.take t.2
  | [], s, s', rows, h => by
    rw [show Bus.readRows point [] = .ret [] from rfl, runV_ret] at h
    cases h; rfl
  | (table, height) :: rest, s, s', rows, h => by
    rw [Bus.readRows_cons] at h
    obtain ⟨evaluations, s1, -, h⟩ := runV_bind_some h
    obtain ⟨rows', s2, hrest, h⟩ := runV_bind_some h
    rw [runV_ret] at h
    cases h
    rw [List.map_cons, List.map_cons, runV_readRows_points point rest hrest]

/-- The table sumcheck returns a row per table: the table's point, of as many coordinates as its
height, and an evaluation per column. There is a height and a row of forms per table. -/
theorem runV_tableSumcheck_shape {heights : List ℕ} {busForms : List (List Form)}
    {constraintPowers formPowers equalityPoint : List E} {target : E}
    {s s' : VerifierProgramState} {rows : List (List E × List E)}
    (hheights : heights.length = tables.length) (hforms : busForms.length = tables.length)
    (h : runV (tableSumcheck heights busForms constraintPowers formPowers equalityPoint target) s =
      some (rows, s')) :
    rows.map (·.1.length) = heights ∧ rows.map (·.2.length) = tableWidths := by
  have hstmt : tableSumcheck heights busForms constraintPowers formPowers equalityPoint target =
      (sumcheck target 4 (List.replicate (heights.foldl max 0) none) >>= fun p ↦
        tableTerms constraintPowers formPowers p.1.reverse
          (List.zip tables (List.zip heights (List.zip busForms
            (tableWeights heights equalityPoint p.1.reverse)))) 0 0 >>=
        fun q ↦ VerifierProgram.require (q.1 = p.2) >>= fun _ ↦ .ret q.2) := rfl
  rw [hstmt] at h
  obtain ⟨p, s1, hp, h⟩ := runV_bind_some h
  obtain ⟨q, s2, hq, h⟩ := runV_bind_some h
  obtain ⟨_, s3, -, h⟩ := runV_bind_some h
  rw [runV_ret] at h
  cases h
  have hpoint : p.1.reverse.length = heights.foldl max 0 := by
    rw [List.length_reverse, Whir.runV_sumcheck_length _ _ _ hp, List.length_replicate]
  rw [Bus.runV_tableTerms, Bus.zip4_map_fst _ _ _ _ hheights hforms (by
    rw [Bus.tableWeights_length, hheights])] at hq
  cases hread : runV (Bus.readRows p.1.reverse (tables.zip heights)) s1 with
  | none => rw [hread] at hq; cases hq
  | some r =>
    obtain ⟨read, s1'⟩ := r
    rw [hread] at hq
    cases hq
    have hzip1 : (tables.zip heights).map (·.1) = tables := List.map_fst_zip (by omega)
    have hzip2 : (tables.zip heights).map (·.2) = heights := List.map_snd_zip (by omega)
    constructor
    · have := congrArg (List.map List.length) (runV_readRows_points _ _ hread)
      rw [List.map_map, List.map_map] at this
      refine this.trans ?_
      conv_rhs => rw [← hzip2]
      refine List.map_congr_left fun t ht ↦ ?_
      have hmem : t.2 ∈ heights := by rw [← hzip2]; exact List.mem_map_of_mem ht
      have := (Bus.le_foldl_max heights 0).2 t.2 hmem
      simp only [Function.comp_apply, List.length_take]
      omega
    · rw [Bus.runV_readRows_length _ _ hread]
      exact (List.map_map (g := Table.width) (f := Prod.fst) (l := tables.zip heights)).symm.trans
        (congrArg (List.map Table.width) hzip1)

/-- The tables' column claims: a claim per column of each table, on the table's block of global
columns, at the table's point. -/
theorem mem_tableColumnClaims {rows : List (List E × List E)} {c : ColumnClaim}
    (hrows : rows.length = tables.length) (h : c ∈ tableColumnClaims rows) :
    ∃ i column, i < tables.length ∧ column < (rows.getD i ([], [])).2.length ∧
      c.column = globalColumnBases.getD i 0 + column ∧ c.point = (rows.getD i ([], [])).1 := by
  unfold tableColumnClaims at h
  obtain ⟨⟨base, point, values⟩, hmem, hc⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨value, column⟩, hvalue, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  rw [List.length_zip] at hi
  rw [List.getElem_zip] at hget
  obtain ⟨hbase, hrow⟩ := Prod.mk.inj hget
  have hrow' : rows.getD i ([], []) = (point, values) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hrow]
  have hbase' : globalColumnBases.getD i 0 = base := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hbase]
  have hcolumn := (List.mem_zipIdx hvalue).2.1
  refine ⟨i, column, by omega, ?_, ?_, ?_⟩
  · rw [hrow']; simpa using hcolumn
  · rw [hbase']
  · rw [hrow']

end VerifierProofs.Walk
