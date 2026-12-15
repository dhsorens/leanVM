import VerifierProofs.Bus.Layout

/-!
# What the walk reads of the statement's layout

Facts about the statement's `buildLayout` (`formal/Statement/Verifier/Layout.lean`) alone, with no
Rust in them: the shape of the layout it returns. The walk (`VerifierProofs/Walk.lean`) discharges
with them the side conditions of the layers it calls, where the Rust would index past an end,
shift too far or assert, and the statement returns a value.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier

namespace VerifierProofs.Walk

/-! ## The stacked cube -/

/-- The stacked cube holds each of its blocks: no size is above the total's log-size. -/
theorem le_stackOffsets (sizes : List ℕ) (i : ℕ) (h : i < sizes.length) :
    sizes.getD i 0 ≤ (stackOffsets sizes).2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact Bus.le_stackOffsets_depth sizes _ (List.getElem_mem h)

/-- The stacked cube holds its blocks together. -/
theorem sum_le_stackOffsets (sizes : List ℕ) :
    (sizes.map fun s ↦ 2 ^ s).sum ≤ 2 ^ (stackOffsets sizes).2 := by
  rw [Bus.stackOffsets_depth]
  exact Bus.le_two_pow_log2Ceil _

/-! ## Sizes -/

/-- A count within `2^k` has a log-size within `k`. -/
theorem log2Ceil_le {n k : ℕ} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  unfold log2Ceil bitLength
  split_ifs with h0
  · omega
  · have : Nat.log2 (n - 1) < k := (Nat.log2_lt h0).mpr (by omega)
    omega

/-- A power of two is two to its strict logarithm. -/
theorem eq_two_pow_of_log2Strict {n k : ℕ} (h : log2Strict n = some k) : n = 2 ^ k := by
  unfold log2Strict at h
  split_ifs at h with hn
  obtain rfl : bitLength n - 1 = k := Option.some.inj h
  have h2 := Multilinear.eq_two_pow_of_and_pred n hn.1 hn.2
  have hb : bitLength n - 1 = Nat.log2 n := by
    unfold bitLength
    rw [ite_eq_right (by omega)]
    omega
  rw [hb]
  exact h2

/-! ## The tables, evaluated -/

/-- The tables' widths. -/
theorem tableWidths_val : tableWidths = [15, 15, 8, 15, 14, 128] := by decide +kernel

/-- Each table's first global column. -/
theorem globalColumnBases_val : globalColumnBases = [6, 21, 36, 44, 59, 73] := by decide +kernel

/-- A table's opcode is its index. -/
theorem tables_opcodes : tables.map Table.opcode = List.range tables.length := by decide +kernel

/-- Every table pushes on the bus, so has a block in the push tree. -/
theorem tables_push_ne_nil : ∀ T ∈ tables, T.flushes.push ≠ [] := by decide +kernel

/-- The `KECCAK` table's input lanes are among its columns. -/
theorem keccakIn_lanes_le : keccakIn + 25 ≤ keccakColumns.length := by decide +kernel

/-- A `KECCAK` column with a `q_keccak` slot is one of the table's columns. -/
theorem lt_of_keccakSlotOf {l slot : ℕ} (h : keccakSlotOf l = some slot) :
    l < tableWidths.getD opKeccak 0 := by
  have hw : tableWidths.getD opKeccak 0 = keccakColumns.length := rfl
  rw [hw]
  unfold keccakSlotOf at h
  split_ifs at h with hl
  · have := keccakIn_lanes_le
    omega
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨j, hj, -⟩ := h
    have hmem : l ∈ keccakCommitted.take qkeccakSpare := by
      by_contra hn
      rw [List.idxOf?_eq_none_iff.mpr hn] at hj
      cases hj
    have := List.mem_of_mem_take hmem
    unfold keccakCommitted at this
    exact List.mem_range.mp (List.mem_filter.mp this).1

/-! ## The columns' log-sizes -/

/-- A run of repeated values per item: the value at an index within an item's run. -/
theorem flatMap_replicate_getElem? {α β : Type} (w : α → ℕ) (v : α → β) :
    ∀ (ts : List α) (i column : ℕ) (t : α), ts[i]? = some t → column < w t →
      (ts.flatMap fun t ↦ List.replicate (w t) (v t))[((ts.take i).map w).sum + column]? =
        some (v t)
  | [], i, _, t, h, _ => by simp at h
  | a :: ts, 0, column, t, h, hc => by
    obtain rfl : a = t := by simpa using h
    rw [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
      List.getElem?_append_left (by simpa using hc), List.getElem?_replicate, ite_eq_left hc]
  | a :: ts, i + 1, column, t, h, hc => by
    have ih := flatMap_replicate_getElem? w v ts i column t (by simpa using h) hc
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.getElem?_append_right (by simp; omega)]
    rw [← ih]
    congr 1
    simp only [List.length_replicate]
    omega

/-- The log-sizes of the framework's columns and `q_keccak`. -/
theorem columnKappas_framework (logMemory logBytecode : ℕ) (heights : List ℕ) :
    (columnKappas logMemory logBytecode heights).take globalColumnCount =
      [logMemory, logMemory, logMemory, logMemory, logBytecode,
        heights.getD opKeccak 0 + qkeccakSlotBits] := rfl

/-- A log-size per global column. -/
theorem columnKappas_length (logMemory logBytecode : ℕ) (heights : List ℕ) :
    (columnKappas logMemory logBytecode heights).length = globalColumnCount + tableWidths.sum := by
  simp only [columnKappas, List.length_append, List.length_flatMap, List.length_replicate,
    List.length_cons, List.length_nil, tableWidths, globalColumnCount]

/-- The log-size of a table's column: the table's log-height. -/
theorem columnKappas_table (logMemory logBytecode : ℕ) (heights : List ℕ) (i column : ℕ)
    (hi : i < tables.length) (hcolumn : column < tableWidths.getD i 0) :
    (columnKappas logMemory logBytecode heights).getD (globalColumnBases.getD i 0 + column) 0 =
      heights.getD i 0 := by
  obtain ⟨T, hT⟩ : ∃ T, tables[i]? = some T := ⟨_, List.getElem?_eq_getElem hi⟩
  have hop : T.opcode = i := by
    have := congrArg (·[i]?) tables_opcodes
    simp only [List.getElem?_map, hT, Option.map_some, List.getElem?_range hi] at this
    exact Option.some.inj this
  have hw : tableWidths.getD i 0 = T.width := by
    simp [tableWidths, List.getD_eq_getElem?_getD, hT]
  have hbase : globalColumnBases.getD i 0 =
      globalColumnCount + ((tables.take i).map Table.width).sum := by
    simp [globalColumnBases, tableWidths, List.getD_eq_getElem?_getD, hi, List.map_take]
  have h := flatMap_replicate_getElem? Table.width (fun t ↦ heights.getD t.opcode 0) tables i
    column T hT (by omega)
  rw [List.getD_eq_getElem?_getD, hbase, Nat.add_assoc]
  show (([logMemory, logMemory, logMemory, logMemory, logBytecode,
    heights.getD opKeccak 0 + qkeccakSlotBits] ++ _)[_]?).getD 0 = _
  rw [List.getElem?_append_right (by simp [globalColumnCount])]
  simp only [List.length_cons, List.length_nil, globalColumnCount, Nat.zero_add,
    Nat.add_sub_cancel_left]
  rw [h, Option.getD_some, hop]

/-- A framework column or `q_keccak` has no `q_keccak` slot and is not a virtual column. -/
theorem framework_block {c : ℕ} (hc : c < globalColumnCount) :
    keccakSlot c = none ∧ c ∉ keccakVirtualColumns := by
  have hb : globalColumnBases.getD opKeccak 0 = 73 := by rw [globalColumnBases_val]; rfl
  have hc' : c < 6 := hc
  constructor
  · unfold keccakSlot
    rw [ite_eq_right (by omega)]
  · unfold keccakVirtualColumns
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro x _ h
    omega

/-! ## The placements -/

/-- A placement or `none` per column. -/
theorem placementsOf_length (kappas : List ℕ) : (placementsOf kappas).1.length = kappas.length := by
  simp [placementsOf]

/-- The stack's log-size is at least the least a commitment takes, and at least the log-size of
the committed blocks' total. -/
theorem placementsOf_stackLog (kappas : List ℕ) :
    (placementsOf kappas).2.1 = max Whir.minLogStack (stackOffsets
      (((List.range kappas.length).filter fun c ↦
        (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map (kappas.getD · 0))).2 := rfl

/-- A committed block's log-size is within the stack's. -/
theorem block_le_stackLog (kappas : List ℕ) {c : ℕ} (hc : c < kappas.length)
    (hslot : keccakSlot c = none) (hvirtual : c ∉ keccakVirtualColumns) :
    kappas.getD c 0 ≤ (placementsOf kappas).2.1 := by
  rw [placementsOf_stackLog]
  refine le_trans ?_ (le_max_right _ _)
  refine Bus.le_stackOffsets_depth _ _ (List.mem_map.mpr ⟨c, ?_, rfl⟩)
  simp [hc, hslot, hvirtual]

/-- A placed column's variables are its log-size. -/
theorem placementsOf_placed (kappas : List ℕ) {c : ℕ} {p : Placement}
    (h : (placementsOf kappas).1[c]? = some (some p)) :
    c < kappas.length ∧ p.variableCount = kappas.getD c 0 ∧
      ((keccakSlot c).isSome ∨ (keccakSlot c = none ∧ c ∉ keccakVirtualColumns)) := by
  simp only [placementsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff,
    Nat.zero_add] at h
  obtain ⟨⟨kappa, c'⟩, ⟨kappa', hk, heq⟩, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hc : c < kappas.length := (List.getElem?_eq_some_iff.mp hk).1
  have hkd : kappas.getD c 0 = kappa' := by rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  refine ⟨hc, ?_, ?_⟩
  · rw [hkd]
    split at hp
    · obtain rfl := Option.some.inj hp; rfl
    · split_ifs at hp
      obtain rfl := Option.some.inj hp; rfl
  · split at hp
    · next slot hslot => exact Or.inl (by rw [hslot]; rfl)
    · next hslot =>
      split_ifs at hp with hv
      exact Or.inr ⟨hslot, hv⟩

/-- The commitment's leaf carries at most `2^initialFold` lanes: the committed blocks fit the
stack. -/
theorem placementsOf_lanes (kappas : List ℕ) : (placementsOf kappas).2.2 ≤ 64 := by
  set blocks := (List.range kappas.length).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns with hblocks
  set stackLog := (placementsOf kappas).2.1 with hstackLog
  have hlanes : (placementsOf kappas).2.2 =
      committedLanes (blocks.map fun c ↦ 2 ^ kappas.getD c 0).sum stackLog := rfl
  have hmin : 16 ≤ stackLog := by
    rw [hstackLog, placementsOf_stackLog]; exact le_max_left _ _
  have hsum : (blocks.map fun c ↦ 2 ^ kappas.getD c 0).sum ≤ 2 ^ stackLog := by
    have h := sum_le_stackOffsets (blocks.map (kappas.getD · 0))
    rw [List.map_map] at h
    refine h.trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [hstackLog, placementsOf_stackLog]; exact le_max_right _ _
  rw [hlanes]
  unfold committedLanes
  have hfold : Whir.initialFold = 6 := rfl
  rw [hfold]
  have hpow : 2 ^ stackLog = 64 * 2 ^ (stackLog - 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (stackLog - 6) := Nat.pow_pos (by omega)
  rw [Nat.lt_succ_iff.symm, Nat.div_lt_iff_lt_mul hpos]
  omega

/-! ## The layout -/

/-- **What the walk reads of a layout `buildLayout` returns.** -/
structure LayoutShape (words : List K) (L : Layout) : Prop where
  bytecode : L.bytecode = words
  /-- The bytecode fills its cube: `2^busBits` words an instruction. -/
  words : words.length = 2 ^ (L.logBytecode + busBits)
  logBytecode : L.logBytecode ≤ 30
  logMemory : minLogMem ≤ L.logMemory ∧ L.logMemory ≤ maxLogMem
  /-- A height per table, each at most `30`, `KECCAK`'s at least its floor. -/
  heights : L.tableLogHeights.length = tables.length
  heightsLe : ∀ h ∈ L.tableLogHeights, h ≤ 30
  keccakHeight : keccakMinStepsLog ≤ L.tableLogHeights.getD opKeccak 0
  /-- The push tree is as deep as the memory, the bytecode and every table are high. -/
  depthMemory : L.logMemory ≤ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth
  depthBytecode : L.logBytecode ≤ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth
  depthHeights : ∀ h ∈ L.tableLogHeights,
    h ≤ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth
  /-- A placement or `none` per global column: the framework's, then each table's. -/
  placements : L.placements.length = globalColumnCount + tableWidths.sum
  /-- A placed column's variables are its log-size, within the stack. -/
  placed : ∀ c p, L.placements[c]? = some (some p) →
    p.variableCount = (columnKappas L.logMemory L.logBytecode L.tableLogHeights).getD c 0 ∧
      p.variableCount ≤ L.stackLog
  /-- The framework's columns and `q_keccak` are committed. -/
  framework : ∀ c < globalColumnCount, ∃ p, L.placements[c]? = some (some p)
  stackLog : Whir.minLogStack ≤ L.stackLog
  /-- The commitment's leaf carries at most `2^initialFold` lanes. -/
  stackLanes : L.stackLanes ≤ 64

/-- The push tree's depth, as `stackOffsets` gives it. -/
theorem busLayout_depth (frameworkLogRows : List ℕ) (blocks : List BusBlock) :
    (busLayout frameworkLogRows blocks).depth =
      (stackOffsets (frameworkLogRows ++ blocks.map (·.logRows))).2 := rfl

/-- The tables' log-heights: a height per table, each within `30` where the rows are within
`2^30`, `KECCAK`'s at least its floor. -/
theorem tableLogHeights_shape (tableRows : List ℕ) (hrows : tableRows.length = tables.length)
    (hle : ∀ r ∈ tableRows, r ≤ 2 ^ 30) :
    let heights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
      tableLogFloors
    heights.length = tables.length ∧ (∀ h ∈ heights, h ≤ 30) ∧
      keccakMinStepsLog ≤ heights.getD opKeccak 0 := by
  intro heights
  refine ⟨by simp [heights, hrows, tableLogFloors, tables], ?_, ?_⟩
  · intro h hh
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
    have hil : i < min tableRows.length 6 := by
      simpa only [heights, List.length_zipWith, tableLogFloors, List.length_cons,
        List.length_nil] using hi
    have hfl : i < tableLogFloors.length := by
      simp only [tableLogFloors, List.length_cons, List.length_nil]; omega
    simp only [heights, List.getElem_zipWith]
    have hr := hle _ (List.getElem_mem (l := tableRows) (n := i) (by omega))
    have hf : tableLogFloors[i] ≤ 9 :=
      (by decide : ∀ f ∈ tableLogFloors, f ≤ 9) _ (List.getElem_mem hfl)
    have := log2Ceil_le hr
    exact max_le (by omega) (by omega)
  · obtain ⟨r, hr⟩ : ∃ r, tableRows[opKeccak]? = some r :=
      ⟨_, List.getElem?_eq_getElem (by rw [hrows]; decide)⟩
    change tableRows[5]? = some r at hr
    have : heights.getD opKeccak 0 = max (log2Ceil r) keccakMinStepsLog := by
      simp [heights, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hr, tableLogFloors,
        opKeccak]
    rw [this]
    exact le_max_right _ _

/-- Every table's log-height is a push block's. -/
theorem mem_push_logRows (heights tableRows : List ℕ) (hheights : heights.length = tables.length)
    (hrows : tableRows.length = tables.length) {h : ℕ} (hh : h ∈ heights) :
    h ∈ (busBlocks heights tableRows).1.map (·.logRows) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
  have hit : i < tables.length := by omega
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil
    (tables_push_ne_nil tables[i] (List.getElem_mem hit))
  refine List.mem_map.mpr ⟨⟨heights[i], tableRows[i], c, tables[i].opcode⟩, ?_, rfl⟩
  simp only [busBlocks, List.mem_flatMap, List.mem_map]
  refine ⟨(tables[i], heights[i], tableRows[i]), ?_, c, by rw [hc]; exact List.mem_cons_self, rfl⟩
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

/-- **`buildLayout`'s layout has the shape the walk reads.** -/
theorem buildLayout_shape {words : List K} {logMemory : ℕ} {tableRows : List ℕ} {L : Layout}
    (h : buildLayout words logMemory tableRows = some L) : LayoutShape words L := by
  unfold buildLayout at h
  split at h
  · cases h
  next logLength hlog =>
  split_ifs at h with hcond
  obtain ⟨hbus, hmin, hmax, hall, hlb, hrows⟩ := hcond
  obtain rfl := (Option.some.inj h).symm
  have hle : ∀ r ∈ tableRows, r ≤ 2 ^ 30 := by simpa using hall
  obtain ⟨hlen, hhle, hkeccak⟩ := tableLogHeights_shape tableRows hrows hle
  set heights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
    tableLogFloors with hheights
  set kappas := columnKappas logMemory (logLength - busBits) heights with hkappas
  have hdepth : ∀ x ∈ [0, logMemory, logLength - busBits] ++
      (busBlocks heights tableRows).1.map (·.logRows),
      x ≤ (busLayout [0, logMemory, logLength - busBits] (busBlocks heights tableRows).1).depth :=
    fun x hx ↦ by rw [busLayout_depth]; exact Bus.le_stackOffsets_depth _ _ hx
  exact {
    bytecode := rfl
    words := by
      show words.length = 2 ^ (logLength - busBits + busBits)
      rw [Nat.sub_add_cancel hbus]
      exact eq_two_pow_of_log2Strict hlog
    logBytecode := hlb
    logMemory := ⟨hmin, hmax⟩
    heights := hlen
    heightsLe := hhle
    keccakHeight := hkeccak
    depthMemory := hdepth _ (by simp)
    depthBytecode := hdepth _ (by simp)
    depthHeights := fun x hx ↦ hdepth _ (List.mem_append_right _
      (mem_push_logRows heights tableRows hlen hrows hx))
    placements := by
      show (placementsOf kappas).1.length = _
      rw [placementsOf_length, hkappas, columnKappas_length]
    placed := by
      intro c p hp
      obtain ⟨hc, hv, hcase⟩ := placementsOf_placed kappas hp
      refine ⟨hv, ?_⟩
      show p.variableCount ≤ (placementsOf kappas).2.1
      rw [hv]
      rcases hcase with hslot | ⟨hslot, hvirtual⟩
      · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hslot
        unfold keccakSlot at hslot
        split_ifs at hslot with hbase
        have hw := lt_of_keccakSlotOf hslot
        have hk := columnKappas_table logMemory (logLength - busBits) heights opKeccak
          (c - globalColumnBases.getD opKeccak 0) (by decide) hw
        rw [Nat.add_sub_cancel' hbase] at hk
        have hq : qkeccak < globalColumnCount := by decide
        have hqk : kappas.getD qkeccak 0 = heights.getD opKeccak 0 + qkeccakSlotBits := rfl
        have := block_le_stackLog kappas (c := qkeccak)
          (by rw [hkappas, columnKappas_length]; exact Nat.lt_add_right _ hq)
          (framework_block hq).1 (framework_block hq).2
        rw [← hkappas] at hk
        omega
      · exact block_le_stackLog kappas hc hslot hvirtual
    framework := by
      intro c hc
      have hlt : c < kappas.length := by
        rw [hkappas, columnKappas_length]; exact Nat.lt_add_right _ hc
      obtain ⟨hslot, hvirtual⟩ := framework_block hc
      show ∃ p, (placementsOf kappas).1[c]? = some (some p)
      simp only [placementsOf, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add,
        List.getElem?_eq_getElem hlt, Option.map_some, hslot, ite_eq_right hvirtual]
      exact ⟨_, rfl⟩
    stackLog := by
      show _ ≤ (placementsOf kappas).2.1
      rw [placementsOf_stackLog]; exact le_max_left _ _
    stackLanes := placementsOf_lanes kappas }

end VerifierProofs.Walk
