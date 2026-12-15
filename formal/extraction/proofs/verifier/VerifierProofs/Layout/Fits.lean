import VerifierProofs.Layout.Side
import VerifierProofs.Layout.Stack
import VerifierProofs.Layout.Place

/-!
# The statement's layout fits the bus's arithmetic

Facts about the statement's `buildLayout` alone, with no Rust in them: `placementsOf` in the form
the Rust's pieces are proved against (`placementsOf_eq`), the sizes the Rust's arithmetic needs
(`kappas_le`, `placedWords_lt`, `slot_fits`), and `Bus.LayoutFits` (`layoutFits`). The push tree
is no deeper than the stack because each of its blocks has a stacked column of its own of the same
size (`pushCols`).
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (LayoutFits)

/-! ## `placementsOf` -/

/-- The offset of a column with a block of its own in the stack of the log-sizes `K`. -/
def offsetAt (K : List ℕ) (c : ℕ) : ℕ :=
  (stackOffsets ((blockCols K.length).map (K.getD · 0))).1.getD ((blockCols K.length).idxOf c) 0

/-- **The statement's `placementsOf`**, by `isBlock` and `slotOf`. -/
theorem placementsOf_eq (K : List ℕ) :
    placementsOf K =
      (K.zipIdx.map (placementAt (fun c ↦ if isBlock c then some (offsetAt K c) else none)
          (offsetAt K 5)),
        max Whir.minLogStack (stackOffsets ((blockCols K.length).map (K.getD · 0))).2,
        committedLanes (placedWords K)
          (max Whir.minLogStack (stackOffsets ((blockCols K.length).map (K.getD · 0))).2)) := by
  unfold placementsOf
  simp only [blockCols_eq]
  refine Prod.ext (List.map_congr_left fun kc _ ↦ ?_) rfl
  obtain ⟨kappa, column⟩ := kc
  simp only [keccakSlot_eq, placementAt, mem_keccakVirtualColumns]
  cases hslot : slotOf column with
  | some slot => rfl
  | none =>
    by_cases h1 : 114 ≤ column <;> by_cases h2 : column < 170 <;>
      simp [isBlock, hslot, h1, h2, offsetAt, blockCols]

/-! ## Sizes -/

/-- A count within `2^k` has a log-size within `k`. -/
theorem log2Ceil_le {n k : ℕ} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  unfold log2Ceil bitLength
  split_ifs with h0
  · omega
  · have : Nat.log2 (n - 1) < k := (Nat.log2_lt h0).mpr (by omega)
    omega

theorem log2Ceil_mono {a b : ℕ} (h : a ≤ b) : log2Ceil a ≤ log2Ceil b :=
  log2Ceil_le (h.trans (Bus.le_two_pow_log2Ceil b))

/-- The tables' log-heights of six row counts. -/
theorem heights_eq (n0 n1 n2 n3 n4 n5 : ℕ) :
    List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) [n0, n1, n2, n3, n4, n5]
        tableLogFloors =
      [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0, max (log2Ceil n3) 0,
        max (log2Ceil n4) 0, max (log2Ceil n5) 9] := rfl

/-- **The statement's `columnKappas`**, table by table. -/
theorem columnKappas_eq (lm lb : ℕ) (H : List ℕ) :
    columnKappas lm lb H = [lm, lm, lm, lm, lb, H.getD 5 0 + 6] ++
      (List.replicate 15 (H.getD 0 0) ++ (List.replicate 15 (H.getD 1 0) ++
      (List.replicate 8 (H.getD 2 0) ++ (List.replicate 15 (H.getD 3 0) ++
      (List.replicate 14 (H.getD 4 0) ++ List.replicate 128 (H.getD 5 0)))))) := by
  have hw : tables.map (fun t ↦ (t.width, t.opcode)) =
      [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (128, 5)] := by decide +kernel
  have hflat : (tables.flatMap fun t ↦ List.replicate t.width (H.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap fun p ↦
        List.replicate p.1 (H.getD p.2 0) := by
    rw [List.flatMap_map]
  have hbits : qkeccakSlotBits = 6 := by decide +kernel
  simp only [columnKappas]
  rw [hflat, hw, hbits]
  simp [opKeccak]

theorem columnKappas_length (lm lb : ℕ) (H : List ℕ) : (columnKappas lm lb H).length = 201 := by
  rw [columnKappas_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]

/-- Every column's log-size is a shift amount, with room to spare. -/
theorem kappas_le {lm lb : ℕ} {H : List ℕ} (hlm : lm ≤ 30) (hlb : lb ≤ 30)
    (hH : ∀ h ∈ H, h ≤ 30) : ∀ k ∈ columnKappas lm lb H, k ≤ 36 := by
  have hget : ∀ i, H.getD i 0 ≤ 30 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases hi : H[i]? with
    | none => simp
    | some h => exact hH h (List.mem_of_getElem? hi)
  intro k hk
  rw [columnKappas_eq] at hk
  have := hget 0
  have := hget 1
  have := hget 2
  have := hget 3
  have := hget 4
  have := hget 5
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hk
  omega

/-- The stacked words fit a `u64`, with room for a slot's shift. -/
theorem placedWords_le {K : List ℕ} (hK : ∀ k ∈ K, k ≤ 36) :
    placedWords K ≤ K.length * 2 ^ 36 := by
  unfold placedWords
  have hlen : (blockCols K.length).length ≤ K.length := by
    unfold blockCols
    exact (List.length_filter_le _ _).trans (by simp)
  refine (List.sum_le_length_nsmul _ (2 ^ 36) ?_).trans ?_
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    refine Nat.pow_le_pow_right (by omega) ?_
    rw [List.getD_eq_getElem?_getD]
    cases hi : K[c]? with
    | none => simp
    | some k => exact hK k (List.mem_of_getElem? hi)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hlen

/-- A stacked column starts within the stacked words. -/
theorem offsetAt_le (K : List ℕ) {c : ℕ} (hc : c < K.length) (hb : isBlock c = true) :
    offsetAt K c ≤ placedWords K := by
  have hmem : c ∈ blockCols K.length := mem_blockCols.mpr ⟨hc, hb⟩
  have h := stackOffsets_fits ((blockCols K.length).map (K.getD · 0))
    ((blockCols K.length).idxOf c) (by
      rw [List.length_map]
      exact List.idxOf_lt_length_of_mem hmem)
  rw [List.map_map] at h
  exact (Nat.le_add_right _ _).trans h

/-! ## The bus's blocks -/

/-- A push or pull block: its owner's height and one of its owner's tuples. -/
theorem mem_sides {H N : List ℕ} {B : BusBlock}
    (hB : B ∈ (busBlocks H N).1 ++ (busBlocks H N).2.1) :
    ∃ T ∈ tables, B.logRows ∈ H ∧ B.owner = T.opcode ∧
      B.coordinates ∈ T.flushes.push ++ T.flushes.pull := by
  simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists] at hB
  rcases hB with ⟨T, h, n, hz, c, hc, rfl⟩ | ⟨T, h, n, hz, c, hc, rfl⟩
  · exact ⟨T, (List.of_mem_zip hz).1, (List.of_mem_zip (List.of_mem_zip hz).2).1, rfl,
      List.mem_append_left _ hc⟩
  · exact ⟨T, (List.of_mem_zip hz).1, (List.of_mem_zip (List.of_mem_zip hz).2).1, rfl,
      List.mem_append_right _ hc⟩

/-- A count block: its owner's height and one column. -/
theorem mem_count {H N : List ℕ} {B : BusBlock} (hB : B ∈ (busBlocks H N).2.2) :
    ∃ T ∈ tables, B.logRows ∈ H ∧ B.owner = T.opcode ∧ B.coordinates.length = 1 := by
  simp only [busBlocks, List.mem_flatMap, List.mem_map, Prod.exists] at hB
  obtain ⟨T, h, n, hz, l, hl, rfl⟩ := hB
  exact ⟨T, (List.of_mem_zip hz).1, (List.of_mem_zip (List.of_mem_zip hz).2).1, rfl, rfl⟩

/-- No tuple is longer than a side has weights. -/
theorem tuples_le : ∀ T ∈ tables, ∀ c ∈ T.flushes.push ++ T.flushes.pull, c.length ≤ 16 := by
  decide +kernel

/-- A side's blocks together are within `192` cubes of `30` variables. -/
theorem side_sum_le (l : List BusBlock) (hl : l.length ≤ 192) (h : ∀ B ∈ l, B.logRows ≤ 30) :
    (l.map fun B ↦ 2 ^ B.logRows).sum ≤ 192 * 2 ^ 30 := by
  refine (List.sum_le_length_nsmul _ (2 ^ 30) ?_).trans ?_
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by omega) (h B hB)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl

/-- The push blocks' log-sizes, table by table. -/
theorem push_sizes (h0 h1 h2 h3 h4 h5 n0 n1 n2 n3 n4 n5 : ℕ) :
    (busBlocks [h0, h1, h2, h3, h4, h5] [n0, n1, n2, n3, n4, n5]).1.map (·.logRows) =
      List.replicate 5 h0 ++ (List.replicate 5 h1 ++ (List.replicate 3 h2 ++
        (List.replicate 5 h3 ++ (List.replicate 5 h4 ++ List.replicate 32 h5)))) := by
  have hl := flushes_lengths
  simp only [tables, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    at hl
  obtain ⟨⟨a0, -⟩, ⟨a1, -⟩, ⟨a2, -⟩, ⟨a3, -⟩, ⟨a4, -⟩, ⟨a5, -⟩⟩ := hl
  simp only [busBlocks, tables, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_map, List.append_nil, Function.comp_def,
    List.map_const', a0, a1, a2, a3, a4, a5]

/-- A stacked column for each block of the push tree, of the block's size: three of the
framework's columns, then columns of each table, as many as it pushes tuples. -/
def pushCols : List ℕ :=
  [0, 1, 4, 6, 7, 8, 9, 10, 21, 22, 23, 24, 25, 36, 37, 38, 44, 45, 46, 47, 48, 59, 60, 61, 62,
    63, 87, 88, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185,
    186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199]

theorem pushCols_sublist : pushCols.Sublist (blockCols 201) := by decide +kernel

/-- **The push tree is no deeper than the stack.** -/
theorem depth_le (lm lb h0 h1 h2 h3 h4 h5 n0 n1 n2 n3 n4 n5 : ℕ) :
    (busLayout [0, lm, lb]
      (busBlocks [h0, h1, h2, h3, h4, h5] [n0, n1, n2, n3, n4, n5]).1).depth ≤
      (placementsOf (columnKappas lm lb [h0, h1, h2, h3, h4, h5])).2.1 := by
  rw [placementsOf_eq]
  show (stackOffsets ([0, lm, lb] ++
    (busBlocks [h0, h1, h2, h3, h4, h5] [n0, n1, n2, n3, n4, n5]).1.map (·.logRows))).2 ≤ _
  refine le_max_of_le_right ?_
  rw [Bus.stackOffsets_depth, Bus.stackOffsets_depth, push_sizes, List.map_map,
    columnKappas_length]
  refine log2Ceil_mono (le_trans ?_
    ((pushCols_sublist.map _).sum_le_sum fun _ _ ↦ Nat.zero_le _))
  have h1le : 1 ≤ 2 ^ lm := Nat.one_le_two_pow
  rw [columnKappas_eq]
  simp only [pushCols, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, Function.comp_def,
    List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, smul_eq_mul]
  simp
  omega

/-! ## `LayoutFits` -/

/-- **The statement's layout fits the bus's arithmetic.** -/
theorem layoutFits {L : Layout} {N : List ℕ} (hN : N.length = 6) (hNle : ∀ n ∈ N, n ≤ 2 ^ 30)
    (hlm : L.logMemory ≤ 30) (hlb : L.logBytecode ≤ 30)
    (hpush : L.push = (busBlocks (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) N
      tableLogFloors) N).1)
    (hpull : L.pull = (busBlocks (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) N
      tableLogFloors) N).2.1)
    (hcount : L.count = (busBlocks (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) N
      tableLogFloors) N).2.2)
    (hstack : L.stackLog = (placementsOf (columnKappas L.logMemory L.logBytecode
      (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) N tableLogFloors))).2.1) :
    LayoutFits L := by
  obtain ⟨n0, n1, n2, n3, n4, n5, rfl⟩ : ∃ n0 n1 n2 n3 n4 n5, N = [n0, n1, n2, n3, n4, n5] := by
    match N, hN with
    | [a, b, c, d, e, f], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  rw [heights_eq] at hpush hpull hcount hstack
  have hH : ∀ h ∈ [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0,
      max (log2Ceil n3) 0, max (log2Ceil n4) 0, max (log2Ceil n5) 9], h ≤ 30 := by
    have b0 := log2Ceil_le (hNle n0 (by simp))
    have b1 := log2Ceil_le (hNle n1 (by simp))
    have b2 := log2Ceil_le (hNle n2 (by simp))
    have b3 := log2Ceil_le (hNle n3 (by simp))
    have b4 := log2Ceil_le (hNle n4 (by simp))
    have b5 := log2Ceil_le (hNle n5 (by simp))
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    omega
  have hsides : ∀ B ∈ L.push ++ L.pull, ∃ T ∈ tables, B.logRows ≤ 30 ∧ B.owner = T.opcode ∧
      B.coordinates ∈ T.flushes.push ++ T.flushes.pull := by
    intro B hB
    rw [hpush, hpull] at hB
    obtain ⟨T, hT, hh, ho, hc⟩ := mem_sides hB
    exact ⟨T, hT, hH _ hh, ho, hc⟩
  have hcounts : ∀ B ∈ L.count, ∃ T ∈ tables, B.logRows ∈ [max (log2Ceil n0) 0,
      max (log2Ceil n1) 0, max (log2Ceil n2) 0, max (log2Ceil n3) 0, max (log2Ceil n4) 0,
      max (log2Ceil n5) 9] ∧ B.owner = T.opcode ∧ B.coordinates.length = 1 := by
    intro B hB
    rw [hcount] at hB
    exact mem_count hB
  have hall : ∀ B ∈ L.push ++ L.pull ++ L.count, B.logRows ≤ 30 ∧ B.owner < tables.length := by
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨T, hT, hh, ho, -⟩ := hsides B hB
      exact ⟨hh, ho ▸ opcode_lt hT⟩
    · obtain ⟨T, hT, hh, ho, -⟩ := hcounts B hB
      exact ⟨hH _ hh, ho ▸ opcode_lt hT⟩
  have hpushLen : L.push.length ≤ 192 := by
    rw [hpush]
    have := side_length_le [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0,
      max (log2Ceil n3) 0, max (log2Ceil n4) 0, max (log2Ceil n5) 9] [n0, n1, n2, n3, n4, n5]
      (fun x ↦ x.1.flushes.push.map fun c ↦ ⟨x.2.1, x.2.2, c, x.1.opcode⟩)
      (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).1) 6
    exact this
  have hpullLen : L.pull.length ≤ 192 := by
    rw [hpull]
    have := side_length_le [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0,
      max (log2Ceil n3) 0, max (log2Ceil n4) 0, max (log2Ceil n5) 9] [n0, n1, n2, n3, n4, n5]
      (fun x ↦ x.1.flushes.pull.map fun c ↦ ⟨x.2.1, x.2.2, c, x.1.opcode⟩)
      (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).2.1) 6
    exact this
  have hcountLen : L.count.length ≤ 192 := by
    rw [hcount]
    have := side_length_le [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0,
      max (log2Ceil n3) 0, max (log2Ceil n4) 0, max (log2Ceil n5) 9] [n0, n1, n2, n3, n4, n5]
      (fun x ↦ x.1.countColumns.map fun l ↦ ⟨x.2.1, x.2.2, [Form.col l], x.1.opcode⟩)
      (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).2.2) 6
    exact this
  have hpushSum := side_sum_le L.push hpushLen fun B hB ↦
    (hall B (List.mem_append_left _ (List.mem_append_left _ hB))).1
  have hpullSum := side_sum_le L.pull hpullLen fun B hB ↦
    (hall B (List.mem_append_left _ (List.mem_append_right _ hB))).1
  have hcountSum := side_sum_le L.count hcountLen fun B hB ↦
    (hall B (List.mem_append_right _ hB)).1
  have hm : 2 ^ L.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hlm
  have hb : 2 ^ L.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hlb
  have hdepth : ∀ h ∈ [max (log2Ceil n0) 0, max (log2Ceil n1) 0, max (log2Ceil n2) 0,
      max (log2Ceil n3) 0, max (log2Ceil n4) 0, max (log2Ceil n5) 9],
      h ≤ (busLayout [0, L.logMemory, L.logBytecode] L.push).depth := by
    intro h hh
    rw [hpush]
    refine Bus.le_stackOffsets_depth _ _ (List.mem_append_right _ ?_)
    rw [push_sizes]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact {
    logMemory := by omega
    logBytecode := by omega
    logRows := fun B hB ↦ by have := (hall B hB).1; omega
    pushBlocks := by omega
    pullBlocks := by omega
    pushCube := by omega
    pullCube := by omega
    countCube := by omega
    depth := by rw [hstack, hpush]; exact depth_le _ _ _ _ _ _ _ _ _ _ _ _ _ _
    within := fun B hB ↦ by
      rcases List.mem_append.mp hB with hB | hB
      · rw [hpull] at hB
        obtain ⟨T, -, hh, -, -⟩ := mem_sides (List.mem_append_right _ hB)
        exact hdepth _ hh
      · obtain ⟨T, -, hh, -, -⟩ := hcounts B hB
        exact hdepth _ hh
    owner := fun B hB ↦ (hall B hB).2
    slots := fun B hB ↦ by
      obtain ⟨T, hT, -, -, hc⟩ := hsides B hB
      exact tuples_le T hT _ hc
    countSlots := fun B hB ↦ by
      obtain ⟨T, -, -, -, hc⟩ := hcounts B hB
      exact hc.le }

/-! ## `buildLayout`, by its checks -/

/-- The layout `buildLayout` returns where its checks pass, field by field. -/
def layoutOf (words : List K) (logMemory logLength : ℕ) (N : List ℕ) : Layout :=
  let H := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) N tableLogFloors
  let kappas := columnKappas logMemory (logLength - busBits) H
  ⟨logMemory, logLength - busBits, words, (busBlocks H N).1, (busBlocks H N).2.1,
    (busBlocks H N).2.2, (placementsOf kappas).1, (placementsOf kappas).2.1,
    (placementsOf kappas).2.2, H⟩

theorem buildLayout_none {words : List K} (logMemory : ℕ) (N : List ℕ)
    (h : log2Strict words.length = none) : buildLayout words logMemory N = none := by
  unfold buildLayout
  rw [h]

theorem buildLayout_ok {words : List K} {logMemory k : ℕ} {N : List ℕ}
    (h : log2Strict words.length = some k)
    (hc : busBits ≤ k ∧ minLogMem ≤ logMemory ∧ logMemory ≤ maxLogMem ∧
      N.all (· ≤ 2 ^ 30) = true ∧ k - busBits ≤ 30 ∧ N.length = tables.length) :
    buildLayout words logMemory N = some (layoutOf words logMemory k N) := by
  unfold buildLayout
  rw [h]
  simp only []
  split_ifs with hn
  · rfl
  · exact absurd hc hn

theorem buildLayout_err {words : List K} {logMemory k : ℕ} {N : List ℕ}
    (h : log2Strict words.length = some k)
    (hc : ¬ (busBits ≤ k ∧ minLogMem ≤ logMemory ∧ logMemory ≤ maxLogMem ∧
      N.all (· ≤ 2 ^ 30) = true ∧ k - busBits ≤ 30 ∧ N.length = tables.length)) :
    buildLayout words logMemory N = none := by
  unfold buildLayout
  rw [h]
  simp only []
  split_ifs with hn
  · exact absurd hn hc
  · rfl

end VerifierProofs.Layout
