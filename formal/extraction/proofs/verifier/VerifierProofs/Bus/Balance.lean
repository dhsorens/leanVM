import VerifierProofs.Bus.Gkr
import VerifierProofs.Bus.Side
import VerifierProofs.Bus.Clone

/-!
# The bus's balance: `verify_bus_balance` runs the statement's `verifyBusBalance`

`bus.rs`'s `verify_bus_balance` against `Statement/Verifier/Bus.lean`'s `verifyBusBalance`: the
slot weights and `β`, the GKR walk, the count root's check, the framework claims, the bytecode's
share and its sumcheck, and the three sides' leaf decompositions.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bus

/-! ## The statement's bus layout -/

theorem busLayout_depth (fr : List ℕ) (Bs : List BusBlock) :
    (busLayout fr Bs).depth = (stackOffsets (fr ++ Bs.map (·.logRows))).2 := rfl

/-- A side's layout has a framework placement per framework block. -/
theorem busLayout_framework_length (fr : List ℕ) (Bs : List BusBlock) :
    (busLayout fr Bs).framework.length = fr.length := by
  show ((List.zipWith _ (fr ++ Bs.map (·.logRows))
    (stackOffsets (fr ++ Bs.map (·.logRows))).1).take fr.length).length = _
  simp [stackOffsets_length]

/-- Every placement of a side's layout has one of the blocks' sizes. -/
theorem busLayout_mem (fr : List ℕ) (Bs : List BusBlock) (P : Placement)
    (hP : P ∈ (busLayout fr Bs).framework ++ (busLayout fr Bs).tables) :
    P.variableCount ∈ fr ++ Bs.map (·.logRows) := by
  have hP' : P ∈ List.zipWith (fun size offset ↦ ({ variableCount := size, index := offset } :
      Placement)) (fr ++ Bs.map (·.logRows)) (stackOffsets (fr ++ Bs.map (·.logRows))).1 := by
    rw [← List.take_append_drop fr.length (List.zipWith _ _ _)]
    exact hP
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP'
  simp

/-- The sizes of the Rust's blocks are the statement's. -/
theorem blocks_map {α : Type} (g : ℕ → α) {bs : List layout.BusBlock} {Bs : List BusBlock}
    (h : List.Forall₂ BlockRep bs Bs) :
    Bs.map (fun B ↦ g B.logRows) = bs.map (fun b ↦ g b.log_rows.val) := by
  induction h with
  | nil => rfl
  | cons hb _ ih => rw [List.map_cons, List.map_cons, ih, hb.logRows]

/-- The placements of a Rust layout standing for a statement's are shift amounts within a point
of `n ≤ 64` coordinates, when the blocks' sizes are. -/
theorem placed_of_layout (pl : bus.BusLayout) (fr : List ℕ) (Bs : List BusBlock)
    (hpl : toBusLayout pl = busLayout fr Bs) (n : ℕ) (hn : n ≤ 64)
    (hsz : ∀ s ∈ fr ++ Bs.map (·.logRows), s < 64 ∧ s ≤ n) :
    ∀ p ∈ pl.framework.val ++ pl.tables.val,
      p.variables.val < 64 ∧ p.variables.val ≤ n ∧ n - p.variables.val ≤ 64 := by
  intro p hp
  have hm : Multilinear.toPlacement p ∈
      (busLayout fr Bs).framework ++ (busLayout fr Bs).tables := by
    rw [← hpl]
    show _ ∈ pl.framework.val.map Multilinear.toPlacement ++
      pl.tables.val.map Multilinear.toPlacement
    rw [← List.map_append]
    exact List.mem_map_of_mem hp
  obtain ⟨h1, h2⟩ := hsz _ (busLayout_mem fr Bs _ hm)
  exact ⟨h1, h2, by omega⟩

/-! ## Small steps of the Rust -/

/-- `&v[..e]` within the vector. -/
theorem vec_index_to {T : Type} (v : Slice T) (e : Std.Usize) (h : e.val ≤ v.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
        (v : alloc.vec.Vec T) { «end» := e } = ok r ∧ r.val = v.val.take e.val := by
  obtain ⟨r, hr, hrv⟩ := Whir.slice_index_to v e h
  refine ⟨r, ?_, hrv⟩
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
  exact (bind_of_eq (Library.vec_deref v) _).trans hr

/-- `debug_assert!(a <= b)` where it holds. -/
theorem massert_le (a b : Std.Usize) (h : a.val ≤ b.val) : massert (a <= b) = ok () := by
  have h' : a ≤ b := by scalar_tac
  simp [massert, h']

theorem BUS_BITS_eq : layout.BUS_BITS = 4#usize := by
  unfold layout.BUS_BITS
  rfl

/-- `x - 1` on a positive `u64`. -/
theorem u64_pred (x : Std.U64) (h : 1 ≤ x.val) :
    ∃ z : Std.U64, x - 1#u64 = ok z ∧ z.val = x.val - 1 := by
  have : x - 1#u64 ⦃ z => z.val = x.val - 1 ⦄ := by step*
  exact WP.spec_imp_exists this

/-- `&mut *v`: the vector's slice, written back as it is. -/
theorem vec_deref_mut {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v = ok (v, fun s ↦ s) := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut alloc.vec.Vec.as_mut_slice
  exact (bind_of_eq (v := ((v : Slice T), fun s' : Slice T ↦ s')) rfl _).trans rfl

/-- `x != y` on extension-field elements. -/
theorem E.ne_spec (a b : field.E) :
    core.cmp.PartialEq.ne.default field.E.Insts.CoreCmpPartialEqE a b =
      ok (decide (decide (toE a = toE b) = false)) :=
  (bind_of_eq (E.eq_spec a b) _).trans rfl

theorem MEMORY_0_eq : layout.MEMORY_0 = 0#usize := by
  unfold layout.MEMORY_0
  rfl

theorem MEMORY_1_eq : layout.MEMORY_1 = 1#usize := by
  unfold layout.MEMORY_1
  rfl

theorem MEMORY_2_eq : layout.MEMORY_2 = 2#usize := by
  unfold layout.MEMORY_2
  rfl

theorem MEMORY_FINAL_COUNTERS_eq : layout.MEMORY_FINAL_COUNTERS = 3#usize := by
  unfold layout.MEMORY_FINAL_COUNTERS
  rfl

theorem BYTECODE_FINAL_COUNTERS_eq : layout.BYTECODE_FINAL_COUNTERS = 4#usize := by
  unfold layout.BYTECODE_FINAL_COUNTERS
  rfl

/-- The equality kernel of a point of `n` coordinates has `2^n` entries. -/
theorem eqKernel_length (point : List E) : (eqKernel point).length = 2 ^ point.length := by
  have hgen : ∀ (p out : List E),
      (p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).length =
        out.length * 2 ^ p.length := by
    intro p
    induction p with
    | nil => intro out; simp
    | cons r p ih =>
      intro out
      rw [List.foldl_cons, ih, List.length_append, List.length_map, List.length_map,
        List.length_cons, Nat.pow_succ]
      ring
  rw [eqKernel, hgen]
  simp

/-- A list of three entries is its three entries. -/
theorem list_three {α : Type} {l : List α} {a b c : α} (hl : l.length = 3)
    (h0 : l[0]? = some a) (h1 : l[1]? = some b) (h2 : l[2]? = some c) : l = [a, b, c] := by
  match l, hl with
  | [x, y, z], _ =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2
    rw [h0, h1, h2]

/-- What the bus needs of a side's Rust blocks, from the statement's they stand for. -/
theorem block_facts {bs : List layout.BusBlock} {Bs : List BusBlock}
    (h : List.Forall₂ BlockRep bs Bs) (n w count : ℕ)
    (hB : ∀ B ∈ Bs, B.logRows < 64 ∧ B.logRows ≤ n ∧ B.owner < count ∧
      B.coordinates.length ≤ w) :
    ∀ b ∈ bs, (b.log_rows.val < 64 ∧ b.log_rows.val ≤ n) ∧ b.owner.val < count ∧
      b.coordinates.val.length ≤ w := by
  induction h with
  | nil => intro b hb; cases hb
  | @cons b B bs Bs hbB _ ih =>
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · obtain ⟨h1, h2, h3, h4⟩ := hB B List.mem_cons_self
      rw [hbB.logRows] at h1 h2
      rw [hbB.owner] at h3
      rw [← hbB.coordinates.length_eq] at h4
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    · exact ih (fun B' hB' ↦ hB B' (List.mem_cons_of_mem _ hB')) b' hb'

/-- Rows as long as rows of three forms are rows of three forms. -/
theorem rows_three {fs gs : List (alloc.vec.Vec layout.Form)}
    (h : fs.map (·.length) = gs.map (·.length)) (hg : ∀ g ∈ gs, g.val.length = 3) :
    ∀ f ∈ fs, f.val.length = 3 := by
  intro f hf
  have hm : f.length ∈ gs.map (·.length) := h ▸ List.mem_map_of_mem (f := (·.length)) hf
  obtain ⟨g, hg', hgl⟩ := List.mem_map.mp hm
  exact (show f.val.length = g.val.length from hgl.symm).trans (hg g hg')

/-! ## The statement's program, a step at a time -/

/-- What the bus returns of what it sampled and read. -/
def busResult (L : Layout) (weights : List E) (beta : E) (g : E × List E × List E)
    (memory : List E) (memoryFinal bytecodeFinal : E) (b : E × List E × E) : BusResult :=
  let frameworkLogRows := [0, L.logMemory, L.logBytecode]
  let memoryLow := g.2.1.take L.logMemory
  let bytecodeLow := g.2.1.take L.logBytecode
  let fp := fingerprints weights memory memoryLow bytecodeLow b.1
  let side0 := accumulateSide (tables.map fun _ ↦ [{}, {}, {}]) 0 L.push
    (busLayout frameworkLogRows L.push) (fp (gpow 0) 1 1) weights beta g.2.1 (g.2.2.getD 0 0)
  let side1 := accumulateSide side0.1 1 L.pull (busLayout frameworkLogRows L.pull)
    (fp (gpow (2 ^ L.logBytecode - 1)) memoryFinal bytecodeFinal) weights beta g.2.1
    (g.2.2.getD 1 0)
  let side2 := accumulateSide side1.1 2 L.count (busLayout [] L.count) [] [1] 0 g.2.1
    (g.2.2.getD 2 0)
  ⟨(List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1, memory2]
      memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩,
      ⟨bytecodeFinalCounters, bytecodeLow, bytecodeFinal⟩],
    b.2.1, b.2.2, g.2.1, side2.1, [side0.2, side1.2, side2.2]⟩

theorem verifyBusBalance_eq (L : Layout) :
    verifyBusBalance L = (VerifierProgram.sampleChallenges (2 ^ busBits) >>= fun weights ↦
      VerifierProgram.sampleChallenge >>= fun beta ↦
      verifyGkrGrandProducts (busLayout [0, L.logMemory, L.logBytecode] L.push).depth >>= fun g ↦
      VerifierProgram.require (g.1 ≠ 0) >>= fun _ ↦
      VerifierProgram.readScalars 3 >>= fun memory ↦
      VerifierProgram.readScalar >>= fun memoryFinal ↦
      VerifierProgram.readScalar >>= fun bytecodeFinal ↦
      bytecodeShare weights (g.2.1.take L.logBytecode) >>= fun b ↦
      .ret (busResult L weights beta g memory memoryFinal bytecodeFinal b)) := rfl

theorem bytecodeShare_eq (weights bytecodeLow : List E) :
    bytecodeShare weights bytecodeLow = (VerifierProgram.readScalar >>= fun share ↦
      sumcheck share 3 (List.replicate busBits none) >>= fun p ↦
      VerifierProgram.readScalar >>= fun value ↦
      VerifierProgram.require (p.2 = dot (eqKernel p.1) weights * value) >>= fun _ ↦
      .ret (share, bytecodeLow ++ p.1, value)) := rfl

/-! ## `verify_bus_balance` -/

/-- A side's layout, for blocks standing for the statement's. -/
theorem layout_of_blocks (s : Slice Std.Usize) (fr : List ℕ) (hs : s.val.map (·.val) = fr)
    (bs : Slice layout.BusBlock) (Bs : List BusBlock) (hb : List.Forall₂ BlockRep bs.val Bs)
    (hlen : fr.length + Bs.length ≤ Usize.max) (hfr : ∀ x ∈ fr, x < 64)
    (hBs : ∀ B ∈ Bs, B.logRows < 64)
    (hsum : (fr.map (2 ^ ·)).sum + (Bs.map fun B ↦ 2 ^ B.logRows).sum < 2 ^ 64) :
    ∃ pl, bus.bus_layout s bs = ok pl ∧ toBusLayout pl = busLayout fr Bs := by
  have hsizes : (s.val ++ bs.val.map (·.log_rows)).map (·.val) = fr ++ Bs.map (·.logRows) := by
    rw [List.map_append, hs, List.map_map]
    exact congrArg _ (blocks_map (fun n ↦ n) hb).symm
  obtain ⟨pl, hpl, hplv⟩ := bus_layout_spec s bs (by
      have h1 : s.val.length = fr.length := by rw [← hs, List.length_map]
      have h2 := hb.length_eq
      simp only [Slice.length]
      omega) (by
      intro x hx
      have hm : x.val ∈ fr ++ Bs.map (·.logRows) := hsizes ▸ List.mem_map_of_mem (f := (·.val)) hx
      rcases List.mem_append.mp hm with h | h
      · exact hfr _ h
      · obtain ⟨B, hB, hBx⟩ := List.mem_map.mp h
        exact hBx ▸ hBs B hB) (by
      have : ((s.val ++ bs.val.map (·.log_rows)).map fun x ↦ 2 ^ x.val) =
          ((s.val ++ bs.val.map (·.log_rows)).map (·.val)).map (2 ^ ·) := by
        rw [List.map_map]; rfl
      rw [this, hsizes, List.map_append, List.sum_append, List.map_map]
      exact hsum)
  refine ⟨pl, hpl, ?_⟩
  rw [← hs]
  exact hplv Bs (blocks_map (fun n ↦ n) hb)

/-- `2^32 - 1` fits a `usize`. -/
theorem le_usize_max {n : ℕ} (h : n < 2 ^ 32) : n ≤ Usize.max := by
  scalar_tac

theorem verify_bus_balance_spec (ops : FormOps) (roots : List (Digest256 × Nat × Nat × Nat))
    (l : layout.Layout) (t : transcript.Transcript) (L : Layout) (hL : LayoutRep l L)
    (hfit : LayoutFits L) (h : Transcript.WF t) (hc : t.checked = true) :
    ∃ r t', bus.verify_bus_balance l t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      (∀ a, r = .Ok a → a.claims.length = 5 ∧
        a.point.length = (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
        a.totals.length = 3 ∧ ∀ f ∈ a.forms.val, f.length = 3) ∧
      AgreesRel BusResultRep roots r t' (runV (verifyBusBalance L) (toVState roots t)) := by
  have hfr64 : ∀ x ∈ [0, L.logMemory, L.logBytecode], x < 64 := by
    have := hfit.logMemory
    have := hfit.logBytecode
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  -- the three layouts
  obtain ⟨a, ha, hav⟩ := framework_log_rows_spec l.log_memory l.log_bytecode
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice a
  have hsfr : s.val.map (·.val) = [0, L.logMemory, L.logBytecode] := by
    rw [hsv, hav, hL.logMemory, hL.logBytecode]; rfl
  obtain ⟨pl, hpl, hplv⟩ := layout_of_blocks s _ hsfr l.push L.push hL.push
    (le_usize_max (by have := hfit.pushBlocks; simp only [List.length_cons, List.length_nil]; omega))
    hfr64 (fun B hB ↦ hfit.logRows B (by simp [hB]))
    (by simpa [Nat.add_assoc] using hfit.pushCube)
  obtain ⟨ql, hql, hqlv⟩ := layout_of_blocks s _ hsfr l.pull L.pull hL.pull
    (le_usize_max (by have := hfit.pullBlocks; simp only [List.length_cons, List.length_nil]; omega))
    hfr64 (fun B hB ↦ hfit.logRows B (by simp [hB]))
    (by simpa [Nat.add_assoc] using hfit.pullCube)
  obtain ⟨s3, hs3, hs3v⟩ := Keccak256Proofs.array_as_slice (Std.Array.empty Std.Usize)
  obtain ⟨cl, hcl, hclv⟩ := layout_of_blocks s3 [] (by rw [hs3v]; rfl) l.count L.count hL.count
    (by
      have h1 := hL.count.length_eq
      have h2 := l.count.property
      simp only [List.length_nil]
      omega)
    (by simp) (fun B hB ↦ hfit.logRows B (by simp [hB])) (by simpa using hfit.countCube)
  have hdepth : pl.depth.val = (busLayout [0, L.logMemory, L.logBytecode] L.push).depth :=
    congrArg BusLayout.depth hplv
  have hmass : massert (pl.depth <= l.stack_log) = ok () :=
    massert_le _ _ (by rw [hdepth, ← hL.stackLog]; exact hfit.depth)
  -- the weights, `β` and the GKR walk
  obtain ⟨i, hi, hiv⟩ := Library.usize_shl_one layout.BUS_BITS (by
    rw [BUS_BITS_eq]; exact le_usize_max (by decide))
  have hiv' : i.val = 2 ^ busBits := by rw [hiv, BUS_BITS_eq]; rfl
  obtain ⟨weights, t2, hweights, hwf2, hc2, -, hg2, hrun2⟩ := Transcript.samples_spec roots t i h
  rw [hiv'] at hrun2
  have hg2 : t2.sponge.ground = none := hg2 (by rw [hiv']; decide)
  obtain ⟨beta, t3, hbeta, hwf3, hc3, hg3, hrun3⟩ := Transcript.sample_spec roots t2 hwf2
  have hc3' : t3.checked = t.checked := hc3.trans hc2
  obtain ⟨r, t4, hr, hwf4, hc4, hg4, hshape, hagree⟩ :=
    verify_gkr_grand_products_spec roots t3 pl.depth hwf3 hg3 (hc3'.trans hc)
  rw [hdepth] at hagree
  have hc4' : t4.checked = t.checked := hc4.trans hc3'
  have hS3 := (congrArg (runV · (toVState roots t)) (verifyBusBalance_eq L)).trans
    ((Whir.runV_some_bind hrun2).trans (Whir.runV_some_bind hrun3))
  have hP3 : bus.verify_bus_balance l t = _ :=
    (bind_of_eq ha _).trans ((bind_of_eq hs _).trans
      ((bind_of_eq (Library.vec_deref l.push) _).trans ((bind_of_eq hpl _).trans
      ((bind_of_eq (Library.vec_deref l.pull) _).trans ((bind_of_eq hql _).trans
      ((bind_of_eq hs3 _).trans ((bind_of_eq (Library.vec_deref l.count) _).trans
      ((bind_of_eq hcl _).trans ((bind_of_eq hmass _).trans ((bind_of_eq hi _).trans
      ((bind_of_eq hweights _).trans ((bind_of_eq hbeta _).trans
      ((bind_of_eq hr _).trans rfl)))))))))))))
  cases r with
  | Err err =>
    refine ⟨.Err err, t4, ?_, hwf4, hc4', hg4, (fun _ ha ↦ nomatch ha), ?_⟩
    · exact hP3.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
    · exact hS3.trans (Whir.runV_none_bind hagree)
  | Ok val =>
    obtain ⟨count_root, point, tree_values⟩ := val
    obtain ⟨hpointl0, htreel0⟩ := hshape _ rfl
    have hpointl : point.val.length = (busLayout [0, L.logMemory, L.logBytecode] L.push).depth :=
      hpointl0.trans hdepth
    have htreel : tree_values.val.length = 3 := htreel0
    have hpointl' : point.val.length = (stackOffsets ([0, L.logMemory, L.logBytecode] ++
        L.push.map (·.logRows))).2 := hpointl
    have hrun4 : runV (verifyGkrGrandProducts
        (busLayout [0, L.logMemory, L.logBytecode] L.push).depth) (toVState roots t3) =
        some ((toE count_root, toEs point, toEs tree_values), toVState roots t4) := hagree
    have hS4 := hS3.trans (Whir.runV_some_bind hrun4)
    have hck4 : transcript.Transcript.impl.checked t4 = ok true :=
      (Transcript.checked_spec t4).trans (congrArg ok (hc4'.trans hc))
    obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
    have hP4 := hP3.trans ((bind_of_eq (Multilinear.branch_ok (count_root, point, tree_values)) _).trans
      ((bind_of_eq hck4 _).trans ((bind_of_eq hzero _).trans
      ((bind_of_eq (E.ne_spec count_root zero) _).trans rfl))))
    by_cases hz : toE count_root = 0
    · -- a zero count root
      refine ⟨.Err .BusCountZero, t4, ?_, hwf4, hc4', hg4, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP4.trans ((bind_of_eq (Multilinear.require_false _ _ (by
            rw [hzerov]; simp [hz])) _).trans
          ((bind_of_eq (Multilinear.branch_err _) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl)))
      · exact hS4.trans (Whir.runV_require_bind_neg (fun hne ↦ hne hz))
    have hP5 := hP4.trans ((bind_of_eq (Multilinear.require_true _ _ (by
        rw [hzerov]; simp [hz])) _).trans ((bind_of_eq (Multilinear.branch_ok ()) _).trans rfl))
    have hS5 := hS4.trans (Whir.runV_require_bind_pos
      (show (toE count_root, toEs point, toEs tree_values).1 ≠ 0 from hz))
    -- the framework's claims
    obtain ⟨memory_low, hml, hmlv⟩ := vec_index_to point l.log_memory (by
      show _ ≤ point.val.length
      rw [hpointl', ← hL.logMemory]
      exact le_stackOffsets_depth _ _ (by simp))
    obtain ⟨bytecode_low, hbl, hblv⟩ := vec_index_to point l.log_bytecode (by
      show _ ≤ point.val.length
      rw [hpointl', ← hL.logBytecode]
      exact le_stackOffsets_depth _ _ (by simp))
    have hmlE : memory_low.val.map toE = (toEs point).take L.logMemory := by
      rw [hmlv, List.map_take, hL.logMemory]; rfl
    have hblE : bytecode_low.val.map toE = (toEs point).take L.logBytecode := by
      rw [hblv, List.map_take, hL.logBytecode]; rfl
    obtain ⟨r2, t5, hr2, hwf5, hc5, hg5, hagree5⟩ :=
      Transcript.next_scalars_spec roots t4 3#usize hwf4 hg4
    have hc5' : t5.checked = t.checked := hc5.trans hc4'
    have hP6 := hP5.trans ((bind_of_eq hml _).trans ((bind_of_eq hbl _).trans
      ((bind_of_eq hr2 _).trans rfl)))
    rcases r2 with val1 | err
    swap
    · refine ⟨.Err err, t5, ?_, hwf5, hc5', hg5, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP6.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS5.trans (Whir.runV_none_bind hagree5)
    have hrun5 : runV (VerifierProgram.readScalars 3) (toVState roots t4) =
        some (toEs val1, toVState roots t5) := hagree5
    have hval1l : val1.val.length = 3 := by
      simpa [toEs] using Whir.runV_readScalars_length 3 hrun5
    have hS6 := hS5.trans (Whir.runV_some_bind hrun5)
    obtain ⟨r3, t6, hr3, hwf6, hc6, hg6, hagree6⟩ := Transcript.next_scalar_spec roots t5 hwf5 hg5
    have hc6' : t6.checked = t.checked := hc6.trans hc5'
    have hP7 := hP6.trans ((bind_of_eq (Multilinear.branch_ok val1) _).trans
      ((bind_of_eq hr3 _).trans rfl))
    rcases r3 with val2 | err
    swap
    · refine ⟨.Err err, t6, ?_, hwf6, hc6', hg6, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP7.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS6.trans (Whir.runV_none_bind hagree6)
    have hrun6 : runV VerifierProgram.readScalar (toVState roots t5) =
        some (toE val2, toVState roots t6) := hagree6
    have hS7 := hS6.trans (Whir.runV_some_bind hrun6)
    obtain ⟨r4, t7, hr4, hwf7, hc7, hg7, hagree7⟩ := Transcript.next_scalar_spec roots t6 hwf6 hg6
    have hc7' : t7.checked = t.checked := hc7.trans hc6'
    have hP8 := hP7.trans ((bind_of_eq (Multilinear.branch_ok val2) _).trans
      ((bind_of_eq hr4 _).trans rfl))
    rcases r4 with val3 | err
    swap
    · refine ⟨.Err err, t7, ?_, hwf7, hc7', hg7, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP8.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS7.trans (Whir.runV_none_bind hagree7)
    have hrun7 : runV VerifierProgram.readScalar (toVState roots t6) =
        some (toE val3, toVState roots t7) := hagree7
    have hS8 := (hS7.trans (Whir.runV_some_bind hrun7)).trans (runV_bind _ _ _)
    have hB0 := congrArg (runV · (toVState roots t7))
      (bytecodeShare_eq (toEs weights) ((toEs point).take L.logBytecode))
    obtain ⟨e1, he1, he1v⟩ := Library.vec_index val1 layout.MEMORY_0 (by
      rw [MEMORY_0_eq]; show 0 < val1.val.length; omega)
    obtain ⟨cc, hcc, hccv, -⟩ := column_claim_spec layout.MEMORY_0 memory_low e1
    obtain ⟨e2, he2, he2v⟩ := Library.vec_index val1 layout.MEMORY_1 (by
      rw [MEMORY_1_eq]; show 1 < val1.val.length; omega)
    obtain ⟨cc1, hcc1, hcc1v, -⟩ := column_claim_spec layout.MEMORY_1 memory_low e2
    obtain ⟨e3, he3, he3v⟩ := Library.vec_index val1 layout.MEMORY_2 (by
      rw [MEMORY_2_eq]; show 2 < val1.val.length; omega)
    obtain ⟨cc2, hcc2, hcc2v, -⟩ := column_claim_spec layout.MEMORY_2 memory_low e3
    obtain ⟨cc3, hcc3, hcc3v, -⟩ :=
      column_claim_spec layout.MEMORY_FINAL_COUNTERS memory_low val2
    obtain ⟨cc4, hcc4, hcc4v, -⟩ :=
      column_claim_spec layout.BYTECODE_FINAL_COUNTERS bytecode_low val3
    rw [MEMORY_0_eq] at he1v hccv
    rw [MEMORY_1_eq] at he2v hcc1v
    rw [MEMORY_2_eq] at he3v hcc2v
    rw [MEMORY_FINAL_COUNTERS_eq] at hcc3v
    rw [BYTECODE_FINAL_COUNTERS_eq] at hcc4v
    have hval1 : val1.val = [e1, e2, e3] := list_three hval1l he1v he2v he3v
    obtain ⟨mi, hmi, hmiv⟩ := Multilinear.index_mle_spec memory_low
    obtain ⟨bi, hbi, hbiv⟩ := Multilinear.index_mle_spec bytecode_low
    rw [hmlE] at hmiv
    rw [hblE] at hbiv
    obtain ⟨r5, t8, hr5, hwf8, hc8, hg8, hagree8⟩ := Transcript.next_scalar_spec roots t7 hwf7 hg7
    have hc8' : t8.checked = t.checked := hc8.trans hc7'
    have hP9 := hP8.trans ((bind_of_eq (Multilinear.branch_ok val3) _).trans
      ((bind_of_eq he1 _).trans ((bind_of_eq hcc _).trans ((bind_of_eq he2 _).trans
      ((bind_of_eq hcc1 _).trans ((bind_of_eq he3 _).trans ((bind_of_eq hcc2 _).trans
      ((bind_of_eq hcc3 _).trans ((bind_of_eq hcc4 _).trans
      ((bind_of_eq (v := Array.to_slice (Array.make 5#usize [cc, cc1, cc2, cc3, cc4])) rfl _).trans
      ((bind_of_eq (Whir.into_vec_ok _) _).trans ((bind_of_eq hmi _).trans
      ((bind_of_eq hbi _).trans ((bind_of_eq hr5 _).trans rfl))))))))))))))
    rcases r5 with val4 | err
    swap
    · refine ⟨.Err err, t8, ?_, hwf8, hc8', hg8, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP9.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS8.trans (congrArg (Option.bind · _) (hB0.trans (Whir.runV_none_bind hagree8)))
    have hrun8 : runV VerifierProgram.readScalar (toVState roots t7) =
        some (toE val4, toVState roots t8) := hagree8
    have hB1 := hB0.trans (Whir.runV_some_bind hrun8)
    -- the bytecode's share
    obtain ⟨arr, harr, harrv⟩ := Keccak256Proofs.array_repeat 4#usize
      (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) Whir.option_clone
      core.option.Option.None
    obtain ⟨s5, hs5, hs5v⟩ := Keccak256Proofs.array_as_slice arr
    obtain ⟨r6, t9, hr6, hwf9, hc9, hg9, hagree9⟩ := Transcript.sumcheck_spec roots t8 val4
      3#usize s5 hwf8 hg8 (by
        intro e he
        rw [hs5v, harrv] at he
        rw [List.eq_of_mem_replicate he]
        decide)
    have hnm : s5.val.map (Option.map toE) = List.replicate busBits none := by
      rw [hs5v, harrv]; rfl
    rw [hnm, show (3#usize).val = 3 from rfl] at hagree9
    have hc9' : t9.checked = t.checked := hc9.trans hc8'
    have hP10 := hP9.trans ((bind_of_eq (Multilinear.branch_ok val4) _).trans
      ((bind_of_eq harr _).trans ((bind_of_eq hs5 _).trans ((bind_of_eq hr6 _).trans rfl))))
    rcases r6 with val5 | err
    swap
    · refine ⟨.Err err, t9, ?_, hwf9, hc9', hg9, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP10.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS8.trans (congrArg (Option.bind · _) (hB1.trans (Whir.runV_none_bind hagree9)))
    obtain ⟨slot_point, claim⟩ := val5
    have hrun9 : runV (sumcheck (toE val4) 3 (List.replicate busBits none)) (toVState roots t8) =
        some ((toEs slot_point, toE claim), toVState roots t9) := hagree9
    have hspl : slot_point.val.length = 4 := by
      simpa [toEs, busBits] using Whir.runV_sumcheck_length 3 _ _ hrun9
    have hB2 := hB1.trans (Whir.runV_some_bind hrun9)
    obtain ⟨r7, t10, hr7, hwf10, hc10, hg10, hagree10⟩ :=
      Transcript.next_scalar_spec roots t9 hwf9 hg9
    have hc10' : t10.checked = t.checked := hc10.trans hc9'
    have hP11 := hP10.trans ((bind_of_eq (Multilinear.branch_ok (slot_point, claim)) _).trans
      ((bind_of_eq hr7 _).trans rfl))
    rcases r7 with val6 | err
    swap
    · refine ⟨.Err err, t10, ?_, hwf10, hc10', hg10, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP11.trans ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))
      · exact hS8.trans (congrArg (Option.bind · _) (hB2.trans (Whir.runV_none_bind hagree10)))
    have hrun10 : runV VerifierProgram.readScalar (toVState roots t9) =
        some (toE val6, toVState roots t10) := hagree10
    have hB3 := hB2.trans (Whir.runV_some_bind hrun10)
    obtain ⟨bp, hbp, hbpv⟩ := Library.to_vec field.E.Insts.CoreCloneClone E.clone_spec bytecode_low
    obtain ⟨bp1, hbp1, hbp1v⟩ := Library.extend_from_slice field.E.Insts.CoreCloneClone
      E.clone_spec bp slot_point (le_usize_max (by
        have h1 : bp.val.length ≤ l.log_bytecode.val := by
          rw [hbpv, hblv, List.length_take]; omega
        have h2 := hfit.logBytecode
        rw [hL.logBytecode] at h2
        show bp.val.length + slot_point.val.length < _
        omega))
    have hck10 : transcript.Transcript.impl.checked t10 = ok true :=
      (Transcript.checked_spec t10).trans (congrArg ok (hc10'.trans hc))
    obtain ⟨kern, hkern, hkernv⟩ := Multilinear.eq_kernel_spec slot_point (le_usize_max (by
      show 2 ^ slot_point.val.length < _
      rw [hspl]; decide))
    have hweightsl : weights.val.length = 16 := by
      simpa [toEs, busBits] using Whir.runV_sampleChallenges_length _ hrun2
    obtain ⟨e4, he4, he4v⟩ := Multilinear.dot_spec kern weights (by
      have := congrArg List.length hkernv
      rw [List.length_map, eqKernel_length, List.length_map, hspl] at this
      show kern.val.length = weights.val.length
      omega)
    obtain ⟨e5, he5, he5v⟩ := E.mul_spec e4 val6
    have he5v' : toE e5 = dot (eqKernel (toEs slot_point)) (toEs weights) * toE val6 := by
      rw [he5v, he4v, hkernv]; rfl
    have hP12 := hP11.trans ((bind_of_eq (Multilinear.branch_ok val6) _).trans
      ((bind_of_eq hbp _).trans ((bind_of_eq (Library.vec_deref slot_point) _).trans
      ((bind_of_eq hbp1 _).trans ((bind_of_eq hck10 _).trans ((bind_of_eq hkern _).trans
      ((bind_of_eq (Library.vec_deref kern) _).trans
      ((bind_of_eq (Library.vec_deref weights) _).trans ((bind_of_eq he4 _).trans
      ((bind_of_eq he5 _).trans ((bind_of_eq (E.eq_spec claim e5) _).trans rfl)))))))))))
    by_cases heq : toE claim = toE e5
    swap
    · refine ⟨.Err .BytecodeShare, t10, ?_, hwf10, hc10', hg10, (fun _ ha ↦ nomatch ha), ?_⟩
      · exact hP12.trans ((bind_of_eq (Multilinear.require_false _ _ (decide_eq_false heq)) _).trans
          ((bind_of_eq (Multilinear.branch_err _) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl)))
      · exact hS8.trans (congrArg (Option.bind · _) (hB3.trans
          (Whir.runV_require_bind_neg (fun hq ↦ heq (hq.trans he5v'.symm)))))
    have hP13 := hP12.trans ((bind_of_eq (Multilinear.require_true _ _ (decide_eq_true heq)) _).trans
      ((bind_of_eq (Multilinear.branch_ok ()) _).trans rfl))
    have hB4 := hB3.trans (Whir.runV_require_bind_pos (heq.trans he5v'))
    -- the framework's fingerprints
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.u64_shl_one l.log_bytecode (by
      rw [← hL.logBytecode]; exact hfit.logBytecode)
    obtain ⟨i2, hi2, hi2v⟩ := u64_pred i1 (by rw [hi1v]; exact Nat.one_le_two_pow)
    obtain ⟨final_pc, hfpc, hfpcv⟩ := gpow_spec i2
    rw [hi2v, hi1v, ← hL.logBytecode] at hfpcv
    obtain ⟨e6, he6, he6v⟩ := gpow_spec 0#u64
    obtain ⟨one, hone, honev⟩ := E.ONE_spec
    have hw6 : 6 ≤ weights.length := by show 6 ≤ weights.val.length; omega
    obtain ⟨pushfw, hpushfw, hpushfwv⟩ := framework_fingerprints_spec weights e6 mi one val1 bi
      one val4 _ _ hw6 hval1l hmiv hbiv
    obtain ⟨pullfw, hpullfw, hpullfwv⟩ := framework_fingerprints_spec weights final_pc mi val2
      val1 bi val3 val4 _ _ hw6 hval1l hmiv hbiv
    rw [he6v, honev] at hpushfwv
    rw [hfpcv] at hpullfwv
    replace hpushfwv : pushfw.val.map toE = _ := hpushfwv
    replace hpullfwv : pullfw.val.map toE = _ := hpullfwv
    have hpushfwl : pushfw.val.length = 3 := by
      simpa [toEs, fingerprints] using congrArg List.length hpushfwv
    have hpullfwl : pullfw.val.length = 3 := by
      simpa [toEs, fingerprints] using congrArg List.length hpullfwv
    -- the three sides
    have htl : l.tables.val.length = tables.length := hL.tables.length_eq
    obtain ⟨f0, row, forms, hf0, hrow, hforms, hformsrep, hformsl⟩ :=
      initial_forms_spec ops (Slice.len l.tables) (by simpa using htl)
    have hD64 : point.val.length ≤ 64 := by
      rw [hpointl']
      exact stackOffsets_depth_le _ (by
        simpa [Nat.add_assoc, Function.comp_def] using hfit.pushCube)
    have hfrD : ∀ x ∈ [0, L.logMemory, L.logBytecode], x < 64 ∧ x ≤ point.val.length := by
      intro x hx
      rw [hpointl']
      exact ⟨hfr64 x hx, le_stackOffsets_depth _ _ (List.mem_append_left _ hx)⟩
    have hpushD : ∀ B ∈ L.push, B.logRows < 64 ∧ B.logRows ≤ point.val.length := by
      intro B hB
      rw [hpointl']
      exact ⟨hfit.logRows B (by simp [hB]), le_stackOffsets_depth _ _
        (List.mem_append_right _ (List.mem_map_of_mem (f := (·.logRows)) hB))⟩
    have hpullD : ∀ B ∈ L.pull, B.logRows < 64 ∧ B.logRows ≤ point.val.length := by
      intro B hB
      rw [hpointl]
      exact ⟨hfit.logRows B (by simp [hB]), hfit.within B (by simp [hB])⟩
    have hcountD : ∀ B ∈ L.count, B.logRows < 64 ∧ B.logRows ≤ point.val.length := by
      intro B hB
      rw [hpointl]
      exact ⟨hfit.logRows B (by simp [hB]), hfit.within B (by simp [hB])⟩
    have hsz : ∀ (fr : List ℕ) (Bs : List BusBlock),
        (∀ x ∈ fr, x < 64 ∧ x ≤ point.val.length) →
        (∀ B ∈ Bs, B.logRows < 64 ∧ B.logRows ≤ point.val.length) →
        ∀ x ∈ fr ++ Bs.map (·.logRows), x < 64 ∧ x ≤ point.val.length := by
      intro fr Bs h1 h2 x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · obtain ⟨B, hB, hBx⟩ := List.mem_map.mp hx
        exact hBx ▸ h2 B hB
    have hframework : ∀ (pl : bus.BusLayout) (fr : List ℕ) (Bs : List BusBlock),
        toBusLayout pl = busLayout fr Bs → pl.framework.val.length = fr.length := by
      intro pl fr Bs hpl
      rw [← busLayout_framework_length fr Bs, ← hpl]
      exact (List.length_map _).symm
    obtain ⟨e8, he8, he8v⟩ := Library.vec_index tree_values 0#usize (by
      show 0 < tree_values.val.length; omega)
    obtain ⟨e9, he9, he9v⟩ := Library.vec_index tree_values 1#usize (by
      show 1 < tree_values.val.length; omega)
    obtain ⟨e10, he10, he10v⟩ := Library.vec_index tree_values 2#usize (by
      show 2 < tree_values.val.length; omega)
    have hT0 : toE e8 = (toEs tree_values).getD 0 0 := by
      have hv : tree_values.val[0]? = some e8 := he8v
      rw [toEs, List.getD_eq_getElem?_getD, List.getElem?_map, hv]
      rfl
    have hT1 : toE e9 = (toEs tree_values).getD 1 0 := by
      have hv : tree_values.val[1]? = some e9 := he9v
      rw [toEs, List.getD_eq_getElem?_getD, List.getElem?_map, hv]
      rfl
    have hT2 : toE e10 = (toEs tree_values).getD 2 0 := by
      have hv : tree_values.val[2]? = some e10 := he10v
      rw [toEs, List.getD_eq_getElem?_getD, List.getElem?_map, hv]
      rfl
    -- the push side
    have hfacts0 := block_facts hL.push point.val.length 16 l.tables.val.length (fun B hB ↦
      ⟨(hpushD B hB).1, (hpushD B hB).2, htl ▸ hfit.owner B (by simp [hB]),
        hfit.slots B (by simp [hB])⟩)
    obtain ⟨tot0, forms1, hside0, hforms1, htot0, hlens1⟩ := side_total_spec ops 0#usize l.push
      pl pushfw weights beta point l.tables e8 forms L.push _ hL.push hL.tables hformsrep
      (fun f hf ↦ by show 0 < f.val.length; rw [hformsl f hf]; decide)
      (placed_of_layout pl _ _ hplv _ hD64 (hsz _ _ hfrD hpushD))
      ((hframework pl _ _ hplv).trans hpushfwl.symm)
      (fun b hb ↦ (hfacts0 b hb).1) (fun b hb ↦ (hfacts0 b hb).2.1)
      (fun b hb ↦ by
        show b.coordinates.val.length ≤ weights.val.length
        rw [hweightsl]; exact (hfacts0 b hb).2.2)
    rw [hplv, hpushfwv, hT0] at hforms1 htot0
    have hformsl1 := rows_three hlens1 hformsl
    -- the pull side
    have hfacts1 := block_facts hL.pull point.val.length 16 l.tables.val.length (fun B hB ↦
      ⟨(hpullD B hB).1, (hpullD B hB).2, htl ▸ hfit.owner B (by simp [hB]),
        hfit.slots B (by simp [hB])⟩)
    obtain ⟨tot1, forms2, hside1, hforms2, htot1, hlens2⟩ := side_total_spec ops 1#usize l.pull
      ql pullfw weights beta point l.tables e9 forms1 L.pull _ hL.pull hL.tables hforms1
      (fun f hf ↦ by show 1 < f.val.length; rw [hformsl1 f hf]; decide)
      (placed_of_layout ql _ _ hqlv _ hD64 (hsz _ _ hfrD hpullD))
      ((hframework ql _ _ hqlv).trans hpullfwl.symm)
      (fun b hb ↦ (hfacts1 b hb).1) (fun b hb ↦ (hfacts1 b hb).2.1)
      (fun b hb ↦ by
        show b.coordinates.val.length ≤ weights.val.length
        rw [hweightsl]; exact (hfacts1 b hb).2.2)
    rw [hqlv, hpullfwv, hT1] at hforms2 htot1
    have hformsl2 := rows_three hlens2 hformsl1
    -- the count side
    obtain ⟨s18, hs18, hs18v⟩ := Keccak256Proofs.array_as_slice (Std.Array.empty field.E)
    obtain ⟨s19, hs19, hs19v⟩ := array_lit_slice (N := 1#usize) [one] rfl
    have hs18E : s18.val.map toE = [] := by rw [hs18v]; rfl
    have hs19E : s19.val.map toE = [1] := by rw [hs19v, List.map_cons, honev]; rfl
    have hfacts2 := block_facts hL.count point.val.length 1 l.tables.val.length (fun B hB ↦
      ⟨(hcountD B hB).1, (hcountD B hB).2, htl ▸ hfit.owner B (by simp [hB]),
        hfit.countSlots B hB⟩)
    obtain ⟨tot2, forms3, hside2, hforms3, htot2, hlens3⟩ := side_total_spec ops 2#usize l.count
      cl s18 s19 zero point l.tables e10 forms2 L.count _ hL.count hL.tables hforms2
      (fun f hf ↦ by show 2 < f.val.length; rw [hformsl2 f hf]; decide)
      (placed_of_layout cl _ _ hclv _ hD64 (hsz _ _ (by simp) hcountD))
      ((hframework cl _ _ hclv).trans (by show 0 = s18.val.length; rw [hs18v]; rfl))
      (fun b hb ↦ (hfacts2 b hb).1) (fun b hb ↦ (hfacts2 b hb).2.1)
      (fun b hb ↦ by
        show b.coordinates.val.length ≤ s19.val.length
        rw [hs19v]; exact (hfacts2 b hb).2.2)
    rw [hclv, hs18E, hs19E, hzerov, hT2] at hforms3 htot2
    have hformsl3 := rows_three hlens3 hformsl2
    refine ⟨_, t10, hP13.trans ((bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans
      ((bind_of_eq hfpc _).trans ((bind_of_eq he6 _).trans
      ((bind_of_eq (Library.vec_deref val1) _).trans ((bind_of_eq hone _).trans
      ((bind_of_eq hpushfw _).trans ((bind_of_eq hpullfw _).trans ((bind_of_eq hf0 _).trans
      ((bind_of_eq hrow _).trans ((bind_of_eq (Library.vec_len l.tables) _).trans
      ((bind_of_eq hforms _).trans ((bind_of_eq (Library.vec_deref pushfw) _).trans
      ((bind_of_eq (Library.vec_deref point) _).trans
      ((bind_of_eq (Library.vec_deref l.tables) _).trans ((bind_of_eq he8 _).trans
      ((bind_of_eq (vec_deref_mut forms) _).trans ((bind_of_eq hside0 _).trans
      ((bind_of_eq (Library.vec_deref pullfw) _).trans ((bind_of_eq he9 _).trans
      ((bind_of_eq (vec_deref_mut forms1) _).trans ((bind_of_eq hside1 _).trans ((bind_of_eq hs18 _).trans
      ((bind_of_eq hs19 _).trans ((bind_of_eq he10 _).trans ((bind_of_eq (vec_deref_mut forms2) _).trans
      ((bind_of_eq hside2 _).trans
      ((bind_of_eq (v := Array.to_slice (Array.make 3#usize [tot0, tot1, tot2])) rfl _).trans
      ((bind_of_eq (Whir.into_vec_ok _) _).trans rfl))))))))))))))))))))))))))))),
      hwf10, hc10', hg10, ?_, ?_⟩
    · intro a ha
      cases ha
      exact ⟨rfl, hpointl, rfl, hformsl3⟩
    · refine ⟨busResult L (toEs weights) (toE beta) (toE count_root, toEs point, toEs tree_values)
        (toEs val1) (toE val2) (toE val3)
        (toE val4, (toEs point).take L.logBytecode ++ toEs slot_point, toE val6),
        hS8.trans (congrArg (Option.bind · _) hB4), ?_, ?_, rfl, rfl, ?_, ?_⟩
      · show _ = [cc, cc1, cc2, cc3, cc4].map toColumnClaim
        simp only [List.map_cons, List.map_nil, hccv, hcc1v, hcc2v, hcc3v, hcc4v, hmlE, hblE]
        simp only [busResult, toEs, hval1]
        rfl
      · show _ = bp1.val.map toE
        rw [hbp1v, hbpv, List.map_append, hblE]
        rfl
      · exact hforms3
      · show _ = [toE tot0, toE tot1, toE tot2]
        rw [htot0, htot1, htot2]
        rfl

end VerifierProofs.Bus
