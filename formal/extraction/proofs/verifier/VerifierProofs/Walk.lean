import VerifierProofs.Walk.Steps

/-!
# `walk`: the verifier's steps

`walk` (`crates/verifier/src/lib.rs`) with `checked = true`, which is `verify_execution`, against
the statement's `verifyExecution` and `runProof` (`formal/Statement/Verifier/Lib.lean`,
`Transcript.lean`): `walk_spec`. The proof follows `walk`'s eight numbered steps, each against the
statement's step of the same number, and rejects with the statement wherever the Rust returns an
error.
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

/-- **`walk`, checked, is the statement's `verifyExecution`, then `runProof`'s check that the proof
is consumed.** For a well-formed `Bytecode` it returns on every public input and proof, and
returns `Ok` exactly when the statement's run from the seed state returns with every byte read.

Each step is its layer's theorem, and each side condition of those is discharged here: the
announced sizes' ranges from `walk`'s own checks and `build_layout`'s, the claims' columns and
points from the bus's and the table sumcheck's shapes (`claims_shape`), the opening's root from
the one commitment read. -/
theorem walk_spec (b : bytecode.Bytecode) (hb : Bytecode.WF b) (pi : Array Std.U8 32#usize)
    (proof : Slice Std.U8) :
    ∃ r, walk b pi proof true = ok r ∧
      ((∃ summary, r = .Ok summary) ↔
        Accepts (runV (verifyExecution computedBytecodeValue (wordsOf b) (toDigest pi))
          ⟨⟨keccakF1600 (seedInput (fiatShamirIv (wordsOf b)) (toDigest pi)), [], none⟩,
            bytes proof.val, [], {}⟩)) := by
  -- the transcript starts at the statement's seed state
  obtain ⟨t1, ht1, hwf1, hc1, hs1⟩ := Transcript.new_spec proof b.fiat_shamir_iv pi true
  rw [hb.iv] at hs1
  rw [← hs1]
  have hg1 : t1.sponge.ground = none := by
    rw [← toVState_ground [], hs1]
  -- 1] the announced sizes: every value a word, the rate, the layout and the stack in range
  obtain ⟨n8, hn8, hn8v⟩ := Multilinear.usize_add 2#usize layout.N_TABLES (by
    rw [Layout.N_TABLES_eq]; scalar_tac)
  obtain ⟨r1, t2, hr1, hwf2, hc2, hg2, hag1⟩ := Transcript.next_scalars_spec [] t1 n8 hwf1 hg1
  have hn8' : n8.val = 2 + tables.length := by rw [hn8v, Layout.N_TABLES_eq]; rfl
  rw [hn8'] at hag1
  have hstmt : verifyExecution computedBytecodeValue (wordsOf b) (toDigest pi) =
      (readAnnouncedSizes (wordsOf b) >>= fun x ↦
        verifyRest (toDigest pi) x.1 x.2) := rfl
  unfold walk
  rust_steps [ht1, hn8, hr1]
  rcases r1 with val | e
  swap
  · rust_err e
    rw [hstmt, Whir.runV_none_bind (by
      unfold readAnnouncedSizes; exact Whir.runV_none_bind hag1)]
  have hag1' : runV (VerifierProgram.readScalars (2 + tables.length)) (toVState [] t1) =
      some (toEs val, toVState [] t2) := hag1
  have hval8 : val.val.length = 8 := by
    have := Whir.runV_readScalars_length _ hag1'
    rw [show tables.length = 6 from rfl] at this
    simpa [toEs] using this
  have hsizes := runV_readAnnouncedSizes (wordsOf b) hag1'
  rust_steps [Multilinear.branch_ok val, Library.vec_deref val, high_limbs_are_zero_spec val]
  have hwords : (toEs val).all (fun value ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) =
      decide (∀ e ∈ val.val, IsWord e) := by
    rw [Bool.eq_iff_iff]
    simp [toEs, isWord_iff]
  rw [hwords] at hsizes
  by_cases hw : ∀ e ∈ val.val, IsWord e
  swap
  · rust_steps [Multilinear.require_false _ VerifierError.AnnouncedHighLimb (decide_eq_false hw)]
    rust_err VerifierError.AnnouncedHighLimb
    rw [hstmt, Whir.runV_none_bind (by rw [hsizes, ite_eq_right (by simpa using hw)])]
  rw [ite_eq_left (decide_eq_true hw)] at hsizes
  obtain ⟨e0, he0, he0v⟩ := Library.vec_index val 0#usize (by
    show 0 < val.val.length; omega)
  obtain ⟨n7, hn7, hn7v⟩ := Multilinear.usize_add 1#usize layout.N_TABLES (by
    rw [Layout.N_TABLES_eq]; scalar_tac)
  have hn7' : n7.val = 7 := by rw [hn7v, Layout.N_TABLES_eq]; rfl
  obtain ⟨s1, hs1', hs1v⟩ := vec_index_range val 1#usize n7 (by scalar_tac) (by
    show n7.val ≤ val.val.length; omega)
  obtain ⟨rows, hrows, hrowsv⟩ := low_limbs_spec s1
  obtain ⟨e1, he1, he1v⟩ := Library.vec_index val n7 (by
    show n7.val < val.val.length; omega)
  obtain ⟨i2, hi2, hi2v⟩ := usize_as_u64 whir.MIN_LOG_INV_RATE
  obtain ⟨i3, hi3, hi3v⟩ := usize_as_u64 whir.MAX_LOG_INV_RATE
  rw [MIN_LOG_INV_RATE_eq] at hi2v
  rw [MAX_LOG_INV_RATE_eq] at hi3v
  rust_steps [Multilinear.require_true _ VerifierError.AnnouncedHighLimb (decide_eq_true hw),
    Multilinear.branch_ok (), he0, hn7, hs1', hrows, he1, hi2, hi3, range_inclusive_new i2 i3,
    range_inclusive_contains_u64 i2 i3 e1.c0]
  have hlast : (toEs val).getLastD 0 = toE e1 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [toEs, hval8, ← hn7', he1v]
  have hhead : (toEs val).headD 0 = toE e0 := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    have : val.val[0]? = some e0 := he0v
    simp [toEs, this]
  have hrowsS : (((toEs val).drop 1).take tables.length).map (fun value ↦
      kToNat (value.limb 0)) = rows.val.map (·.val) := by
    rw [hrowsv, hs1v, hn7', show tables.length = 6 from rfl]
    simp only [toEs, List.slice, List.map_take, List.map_drop, List.map_map]
    rfl
  have hrows6 : rows.length = tables.length := by
    show rows.val.length = _
    rw [hrowsv, hs1v, hn7']
    simp [List.slice, hval8]
    rfl
  rw [hlast, hhead, hrowsS, kToNat_limb0, kToNat_limb0] at hsizes
  by_cases hrate : 1 ≤ e1.c0.val ∧ e1.c0.val ≤ 4
  swap
  · rust_steps [Multilinear.require_false _ VerifierError.PcsInverseRate (decide_eq_false (by
      rw [hi2v, hi3v]; exact hrate))]
    rust_err VerifierError.PcsInverseRate
    rw [hstmt, Whir.runV_none_bind (by rw [hsizes, ite_eq_right hrate])]
  rw [ite_eq_left hrate] at hsizes
  obtain ⟨r3, hr3, hr3m⟩ := Layout.build_layout_spec b (wordsOf b) e0.c0 rows
    (wordsOf_length b).symm hrows6
  rust_steps [Multilinear.require_true _ VerifierError.PcsInverseRate (decide_eq_true (by
      rw [hi2v, hi3v]; exact hrate)), Multilinear.branch_ok (), Library.vec_deref rows, hr3]
  rcases hL : buildLayout (wordsOf b) e0.c0.val (rows.val.map (·.val)) with _ | L
  · rw [hL] at hr3m hsizes
    obtain ⟨e, rfl⟩ := hr3m
    rust_err e
    rw [hstmt, Whir.runV_none_bind hsizes]
  rw [hL] at hr3m hsizes
  obtain ⟨l, rfl, hlb, hfull, hfits⟩ := hr3m
  simp only at hsizes
  rust_steps [Multilinear.branch_ok l,
    range_inclusive_new layout.MIN_STACKED_LOG layout.MAX_STACKED_LOG,
    range_inclusive_contains_usize layout.MIN_STACKED_LOG layout.MAX_STACKED_LOG l.stack_log]
  have hstackLog : L.stackLog = l.stack_log.val := hfull.stackLog
  rw [Layout.MIN_STACKED_LOG_eq, MAX_STACKED_LOG_eq]
  by_cases hstack : Whir.minLogStack ≤ L.stackLog ∧ L.stackLog ≤ Whir.maxLogStack
  swap
  · rust_steps [Multilinear.require_false _ VerifierError.CommittedSize (decide_eq_false (by
      rw [← hstackLog]; exact hstack))]
    rust_err VerifierError.CommittedSize
    rw [hstmt, Whir.runV_none_bind (by rw [hsizes, ite_eq_right hstack])]
  rw [ite_eq_left hstack] at hsizes
  rw [hstmt, Whir.runV_some_bind hsizes]
  -- 2] the stack's root, and its out-of-domain sample
  have hverifyRest : verifyRest (toDigest pi) L e1.c0.val =
      (commitStack L.stackLog e1.c0.val L.stackLanes >>= fun _ ↦
        readOod L.stackLog >>= fun ood ↦ verifyBusBalance L >>= fun bus ↦
        afterBus (toDigest pi) L e1.c0.val ood bus) := rfl
  rw [hverifyRest]
  have hshape := buildLayout_shape hL
  obtain ⟨queries, rest, hladder⟩ := ladder_cons hstack hrate
  obtain ⟨r5, t3, hr5, hwf3, hc3, hg3, hres5⟩ := Transcript.next_digest_spec [] t2
    (levelHeight L.stackLog ⟨6, e1.c0.val, queries⟩) (2 ^ 6) L.stackLanes hwf2 hg2
  rw [← runV_commitStack hladder] at hres5
  rust_steps [Multilinear.require_true _ VerifierError.CommittedSize (decide_eq_true (by
      rw [← hstackLog]; exact hstack)), Multilinear.branch_ok (), hr5]
  rcases r5 with root | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hres5
  simp only [List.nil_append] at hres5
  rw [Whir.runV_some_bind hres5]
  generalize hroots : [(toDigest root, levelHeight L.stackLog ⟨6, e1.c0.val, queries⟩, 2 ^ 6,
    L.stackLanes)] = roots
  obtain ⟨r6, t4, hr6, hwf4, hc4, hg4, hfit6, hag6⟩ :=
    read_ood_spec roots t3 l.stack_log hwf3 hg3
  rw [← hstackLog] at hag6
  rust_steps [Multilinear.branch_ok root, hr6]
  rcases r6 with ood | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hag6
  have hag6' : runV (readOod L.stackLog) (toVState roots t3) =
      some (toStackClaim ood, toVState roots t4) := hag6
  rw [Whir.runV_some_bind hag6']
  -- 3] the bus
  have hchecked4 : t4.checked = true := by rw [hc4, hc3, hc2, hc1]
  obtain ⟨r7, t5, hr7, hwf5, hc5, hg5, hlen7, hag7⟩ := Bus.verify_bus_balance_spec
    Layout.formOps roots l t4 L hfull.toLayoutRep hfits hwf4 hchecked4
  rust_steps [Multilinear.branch_ok ood, hr7]
  rcases r7 with busR | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hag7
  obtain ⟨R, hrun7, hR⟩ := hag7
  rw [Whir.runV_some_bind hrun7]
  obtain ⟨hclaims5, hpointLen, htotals3, hforms3⟩ := hlen7 busR rfl
  -- 4] the table sumcheck, and the tables' column claims
  have hbus : afterBus (toDigest pi) L e1.c0.val (toStackClaim ood) R =
      (tablePhase L R >>= fun evaluations ↦
        afterTables (toDigest pi) L e1.c0.val (toStackClaim ood) R evaluations) := rfl
  rw [hbus]
  have hnc : (tables.map Table.nConstraints).sum + nTrees < 2 ^ 32 := by decide
  obtain ⟨nc, hnc', hncv⟩ := Bus.xi_form_base_spec l.tables tables hfull.tables
    (Bus.le_usize_max (by omega))
  obtain ⟨np, hnp', hnpv⟩ := Bus.n_xi_powers_spec l.tables tables hfull.tables
    (Bus.le_usize_max hnc)
  obtain ⟨xi, t6, hxi, hwf6, hc6, hg6, hrun8⟩ := Transcript.sample_spec roots t5 hwf5
  obtain ⟨xp, hxp, hxpv⟩ := powers_spec xi np
  have hxpl : xp.length = np.val := by
    have := congrArg List.length hxpv
    simpa [powers, powersFrom_length] using this
  obtain ⟨cp, fp, hsplit, hcp, hfp⟩ := RingSwitch.split_at (xp : Slice field.E) nc (by
    rw [hxpl, hnpv, hncv]; omega)
  have hfpl : fp.length = 3 := by
    show fp.val.length = 3
    rw [hfp, List.length_drop]
    have : xp.val.length = np.val := hxpl
    rw [this, hnpv, hncv]
    exact Nat.add_sub_cancel_left ..
  obtain ⟨target, htarget, htargetv⟩ := Multilinear.dot_spec fp busR.totals (by
    rw [hfpl]; exact htotals3.symm)
  have hchecked6 : t6.checked = true := by rw [hc6, hc5, hchecked4]
  obtain ⟨r8, t7, hr8, hwf7, hc7, hg7, hag8⟩ := Bus.table_sumcheck_spec roots l.tables
    l.table_log_heights busR.forms cp fp busR.point target t6 R.forms hwf6 hg6 hchecked6
    hfull.tables hR.forms (by
      have h1 := congrArg List.length hfull.tableLogHeights
      have h2 := hfull.tables.length_eq
      rw [List.length_map, hshape.heights] at h1
      show l.table_log_heights.val.length = l.tables.val.length
      omega)
    (fun f hf ↦ by rw [hfpl]; exact hforms3 f hf)
    (by
      show _ ≤ cp.val.length
      rw [hcp, List.length_take]
      have : xp.val.length = np.val := hxpl
      omega)
    (fun x hx ↦ by
      rw [hpointLen]
      exact hshape.depthHeights x.val (by
        rw [hfull.tableLogHeights]; exact List.mem_map_of_mem hx))
  rust_steps [Multilinear.branch_ok busR, Library.vec_deref l.tables, hnc', hnp', hxi, hxp,
    Library.vec_deref xp, hsplit, Library.vec_deref busR.totals, htarget,
    Library.vec_deref l.table_log_heights, Library.vec_deref busR.forms,
    Library.vec_deref busR.point, hr8]
  have hrunTable : runV (tablePhase L R) (toVState roots t5) =
      runV (tableSumcheck (l.table_log_heights.val.map (·.val)) R.forms
        (cp.val.map toE) (fp.val.map toE) (busR.point.val.map toE) (toE target))
        (toVState roots t6) := by
    rw [show tablePhase L R = VerifierProgram.sampleChallenge >>= fun xi ↦
        tableSumcheck L.tableLogHeights R.forms
          ((powers xi ((tables.map Table.nConstraints).sum + nTrees)).take
            (tables.map Table.nConstraints).sum)
          ((powers xi ((tables.map Table.nConstraints).sum + nTrees)).drop
            (tables.map Table.nConstraints).sum) R.point
          (dot ((powers xi ((tables.map Table.nConstraints).sum + nTrees)).drop
            (tables.map Table.nConstraints).sum) R.totals) from rfl,
      Whir.runV_some_bind hrun8, htargetv, hcp, hfp, List.map_take, List.map_drop, hxpv,
      hnpv, hncv, hR.point, hR.totals, hfull.tableLogHeights]
    rfl
  rw [← hrunTable] at hag8
  rcases r8 with rows8 | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hag8
  have hag8' : runV (tablePhase L R) (toVState roots t5) =
      some (toTableRows rows8, toVState roots t7) := hag8
  rw [Whir.runV_some_bind hag8']
  rw [hrunTable] at hag8'
  obtain ⟨hrowPoints, hrowWidths⟩ := runV_tableSumcheck_shape (by
    rw [← hfull.tableLogHeights]; exact hshape.heights) hR.forms.length' hag8'
  obtain ⟨bases, hbases, hbasesv⟩ := Layout.GLOBAL_COLUMN_BASES_val
  have hbasesv' : bases.val.map (·.val) = globalColumnBases := by
    rw [hbasesv, globalColumnBases_val]; rfl
  have hrowWidths' : rows8.val.map (·.2.length) = tableWidths := by
    rw [← hrowWidths]
    simp [toTableRows, toEs, Function.comp_def]
  have hrowPoints' : rows8.val.map (·.1.length) = L.tableLogHeights := by
    rw [hfull.tableLogHeights, ← hrowPoints]
    simp [toTableRows, toEs, Function.comp_def]
  have hwidths : (rows8.val.map (·.2.length)).sum = 195 := by
    rw [hrowWidths', tableWidths_val]; rfl
  obtain ⟨claims9, hclaims9, hclaims9v⟩ := push_table_claims_spec busR.claims rows8
    bases hbases hbasesv' (fun base hbase ↦ by
      have : base.val ∈ bases.val.map (·.val) := List.mem_map_of_mem hbase
      rw [hbasesv', globalColumnBases_val] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega)
    (by
      rw [hwidths, hclaims5]
      exact Bus.le_usize_max (by omega))
  -- 5] the public input's claims, at its challenge then zeros
  have hafter : afterTables (toDigest pi) L e1.c0.val (toStackClaim ood) R
      (toTableRows rows8) =
      (publicInputPhase L (toDigest pi) >>= fun publicClaims ↦
        afterPublic L e1.c0.val (toStackClaim ood) R (toTableRows rows8)
          (R.claims ++ tableColumnClaims (toTableRows rows8) ++ publicClaims)) := rfl
  rw [hafter]
  obtain ⟨pc, t8, hpc, hwf8, hc8, hg8, hrun9⟩ := Transcript.sample_spec roots t7 hwf7
  obtain ⟨⟨first, second⟩, hhalves, hhalvesv⟩ := Hash.digest_halves_eq pi
  obtain ⟨p0, hp0, hp0v, hP0, hp0k, hp0s⟩ := placement_index hfull hshape
    layout.MEMORY_0 (by rw [MEMORY_0_eq]; decide)
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨pp, hpp, hppv⟩ := Library.from_elem field.E.Insts.CoreCloneClone
    Multilinear.E.clone_eq zero p0.variables
  have hp0pos : 1 ≤ p0.variables.val := by
    rw [hp0k, MEMORY_0_eq]
    exact hshape.logMemory.1
  obtain ⟨x0, back, hback, -, hbackv⟩ := Library.vec_index_mut pp 0#usize (by
    show 0 < pp.val.length
    rw [hppv, List.length_replicate]; exact hp0pos)
  rust_steps [Multilinear.branch_ok rows8, Library.vec_deref rows8, hclaims9, hpc,
    hhalves, hp0, expect_some p0 _, hzero, hpp, hback, Library.vec_deref (back pc)]
  generalize hpairs : (Array.make 3#usize
    [(first.c0, second.c0), (first.c1, second.c1), (first.c2, second.c2)] _ :
    Array (Std.U64 × Std.U64) 3#usize) = pairs
  have hpairsv : pairs.val =
      [(first.c0, second.c0), (first.c1, second.c1), (first.c2, second.c2)] := by
    rw [← hpairs]; rfl
  have hclaims9l : claims9.length ≤ 5 + 195 := by
    have h1 := congrArg List.length hclaims9v
    rw [List.length_map, List.length_append, List.length_map] at h1
    have h2 := tableColumnClaims_length_le (toTableRows rows8)
    have h3 : (toTableRows rows8).map (·.2.length) = rows8.val.map (·.2.length) := by
      simp [toTableRows, toEs, Function.comp_def]
    rw [h3, hwidths] at h2
    have h4 : busR.claims.val.length = 5 := hclaims5
    show claims9.val.length ≤ _
    omega
  obtain ⟨claims10, hclaims10, hclaims10v⟩ := push_public_claims_spec claims9 (back pc)
    pc pairs (Bus.le_usize_max (by omega))
  have hrunPublic : runV (publicInputPhase L (toDigest pi)) (toVState roots t7) =
      some (publicClaims ((back pc).val.map toE) (toE pc) pairs.val,
        toVState roots t8) := by
    rw [runV_publicInputPhase L (toDigest pi) hrun9, hpairsv]
    have hpoint : (back pc).val.map toE = toE pc :: List.replicate
        ((L.placement memory0).variableCount - 1) 0 := by
      have hP0' : (L.placement memory0).variableCount = p0.variables.val := by
        have := hP0
        rw [MEMORY_0_eq] at this
        exact congrArg Placement.variableCount this
      rw [hbackv, hppv, hP0']
      obtain ⟨n, hn⟩ : ∃ n, p0.variables.val = n + 1 := ⟨p0.variables.val - 1, by omega⟩
      rw [hn]
      simp [List.replicate_succ, hzerov]
    rw [hpoint, ← publicClaims_eq _ _ first second _ hhalvesv]
  rw [Whir.runV_some_bind hrunPublic]
  rust_steps [hclaims10, Multilinear.branch_ok ()]
  -- 6] the Keccak reduction, on the `KECCAK` table's output and input words
  have hpublic : afterPublic L e1.c0.val (toStackClaim ood) R (toTableRows rows8)
      (R.claims ++ tableColumnClaims (toTableRows rows8) ++
        publicClaims ((back pc).val.map toE) (toE pc) pairs.val) =
      (keccakPhase L (toTableRows rows8) >>= fun x ↦
        afterKeccak L e1.c0.val (toStackClaim ood) R
          (R.claims ++ tableColumnClaims (toTableRows rows8) ++
            publicClaims ((back pc).val.map toE) (toE pc) pairs.val) x.1 x.2) := rfl
  rw [hpublic]
  have hrows8l : rows8.val.length = 6 := by
    have := congrArg List.length hrowWidths'
    rw [List.length_map, tableWidths_val] at this
    exact this
  obtain ⟨⟨kpoint, kvalues⟩, hkrow, hkrowv⟩ := Library.vec_index rows8 layout.OP_KECCAK
    (by rw [Layout.OP_KECCAK_eq]; show 5 < rows8.val.length; omega)
  rw [Layout.OP_KECCAK_eq] at hkrowv
  have hkrowv' : rows8.val[5]? = some (kpoint, kvalues) := hkrowv
  have hkvaluesl : kvalues.val.length = 128 := by
    have := congrArg (·[5]?) hrowWidths'
    simp only [List.getElem?_map, hkrowv', tableWidths_val] at this
    simpa using this
  have hkpointl : kpoint.val.length = L.tableLogHeights.getD opKeccak 0 := by
    have := congrArg (·[5]?) hrowPoints'
    simp only [List.getElem?_map, hkrowv'] at this
    rw [List.getD_eq_getElem?_getD, show opKeccak = 5 from rfl, ← this]
    rfl
  obtain ⟨sr, hsr, -⟩ := Transcript.scalars_read_spec roots t8
  obtain ⟨i6, hi6, hi6v⟩ := Multilinear.usize_add 41#usize 35#usize (by scalar_tac)
  obtain ⟨s11, hs11, hs11v⟩ := vec_index_range kvalues 41#usize i6 (by scalar_tac) (by
    show i6.val ≤ kvalues.val.length
    rw [hi6v, hkvaluesl]; decide)
  obtain ⟨i9, hi9, hi9v⟩ := Multilinear.usize_add 76#usize 21#usize (by scalar_tac)
  obtain ⟨s12, hs12, hs12v⟩ := vec_index_range kvalues 76#usize i9 (by scalar_tac) (by
    show i9.val ≤ kvalues.val.length
    rw [hi9v, hkvaluesl]; decide)
  obtain ⟨⟨⟨ov, oe⟩, ⟨iv, ie⟩⟩, t9, hkc, hwf9, hc9, hg9, hovl, hivl, hrunKc⟩ :=
    KeccakGkr.keccak_claims_spec roots t8 s11 s12 hwf8 (by
      show s11.val.length = _
      rw [hs11v, hi6v, KeccakGkr.keccakOutputWords_eq]
      simp [List.slice, hkvaluesl]) (by
      show s12.val.length = _
      rw [hs12v, hi9v, KeccakGkr.keccakInputWords_eq]
      simp [List.slice, hkvaluesl])
  have hchecked9 : t9.checked = true := by
    rw [hc9, hc8, hc7, hchecked6]
  have hkh := hshape.keccakHeight
  have hkle : L.tableLogHeights.getD opKeccak 0 ≤ 30 :=
    getD_le hshape.heightsLe opKeccak
  obtain ⟨r10, t10, hr10, hwf10, hc10, hg10, hopened, hag10⟩ :=
    KeccakGkr.verify_keccak_spec roots t9 l.keccak (L.tableLogHeights.getD opKeccak 0)
      kpoint ov oe iv ie hwf9 hchecked9 ⟨hfull.keccakLogSteps, hfull.keccakDepth⟩
      hkpointl hovl (le_of_eq hivl) (by
        rw [show keccakMinStepsLog = 9 from rfl] at hkh; omega)
      (Bus.le_usize_max (by rw [KeccakGkr.qkeccakSlotBits_eq]; omega))
  rust_steps [hkrow, hsr, Layout.KECCAK_OUT_eq, KeccakGkr.OUTPUT_WORDS_eq, hi6, hs11,
    Layout.KECCAK_INW_eq, Layout.INPUT_WORDS_eq, hi9, hs12, hkc,
    Library.vec_deref kpoint, Library.vec_deref ov, Library.vec_deref iv, hr10]
  have hrow : (toTableRows rows8).getD opKeccak ([], []) =
      (toEs kpoint, toEs kvalues) := by
    rw [List.getD_eq_getElem?_getD, show opKeccak = 5 from rfl, toTableRows,
      List.getElem?_map, hkrowv']
    rfl
  have hrunK : runV (keccakPhase L (toTableRows rows8)) (toVState roots t8) =
      runV (verifyKeccak (L.tableLogHeights.getD opKeccak 0) (kpoint.val.map toE)
        (ov.val.map toE, toE oe) (iv.val.map toE, toE ie)) (toVState roots t9) := by
    rw [keccakPhase_eq L _ _ _ hrow]
    have hout : (List.range keccakOutputWords).map
        (fun w ↦ (toEs kvalues).getD (keccakOut + w) 0) = s11.val.map toE := by
      rw [hs11v, hi6v, KeccakGkr.keccakOutputWords_eq, show keccakOut = 41 from by decide]
      exact (slice_map_eq_range toE 0 kvalues.val 41 35 (by rw [hkvaluesl]; decide)).symm
    have hin : (List.range keccakInputWords).map
        (fun w ↦ (toEs kvalues).getD (keccakInw + w) 0) = s12.val.map toE := by
      rw [hs12v, hi9v, KeccakGkr.keccakInputWords_eq, show keccakInw = 76 from by decide]
      exact (slice_map_eq_range toE 0 kvalues.val 76 21 (by rw [hkvaluesl]; decide)).symm
    rw [hout, hin, Whir.runV_some_bind hrunKc]
    rfl
  rw [← hrunK] at hag10
  rcases r10 with opened | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hag10
  obtain ⟨opening, slices⟩ := opened
  have hag10' : runV (keccakPhase L (toTableRows rows8)) (toVState roots t8) =
      some ((toEs opening, toEs slices), toVState roots t10) := hag10
  rw [Whir.runV_some_bind hag10']
  obtain ⟨hopeningl, hslicesl⟩ := hopened _ rfl
  -- 7] the ring switch, and the stacked opening of every claim
  obtain ⟨i10, hi10, -⟩ := Transcript.scalars_read_spec roots t10
  obtain ⟨q5, hq5, hq5v, hQ5, hq5k, hq5s⟩ := placement_index hfull hshape
    layout.QKECCAK (by rw [Layout.QKECCAK_eq]; decide)
  obtain ⟨ch, t11, hch, hwf11, hc11, hg11, -, hrun11⟩ :=
    Transcript.samples_spec roots t10 16#usize hwf10
  have hchl : ch.length = 16 := by
    have := Whir.runV_sampleChallenges_length _ hrun11
    simpa [toEs] using this
  obtain ⟨target1, coefficients, hrs, htarget1, hcoefficients⟩ :=
    RingSwitch.ring_switch_spec opening slices t10 t11 ch hch hchl
  rust_steps [Multilinear.branch_ok (opening, slices), hi10, hq5, expect_some q5 _,
    Library.vec_deref slices, hrs]
  have hlen1 : [(StackWeight.Placed q5 (ring_switch.RingWeight.mk opening coefficients),
      target1)].length = (1#usize).val := rfl
  obtain ⟨arr, harr⟩ : ∃ arr : Array (StackWeight × field.E) 1#usize,
      arr = Array.make 1#usize _ hlen1 := ⟨_, rfl⟩
  have hyv : arr.to_slice.val = [(StackWeight.Placed q5
      { point := opening, coefficients := coefficients }, target1)] := by
    rw [harr]; simp
  have hlift : lift (Array.make 1#usize _ hlen1).to_slice = ok arr.to_slice := by
    rw [harr]; rfl
  -- every column claim is on a column of the layout, at a point as long as the column
  have hcl10 : claims10.val.map toColumnClaim = R.claims ++
      tableColumnClaims (toTableRows rows8) ++
      publicClaims ((back pc).val.map toE) (toE pc) pairs.val := by
    rw [hclaims10v, hclaims9v, hR.claims]
  have hshapeC := claims_shape hshape hrun7 (by
      rw [hR.point]
      simpa [toEs] using hpointLen)
    (by rw [hfull.tableLogHeights]; exact hrowPoints) hrowWidths
    (point := (back pc).val.map toE) (c := toE pc) (pairs := pairs.val) (by
      rw [List.length_map, hbackv, List.length_set, hppv, List.length_replicate, hp0k,
        MEMORY_0_eq]
      rfl)
  rw [← hcl10] at hshapeC
  have hplacementsl : l.placements.val.length = globalColumnCount + tableWidths.sum := by
    have h1 := congrArg List.length hfull.placements
    rw [List.length_map, hshape.placements] at h1
    exact h1.symm
  have hclaims10l : claims10.val.length ≤ 203 := by
    have h1 := congrArg List.length hclaims10v
    have h2 : claims9.val.length ≤ 5 + 195 := hclaims9l
    simp only [List.length_map, List.length_append, publicClaims, List.length_zipWith,
      List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨ret1, hret1, hret1v, hret1fit⟩ := push_stack_claims_spec arr.to_slice claims10
    l.placements l.stack_log L hfull.placements hstackLog
    (Bus.le_usize_max (by
      show arr.to_slice.val.length + claims10.val.length < _
      rw [hyv]
      simp only [List.length_cons, List.length_nil]
      omega))
    (fun c hc ↦ by
      show c.column.val < l.placements.val.length
      rw [hplacementsl]
      exact (hshapeC _ (List.mem_map_of_mem hc)).1)
    (fun c hc p hp ↦ by
      have hP : L.placements[c.column.val]? =
          some (some (Multilinear.toPlacement p)) := by
        rw [hfull.placements, List.getElem?_map, hp]; rfl
      obtain ⟨hk, hs⟩ := hshape.placed _ _ hP
      have hlen := (hshapeC _ (List.mem_map_of_mem hc)).2
      have hlen' : c.point.length = p.variables.val := by
        have : (toColumnClaim c).point.length = c.point.length := by
          simp [toColumnClaim, toEs]
        rw [← this, hlen]
        exact hk.symm
      have hs' : p.variables.val ≤ L.stackLog := hs
      have h30 : L.stackLog ≤ 30 := hstack.2
      rw [← hstackLog]
      refine ⟨by omega, hs', by omega, Bus.le_usize_max (by omega), hlen'⟩)
  rust_steps [hlift, Whir.into_vec_ok arr.to_slice, Library.vec_deref claims10,
    Library.vec_deref l.placements, hret1]
  have hret1l : ret1.val.length ≤ 204 := by
    have h1 := congrArg List.length hret1v
    simp only [toStackClaims, List.length_map, List.length_append, hyv,
      List.length_cons, List.length_nil] at h1
    have h2 := List.length_filterMap_le (fun C : ColumnClaim ↦ C.onStack L)
      (claims10.val.map toColumnClaim)
    rw [List.length_map] at h2
    omega
  obtain ⟨ret2, hret2, hret2v⟩ := Loops.vec_push ret1 ood (by
    show ret1.val.length < _
    have := Bus.le_usize_max (n := 205) (by decide)
    omega)
  obtain ⟨i11, hi11, hi11v⟩ := u64_as_usize e1.c0 (by omega)
  -- the stack's root is the only one read, and no step before the opening opens it
  have ho1 : t1.read.openings.length = 0 := by
    rw [← Whir.toVState_openings_length [] t1, hs1]; rfl
  have ho2 := openings_step (by with_reducible exact NoQuery.readAnnouncedSizes _) hsizes
  have ho3 := openings_step (by with_reducible exact NoQuery.commitStack _ _ _) hres5
  have ho4 := openings_step (by with_reducible exact NoQuery.readOod _) hag6'
  have ho5 := openings_step (by with_reducible exact NoQuery.verifyBusBalance L) hrun7
  have ho7 := openings_step (by with_reducible exact NoQuery.tablePhase _ _)
    (hrunTable.trans hag8')
  have ho8 := openings_step (by with_reducible exact NoQuery.publicInputPhase _ _)
    hrunPublic
  have ho10 := openings_step (by with_reducible exact NoQuery.keccakPhase _ _) hag10'
  have ho11 := openings_step (by with_reducible exact Whir.NoQuery.sampleChallenges _)
    hrun11
  have hchecked11 : t11.checked = true := by rw [hc11, hc10, hchecked9]
  have hQ5' : L.placement qkeccak = Multilinear.toPlacement q5 := by
    rw [← hQ5, Layout.QKECCAK_eq]; rfl
  obtain ⟨r11, t12, hr11, hwf12, hc12, hmatch⟩ := verify_stacked_opening_spec roots
    t11 root l.stack_log l.stack_lanes i11 ret2 hwf11 hchecked11
    (fun level rest' hl ↦ by
      rw [← hstackLog, hi11v] at hl
      obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj (hladder.symm.trans hl))
      rw [← hroots, ← hstackLog, ← hfull.stackLanes])
    (by rw [← hfull.stackLanes]; exact hshape.stackLanes)
    (Bus.le_usize_max (by omega))
    (fun c hc ↦ by
      rw [hret2v, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · rcases hret1fit c hc with hinit | hf
        · rw [hyv, List.mem_singleton] at hinit
          subst hinit
          have h5 : q5.variables.val = L.tableLogHeights.getD opKeccak 0 +
              qkeccakSlotBits := by
            rw [hq5k, Layout.QKECCAK_eq]; rfl
          have hs' : q5.variables.val ≤ L.stackLog := hq5s
          have h30 : L.stackLog ≤ 30 := hstack.2
          rw [← hstackLog]
          exact ⟨by omega, hs', by omega, hopeningl.trans h5.symm⟩
        · exact hf
      · exact hfit6 c rfl)
  have hclaimsEq : toStackClaims ret2.val =
      ringSwitchClaim L (ringTarget (toEs slices) ((toEs ch).take ringMapWidth)
          ((toEs ch).drop ringMapWidth))
        (fun rPrime ↦ ringWeight (toEs opening) rPrime
          (ringCoefficients ((toEs ch).take ringMapWidth)
            ((toEs ch).drop ringMapWidth))) ::
        (R.claims ++ tableColumnClaims (toTableRows rows8) ++
          publicClaims ((back pc).val.map toE) (toE pc) pairs.val).filterMap
            (·.onStack L) ++ [toStackClaim ood] := by
    rw [hret2v, toStackClaims, List.map_append, ← toStackClaims, hret1v, hcl10, hyv]
    simp only [toStackClaims, List.map_cons, List.map_nil, toStackClaim, toWeight,
      toRingWeight, ringSwitchClaim, hQ5', htarget1, toEs, hcoefficients]
    rfl
  have hrunA : runV (afterKeccak L e1.c0.val (toStackClaim ood) R
      (R.claims ++ tableColumnClaims (toTableRows rows8) ++
        publicClaims ((back pc).val.map toE) (toE pc) pairs.val)
      (toEs opening) (toEs slices)) (toVState roots t10) =
      runV (verifyStackedOpening l.stack_log.val i11.val (toStackClaims ret2.val) >>=
        fun _ ↦ computedBytecodeValue (wordsOf b) (toEs busR.bytecode_point)
          (toE busR.bytecode_value)) (toVState roots t11) := by
    rw [afterKeccak_eq, Whir.runV_some_bind (runV_ringSwitch _ _ hrun11), hclaimsEq, ← hstackLog,
      hi11v, hshape.bytecode, hR.bytecodePoint, hR.bytecodeValue]
  rust_steps [hret2, hi11, Library.vec_deref ret2, hr11]
  rw [hrunA]
  rcases r11 with u | e
  swap
  · rust_err e
    exact Whir.runV_none_bind hmatch
  obtain ⟨roots', -, hrun12⟩ := hmatch
  rw [Whir.runV_some_bind hrun12]
  -- 8] the bus's bytecode claim, then the end of the proof
  have hbpl : busR.bytecode_point.val.length = L.logBytecode + busBits := by
    have h1 := (runV_verifyBusBalance_shape hrun7).2
    rw [hR.bytecodePoint, hR.point] at h1
    simp only [toEs, List.length_map, List.length_take] at h1
    have h2 : busR.point.val.length = _ := hpointLen
    have := hshape.depthBytecode
    omega
  have hwl := hshape.words
  rw [wordsOf_length] at hwl
  obtain ⟨r12, hr12, hr12m⟩ := Bytecode.evaluate_spec b hb busR.bytecode_point
    (fun _ ↦ by
      show 2 ^ busR.bytecode_point.val.length ≤ _
      rw [hbpl, ← hwl]; scalar_tac)
  have hcond : busR.bytecode_point.length < 64 ∧
      b.len.val = 2 ^ busR.bytecode_point.length := by
    have := hshape.logBytecode
    constructor
    · show busR.bytecode_point.val.length < 64
      rw [hbpl]; show _ + 4 < 64; omega
    · show _ = 2 ^ busR.bytecode_point.val.length
      rw [hbpl]; exact hwl
  rw [ite_eq_left hcond] at hr12m
  obtain ⟨ev, rfl, hev⟩ := hr12m
  rust_steps [Multilinear.branch_ok (), Transcript.checked_spec t12]
  rw [hc12, ite_eq_left rfl, hlb]
  rust_steps [Library.vec_deref busR.bytecode_point, hr12, Multilinear.branch_ok ev,
    E.eq_spec ev busR.bytecode_value]
  have hcbv : runV (computedBytecodeValue (wordsOf b) (toEs busR.bytecode_point)
      (toE busR.bytecode_value)) (toVState roots' t12) =
      if toE ev = toE busR.bytecode_value then some ((), toVState roots' t12)
      else none := by
    rw [computedBytecodeValue, Whir.runV_require, hev]; rfl
  rw [hcbv]
  by_cases heq : toE ev = toE busR.bytecode_value
  swap
  · rust_steps [Multilinear.require_false _ VerifierError.BytecodeValue
      (decide_eq_false heq)]
    rust_err VerifierError.BytecodeValue
    rw [ite_eq_right heq]
  rw [ite_eq_left heq]
  obtain ⟨r14, hr14, hr14m⟩ := Transcript.finish_spec t12
  rust_steps [Multilinear.require_true _ VerifierError.BytecodeValue
    (decide_eq_true heq), Multilinear.branch_ok (), hr14]
  rcases r14 with read | e
  swap
  · obtain ⟨rfl, hne⟩ := hr14m
    refine ⟨.Err _, (bind_of_eq (Multilinear.branch_err _) _).trans
      (Multilinear.from_residual_err _ _), ?_⟩
    rw [accepts_iff, hne]
    simp
  obtain ⟨-, hempty⟩ := hr14m
  rust_steps [Multilinear.branch_ok read, hi11]
  exact ⟨_, rfl, by rw [accepts_iff]; exact ⟨fun _ ↦ hempty, fun _ ↦ ⟨_, rfl⟩⟩⟩

end VerifierProofs.Walk
