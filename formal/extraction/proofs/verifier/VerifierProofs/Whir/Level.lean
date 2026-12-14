import VerifierProofs.Whir.Config
import VerifierProofs.Whir.Rows
import VerifierProofs.Whir.Stack
import VerifierProofs.Whir.Queries
import VerifierProofs.Whir.Run
import VerifierProofs.FieldExtra

/-!
# One level of the opening: `verify_level`

`verify_level` is the body of `verify_whir`'s loop
(`patches/pre/14-claim-weights-as-data.patch`); the statement's `whirLevels` is one level and
every level after it. So the final level's theorem is against `whirLevels` on the last level
alone, and a level before it turns `whirLevels` from this level into `whirLevels` from the next,
on the state and the transcript the Rust leaves, with the root it read joined to the statement's
roots.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Whir

/-- The ladder three lists of one length stand for has a level each. -/
theorem toLevels_length (folds rates queries : List Std.Usize) (h1 : folds.length = rates.length)
    (h2 : queries.length = folds.length) : (toLevels folds rates queries).length = folds.length := by
  simp [toLevels, h1, h2]

/-- A level of the ladder three Rust lists stand for: their entries at its index. -/
theorem toLevels_getElem (folds rates queries : List Std.Usize) (i : Nat) (lv : Whir.Level)
    (h : (toLevels folds rates queries)[i]? = some lv) :
    i < folds.length ∧ i < rates.length ∧ i < queries.length ∧
      (∀ a, folds[i]? = some a → a.val = lv.fold) ∧
      (∀ b, rates[i]? = some b → b.val = lv.logInvRate) ∧
      (∀ c, queries[i]? = some c → c.val = lv.queries) := by
  cases hf : folds[i]? with
  | none => simp [toLevels, List.zip_eq_zipWith, List.getElem?_zipWith, hf] at h
  | some a =>
    cases hr : rates[i]? with
    | none => simp [toLevels, List.zip_eq_zipWith, List.getElem?_zipWith, hr] at h
    | some b =>
      cases hq : queries[i]? with
      | none => simp [toLevels, List.zip_eq_zipWith, List.getElem?_zipWith, hq] at h
      | some c =>
        simp [toLevels, List.zip_eq_zipWith, List.getElem?_zipWith, hf, hr, hq] at h
        subst h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (List.getElem?_eq_some_iff.mp hf).1
        · exact (List.getElem?_eq_some_iff.mp hr).1
        · exact (List.getElem?_eq_some_iff.mp hq).1
        · rintro a' ⟨rfl⟩; rfl
        · rintro a' ⟨rfl⟩; rfl
        · rintro a' ⟨rfl⟩; rfl

/-- A ladder from level `i` on: the folds before and after it, its length and its level `i`. -/
theorem drop_cons_facts (config : List Whir.Level) (i : Nat) (lv : Whir.Level)
    (rest : List Whir.Level) (h : config.drop i = lv :: rest) :
    ((config.take (i + 1)).map (·.fold)).sum = ((config.take i).map (·.fold)).sum + lv.fold ∧
      (config.map (·.fold)).sum =
        ((config.take i).map (·.fold)).sum + lv.fold + (rest.map (·.fold)).sum ∧
      config.length = i + 1 + rest.length ∧ config[i]? = some lv ∧ config.drop (i + 1) = rest := by
  have hc : config = config.take i ++ lv :: rest := by rw [← h, List.take_append_drop]
  have hget : config[i]? = some lv := by
    have := congrArg List.head? h
    simpa [List.head?_drop] using this
  have hlen : config.length = i + 1 + rest.length := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this
    omega
  refine ⟨?_, ?_, hlen, hget, ?_⟩
  · rw [List.take_add_one, hget]; simp
  · conv_lhs => rw [hc]
    simp [Nat.add_assoc]
  · have : (config.drop i).drop 1 = rest := by rw [h]; rfl
    simpa [List.drop_drop, Nat.add_comm] using this

/-- The statement's `whirLevels` opens with the level's fold rounds. -/
theorem whirLevels_head (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat)
    (lv : Whir.Level) (rest : List Whir.Level) (s : WhirState) :
    ∃ K, whirLevels logN laneFolds evaluateBasis index (lv :: rest) s =
      (sumcheck s.claim 3 (List.replicate lv.fold none) >>= K) := by
  cases rest <;> exact ⟨_, rfl⟩

/-- The statement's `whirLevels` on the final level, as the sequence of its steps. -/
theorem whirLevels_final (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat)
    (lv : Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds evaluateBasis index [lv] s =
      (sumcheck s.claim 3 (List.replicate lv.fold none) >>= fun p ↦
        VerifierProgram.readScalars (2 ^ (logN - (s.alphas ++ p.1).length)) >>= fun folded ↦
        VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
        sampleQueries (logN - (s.alphas ++ p.1).length + lv.logInvRate) lv.queries >>=
          fun queries ↦
        VerifierProgram.queryOpenings index queries >>= fun words ↦
        VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
          foldRow (lanesOf index row) p.1 = novelEval folded
            (subspaceAt (logN - (s.alphas ++ p.1).length) (K.ofBits query))) >>= fun _ ↦
        sumcheck p.2 3 (List.replicate (logN - (s.alphas ++ p.1).length) none) >>= fun q ↦
        VerifierProgram.require (s.glued.foldl
          (fun weight glued ↦ weight + glued.scalar *
            glued.weightAt ((s.alphas ++ p.1 ++ q.1).drop glued.foldStart))
          (evaluateBasis ((s.alphas ++ p.1 ++ q.1).drop laneFolds ++
            (s.alphas ++ p.1 ++ q.1).take laneFolds)) * multilinearEval folded q.1 = q.2)) := rfl

/-- The statement's `whirLevels` on a level before the final one, as the sequence of its steps
then the levels after it. -/
theorem whirLevels_next (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat)
    (lv next : Whir.Level) (rest : List Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds evaluateBasis index (lv :: next :: rest) s =
      (sumcheck s.claim 3 (List.replicate lv.fold none) >>= fun p ↦
        VerifierProgram.readCommitment (levelHeight (logN - (s.alphas ++ p.1).length) next)
          (3 * 2 ^ next.fold) (3 * 2 ^ next.fold) >>= fun _ ↦
        VerifierProgram.sampleChallenges (logN - (s.alphas ++ p.1).length) >>= fun oodPoint ↦
        VerifierProgram.readScalar >>= fun oodValue ↦
        VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
        sampleQueries (logN - (s.alphas ++ p.1).length + lv.logInvRate) lv.queries >>=
          fun queries ↦
        VerifierProgram.sampleChallenge >>= fun lam ↦
        VerifierProgram.queryOpenings index queries >>= fun words ↦
        whirLevels logN laneFolds evaluateBasis (index + 1) (next :: rest)
          (glueLevel { s with claim := p.2, alphas := s.alphas ++ p.1 } lam
            (logN - (s.alphas ++ p.1).length) oodPoint oodValue queries
            (powers lam queries.length)
            (sumE (List.zipWith (fun row queryWeight ↦
              queryWeight * foldRow (lanesOf index row) p.1) words
              (powers lam queries.length))))) := rfl

/-- `Option<E>::clone` returns the option. -/
theorem option_clone (x : core.option.Option field.E) :
    (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone).clone x = ok x := by
  cases x with
  | none => rfl
  | some v =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone]
    exact (bind_of_eq (Multilinear.E.clone_eq v) _).trans rfl

/-- The Rust's grinding bits a query batch are the statement's. -/
theorem grinding_bits : whir.QUERY_GRINDING_BITS.val = Whir.queryGrindingBits := by
  unfold whir.QUERY_GRINDING_BITS
  rfl


/-- An opened row as wide as its level's leaves folds to one value in the level's rounds. -/
theorem lanesOf_length (index : Nat) (row : List K) (f : Nat)
    (h : row.length = if index = 0 then 2 ^ f else 3 * 2 ^ f) :
    (lanesOf index row).length / 2 ^ f = 1 := by
  have hpos : 0 < 2 ^ f := Nat.pow_pos (by omega)
  unfold lanesOf
  split
  · rename_i h0
    rw [ite_eq_left h0] at h
    rw [List.length_map, List.length_reverse, h, Nat.div_self hpos]
  · rename_i h0
    rw [ite_eq_right h0] at h
    rw [extRow_eq, List.length_map, List.length_range, h, Nat.mul_div_cancel_left _ (by omega),
      Nat.div_self hpos]

/-- A step that opens no commitment leaves the Rust transcript's recorded openings as many. -/
theorem openings_step {α : Type} {p : VerifierProgram α} (hp : NoQuery p)
    {roots roots' : List (Digest256 × Nat × Nat × Nat)} {t t' : transcript.Transcript} {a : α}
    (h : runV p (toVState roots t) = some (a, toVState roots' t')) :
    t'.read.openings.val.length = t.read.openings.val.length := by
  have := congrArg List.length (runV_openings hp h)
  rw [toVState_openings_length, toVState_openings_length] at this
  exact this

/-- Equal values equal the same things. -/
theorem iff_left_eq {α : Type} {a b o : α} (h : a = b) : (a = o ↔ b = o) := by rw [h]

/-- A requirement that holds, then a program: the program's run. -/
theorem runV_require_bind_pos {β : Type} {c : Prop} [Decidable c]
    {f : Unit → VerifierProgram β} {s : VerifierProgramState} (hc : c) :
    runV (VerifierProgram.require c >>= f) s = runV (f ()) s := by
  rw [runV_bind, runV_require, ite_eq_left hc]; rfl

/-- A requirement that fails, then a program: a rejection. -/
theorem runV_require_bind_neg {β : Type} {c : Prop} [Decidable c]
    {f : Unit → VerifierProgram β} {s : VerifierProgramState} (hc : ¬ c) :
    runV (VerifierProgram.require c >>= f) s = none := by
  rw [runV_bind, runV_require, ite_eq_right hc]; rfl

/-- **`verify_level`** on level `level` of the ladder, `rest` the levels after it: the two cases
of the theorems below in one, the Rust's steps up to the choice of the final level being shared. -/
theorem verify_level_run (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (folds log_inv_rates queries_at : Slice Std.Usize)
    (log_n lanes level : Std.Usize) (scales : Slice field.E)
    (claims : Slice (StackWeight × field.E)) (o : whir.Opening) (rate : Nat)
    (config : List Whir.Level) (lv : Whir.Level) (rest : List Whir.Level)
    (evaluateBasis : List E → E)
    (hcfg : Whir.ladder log_n.val rate = some config)
    (hrep : toLevels folds.val log_inv_rates.val queries_at.val = config)
    (hlen : folds.length = log_inv_rates.length ∧ queries_at.length = folds.length)
    (hlv : config.drop level.val = lv :: rest) (hlanes : lanes.val ≤ 64)
    (hbasis : rest = [] → scales.length = claims.length ∧
      (∀ c ∈ claims.val, StackWeight.Fits c.1 log_n.val) ∧
      evaluateBasis = stackedBasis (scales.val.map toE) (toStackClaims claims.val))
    (hinv : LevelInv log_n.val lanes.val config level.val roots t o) :
    ∃ e, whir.verify_level t folds log_inv_rates queries_at log_n lanes level scales claims
        o = ok e ∧ Transcript.WF e.2.1 ∧ e.2.1.checked = true ∧
      (rest = [] → (e.1 = .Ok () → e.2.2.finished = true) ∧
        Agrees (fun _ ↦ ()) roots e.1 e.2.1
          (runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
            level.val (lv :: rest) (toWhirState o)) (toVState roots t))) ∧
      (∀ next rest', rest = next :: rest' →
        match e.1 with
        | .Ok _ => ∃ roots', roots <+: roots' ∧
            LevelInv log_n.val lanes.val config (level.val + 1) roots' e.2.1 e.2.2 ∧
            runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
              level.val (lv :: rest) (toWhirState o)) (toVState roots t) =
            runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
              (level.val + 1) rest (toWhirState e.2.2)) (toVState roots' e.2.1)
        | .Err _ =>
            runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
              level.val (lv :: rest) (toWhirState o)) (toVState roots t) = none) := by
  have facts := ladder_facts hcfg
  obtain ⟨hsum1, hsum, hclen, hget, hdrop⟩ := drop_cons_facts config level.val lv rest hlv
  obtain ⟨hlf, hlr, hlq, hfcv, hrtv, hqcv⟩ :=
    toLevels_getElem folds.val log_inv_rates.val queries_at.val level.val lv (hrep ▸ hget)
  obtain ⟨hf1, hf6, hr1, hr19, hq1, hq226⟩ := facts.level lv (List.mem_of_getElem? hget)
  obtain ⟨h16, h30, -, -⟩ := facts.window
  have hflen : folds.val.length = config.length := by
    rw [← hrep, toLevels_length _ _ _ hlen.1 hlen.2]
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨fc, hfc, hfc'⟩ := Library.slice_index folds level hlf
  obtain ⟨rt, hrt, hrt'⟩ := Library.slice_index log_inv_rates level hlr
  obtain ⟨qc, hqc, hqc'⟩ := Library.slice_index queries_at level hlq
  have hfcv := hfcv fc hfc'
  have hrtv := hrtv rt hrt'
  have hqcv := hqcv qc hqc'
  obtain ⟨nones, hnones, hnonesv⟩ := Library.from_elem
    (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) option_clone
    core.option.Option.None fc
  obtain ⟨r, t2, hr, hwf2, hc2, hg2, hagree⟩ := Transcript.sumcheck_spec roots t o.claim 3#usize
    nones hinv.wf hinv.ground (by
      intro e he
      rw [hnonesv] at he
      rw [List.eq_of_mem_replicate he]
      decide)
  have hnm : nones.val.map (Option.map toE) = List.replicate lv.fold none := by
    rw [hnonesv, hfcv]; simp
  rw [hnm] at hagree
  have hc2 : t2.checked = true := hc2.trans hinv.checked
  obtain ⟨cont, hK⟩ := whirLevels_head log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
    level.val lv rest (toWhirState o)
  unfold whir.verify_level
  rust_steps [Library.slice_len folds, hfc, hrt, hnones, Library.vec_deref nones, hr]
  cases r with
  | Err err =>
    have hnone : runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
        level.val (lv :: rest) (toWhirState o)) (toVState roots t) = none := by
      rw [hK]; exact runV_none_bind hagree
    rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
    refine ⟨_, rfl, hwf2, hc2, fun _ ↦ ⟨nofun, hnone⟩, fun next rest' _ ↦ hnone⟩
  | Ok val =>
    obtain ⟨level_folds, folded⟩ := val
    have hS : runV (sumcheck (toWhirState o).claim 3 (List.replicate lv.fold none))
        (toVState roots t) = some ((toEs level_folds, toE folded), toVState roots t2) := hagree
    have hlfl : level_folds.val.length = lv.fold := by
      have := runV_sumcheck_length _ _ _ hS
      simpa [toEs] using this
    have hfolds := hinv.folds
    have htot : ((config.take level.val).map (·.fold)).sum + lv.fold ≤ log_n.val := by
      have := facts.folds_le
      omega
    obtain ⟨v1, hv1, hv1v⟩ := Library.extend_from_slice field.E.Insts.CoreCloneClone
      Multilinear.E.clone_eq o.folds level_folds (by simp only [Slice.length]; omega)
    have hv1l : v1.val.length = o.folds.val.length + lv.fold := by rw [hv1v]; simp [hlfl]
    have hiv : (Slice.len v1).val = o.folds.val.length + lv.fold := by simp [hv1l]
    obtain ⟨mu, hmu, hmuv⟩ := Multilinear.usize_sub log_n (Slice.len v1) (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_sub (Slice.len folds) 1#usize (by
      simp only [Slice.len_val]; scalar_tac)
    obtain ⟨depth, hdepth, hdepthv⟩ := Multilinear.usize_add mu rt (by omega)
    obtain ⟨rw0, hrw0, hrw0v⟩ : ∃ rw0 : Std.Usize,
        (if level = 0#usize then 1#usize <<< fc else 3#usize <<< fc) = ok rw0 ∧
        rw0.val = if level.val = 0 then 2 ^ lv.fold else 3 * 2 ^ lv.fold := by
      by_cases h0 : level = 0#usize
      · have h0v : level.val = 0 := by rw [h0]; rfl
        obtain ⟨z, hz, hzv⟩ := Field.usize_shl 1#usize fc (by
          have : 2 ^ fc.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          show 1 * 2 ^ fc.val < 2 ^ 32
          omega) (by omega)
        refine ⟨z, by rw [ite_eq_left h0]; exact hz, ?_⟩
        rw [hzv, ite_eq_left h0v, hfcv]
        show 1 * 2 ^ lv.fold = _
        omega
      · have h0v : level.val ≠ 0 := fun h ↦ h0 (by rw [UScalar.eq_equiv]; exact h)
        obtain ⟨z, hz, hzv⟩ := Field.usize_shl 3#usize fc (by
          have : 2 ^ fc.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          show 3 * 2 ^ fc.val < 2 ^ 32
          omega) (by omega)
        refine ⟨z, by rw [ite_eq_right h0]; exact hz, ?_⟩
        rw [hzv, ite_eq_right h0v, hfcv]
        rfl
    obtain ⟨rw1, hrw1, hrw1v⟩ : ∃ rw1 : Std.Usize,
        (if level = 0#usize then ok lanes else ok rw0) = ok rw1 ∧
        rw1.val = if level.val = 0 then lanes.val else rw0.val := by
      by_cases h0 : level = 0#usize
      · have h0v : level.val = 0 := by rw [h0]; rfl
        exact ⟨lanes, by rw [ite_eq_left h0], by rw [ite_eq_left h0v]⟩
      · have h0v : level.val ≠ 0 := fun h ↦ h0 (by rw [UScalar.eq_equiv]; exact h)
        exact ⟨rw0, by rw [ite_eq_right h0], by rw [ite_eq_right h0v]⟩
    obtain ⟨q0, rest0, hhead⟩ := facts.head
    have hlf0 : level.val = 0 → lv.fold = 6 := by
      intro h0
      rw [h0, hhead] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      rw [← hget]
    have hlaneF : (config.head?.map (·.fold)).getD 0 = 6 := by rw [hhead]; rfl
    have hpow6 : 2 ^ lv.fold ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hf6
    have hshape : rootShape lanes.val level.val (log_n.val - o.folds.val.length) lv =
        (depth.val, rw0.val, rw1.val) := by
      simp only [rootShape, levelHeight, hrw0v, hrw1v, Prod.mk.injEq]
      refine ⟨by omega, trivial, ?_⟩
      split <;> rfl
    have hroot : roots[level.val]? = some (toDigest o.root, depth.val, rw0.val, rw1.val) := by
      rw [hinv.root lv hget, hshape]
    have hrowle : rw1.val ≤ rw0.val := by
      rw [hrw1v, hrw0v]
      split
      · rename_i h0
        rw [hlf0 h0]; omega
      · omega
    have hrw0le : rw0.val ≤ 192 := by
      rw [hrw0v]; split <;> omega
    have hmuS : log_n.val - ((toWhirState o).alphas ++ toEs level_folds).length = mu.val := by
      simp only [toWhirState, toEs, List.length_append, List.length_map]
      omega
    have hi1v' : i1.val = config.length - 1 := by
      rw [hi1v, ← hflen]; rfl
    have hd : 0 < depth.val := by omega
    have hd' : depth.val < 64 := by omega
    rust_steps [Multilinear.branch_ok _, Library.vec_deref level_folds, hv1, Library.vec_len v1,
      hmu, hi1, hdepth, hrw0, hrw1]
    cases rest with
    | nil =>
      obtain ⟨hscales, hfit, rfl⟩ := hbasis rfl
      have hl : level = i1 := by
        rw [UScalar.eq_equiv, hi1v', hclen]
        simp only [List.length_nil]
        omega
      rw [ite_eq_left hl]
      have hsum' : (config.map (·.fold)).sum =
          ((config.take level.val).map (·.fold)).sum + lv.fold := by simpa using hsum
      have hmu5 : mu.val ≤ 5 := by
        have := facts.residual
        omega
      have hpow5 : 2 ^ mu.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hmu5
      have hW : ∀ o', runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
          (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) level.val [lv]
          (toWhirState o)) (toVState roots t) = o' ↔
          runV ((fun p : List E × E ↦
            VerifierProgram.readScalars (2 ^ (log_n.val - ((toWhirState o).alphas ++ p.1).length))
              >>= fun folded ↦
            VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
            sampleQueries (log_n.val - ((toWhirState o).alphas ++ p.1).length + lv.logInvRate)
              lv.queries >>= fun queries ↦
            VerifierProgram.queryOpenings level.val queries >>= fun words ↦
            VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
              foldRow (lanesOf level.val row) p.1 = novelEval folded
                (subspaceAt (log_n.val - ((toWhirState o).alphas ++ p.1).length)
                  (K.ofBits query))) >>= fun _ ↦
            sumcheck p.2 3 (List.replicate
              (log_n.val - ((toWhirState o).alphas ++ p.1).length) none) >>= fun q ↦
            VerifierProgram.require ((toWhirState o).glued.foldl
              (fun weight glued ↦ weight + glued.scalar *
                glued.weightAt (((toWhirState o).alphas ++ p.1 ++ q.1).drop glued.foldStart))
              (stackedBasis (scales.val.map toE) (toStackClaims claims.val)
                (((toWhirState o).alphas ++ p.1 ++ q.1).drop
                    ((config.head?.map (·.fold)).getD 0) ++
                  ((toWhirState o).alphas ++ p.1 ++ q.1).take
                    ((config.head?.map (·.fold)).getD 0))) * multilinearEval folded q.1 = q.2))
            (toEs level_folds, toE folded)) (toVState roots t2) = o' := by
        intro o'
        rw [whirLevels_final, runV_some_bind hS]
      simp only [hmuS] at hW
      obtain ⟨i2, hi2, hi2v⟩ := Library.usize_shl_one mu (by omega)
      obtain ⟨r1, t3, hr1, hwf3, hc3, hg3, hres1⟩ :=
        Transcript.next_scalars_spec roots t2 i2 hwf2 hg2
      rw [hi2v] at hres1
      have hc3 : t3.checked = true := hc3.trans hc2
      rust_steps [hi2, hr1]
      cases r1 with
      | Err err =>
        rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
        refine ⟨_, rfl, hwf3, hc3, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
        show _ = none
        exact (hW _).mpr (runV_none_bind hres1)
      | Ok val1 =>
        have hres1 : runV (VerifierProgram.readScalars (2 ^ mu.val)) (toVState roots t2) =
          some (toEs val1, toVState roots t3) := hres1
        have hval1l : val1.val.length = 2 ^ mu.val := by
          have := runV_readScalars_length _ hres1
          simpa [toEs] using this
        replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres1])
        obtain ⟨r2, t4, hr2, hwf4, hc4, hres4⟩ := Transcript.grind_check_spec roots t3
          whir.QUERY_GRINDING_BITS hwf3 hg3 hc3
        rw [grinding_bits] at hres4
        have hc4 : t4.checked = true := hc4.trans hc3
        rust_steps [Multilinear.branch_ok val1, hr2]
        cases r2 with
        | Err err =>
          rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
          refine ⟨_, rfl, hwf4, hc4, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
          show _ = none
          exact (hW _).mpr (runV_none_bind hres4)
        | Ok u =>
          have hres4 : runV (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
            (toVState roots t3) = some ((), toVState roots t4) := hres4
          replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres4])
          obtain ⟨queries, t5, hq, hwf5, hc5, hread5, -, -, hg5, hql, hrun5⟩ :=
            sample_queries_spec roots t4 depth qc hwf4 hd hd'
          rw [hdepthv, hrtv, hqcv] at hrun5
          replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hrun5])
          have hc5 : t5.checked = true := hc5.trans hc4
          have hopen5 : t5.read.openings.val.length = t.read.openings.val.length := by
            rw [hread5, openings_step (NoQuery.grindProofOfWork _) hres4,
              openings_step (NoQuery.readScalars _) hres1,
              openings_step (NoQuery.sumcheck _ _ _) hS]
          have hopen := hinv.openings
          obtain ⟨r3, t6, hr3, hwf6, hc6, hsp6, hres6⟩ := Transcript.merkle_spec roots level.val
            t5 o.root depth queries rw1 rw0 hwf5 hc5 hrowle (by omega) (by omega) (by
              simp only [Slice.length] at hql ⊢
              omega) (by
              show t5.read.openings.val.length < Usize.max
              omega) hroot
          have hc6 : t6.checked = true := hc6.trans hc5
          rust_steps [Multilinear.branch_ok u, hqc, hq, Library.vec_deref queries, hr3]
          cases r3 with
          | Err err =>
            rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
            refine ⟨_, rfl, hwf6, hc6, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
            show _ = none
            exact (hW _).mpr (runV_none_bind hres6)
          | Ok rows =>
            have hres6 : runV (VerifierProgram.queryOpenings level.val (toQueries queries.val))
              (toVState roots t5) = some (toRows rows, toVState roots t6) := hres6
            obtain ⟨hrl, hrw, hop6⟩ := runV_queryOpenings hres6
              (show (toVState roots t5).roots[level.val]? = _ from hroot) hrowle
            replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres6])
            have hrows : ∀ row ∈ rows.val.take queries.length,
                (lanesOf level.val (toRow row)).length / 2 ^ level_folds.length = 1 := by
              intro row hrow
              have hlen := hrw (toRow row) (List.mem_map_of_mem (List.mem_of_mem_take hrow))
              show _ / 2 ^ level_folds.val.length = 1
              rw [hlfl]
              exact lanesOf_length _ _ _ (by rw [hlen, hrw0v])
            obtain ⟨b, hb, hbv⟩ := final_queries_hold_spec level mu queries rows level_folds val1
              (by omega) hrows ⟨mu.val, by omega, by
                show val1.val.length ≤ _
                omega, by omega⟩
            rust_steps [Multilinear.branch_ok rows, Transcript.checked_spec t6]
            rw [ite_eq_left hc6]
            rust_steps [Library.vec_deref rows, Library.vec_deref val1, hb]
            by_cases hbb : b = true
            · replace hW := fun o' ↦ (hW o').trans
                (iff_left_eq (runV_require_bind_pos (hbv.symm.trans hbb)))
              obtain ⟨nones2, hnones2, hnones2v⟩ := Library.from_elem
                (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) option_clone
                core.option.Option.None mu
              have hg6 : t6.sponge.ground = none := by rw [hsp6]; exact hg5 (by omega)
              obtain ⟨r5, t7, hr5, hwf7, hc7, hg7, hres7⟩ := Transcript.sumcheck_spec roots t6
                folded 3#usize nones2 hwf6 hg6 (by
                  intro e he
                  rw [hnones2v] at he
                  rw [List.eq_of_mem_replicate he]
                  decide)
              have hnm2 : nones2.val.map (Option.map toE) = List.replicate mu.val none := by
                rw [hnones2v]; simp
              rw [hnm2] at hres7
              have hc7 : t7.checked = true := hc7.trans hc6
              rust_steps [Multilinear.require_true _ _ hbb, Multilinear.branch_ok (), hnones2,
                Library.vec_deref nones2, hr5]
              cases r5 with
              | Err err =>
                rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
                refine ⟨_, rfl, hwf7, hc7, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
                show _ = none
                exact (hW _).mpr (runV_none_bind hres7)
              | Ok val3 =>
                obtain ⟨tail, claim⟩ := val3
                have hres7 : runV (sumcheck (toE folded) 3 (List.replicate mu.val none))
                  (toVState roots t6) = some ((toEs tail, toE claim), toVState roots t7) := hres7
                have htl : tail.val.length = mu.val := by
                  have := runV_sumcheck_length _ _ _ hres7
                  simpa [toEs] using this
                replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres7])
                obtain ⟨point, hpoint, hpointv⟩ :=
                  Library.to_vec field.E.Insts.CoreCloneClone Multilinear.E.clone_eq v1
                obtain ⟨point1, hpoint1, hpoint1v⟩ := Library.extend_from_slice
                  field.E.Insts.CoreCloneClone Multilinear.E.clone_eq point tail (by
                    simp only [Slice.length]
                    rw [hpointv]
                    omega)
                have hp1l : point1.val.length = log_n.val := by
                  rw [hpoint1v, hpointv, List.length_append, hv1l, htl]
                  omega
                obtain ⟨i4, hi4, hi4'⟩ := Library.slice_index folds 0#usize (by
                  show 0 < folds.val.length
                  omega)
                have hi4v : i4.val = 6 := by
                  obtain ⟨-, -, -, h, -, -⟩ := toLevels_getElem folds.val log_inv_rates.val
                    queries_at.val 0 ⟨6, rate, q0⟩ (by rw [hrep, hhead]; rfl)
                  exact h i4 hi4'
                obtain ⟨weight, hweight, hweightv⟩ := terminal_weight_spec scales claims o.glued
                  point1 i4 hscales (by
                    show i4.val ≤ point1.val.length
                    omega) (by
                    intro c hc
                    show StackWeight.Fits c.1 point1.val.length
                    rw [hp1l]
                    exact hfit c hc) (by
                    intro g hg
                    obtain ⟨h1, h2⟩ := hinv.glued g hg
                    show _ ≤ point1.val.length ∧
                      GluedWeight.Fits g.weight (point1.val.length - _)
                    rw [hp1l]
                    exact ⟨by omega, h2⟩)
                obtain ⟨r6, hr6, hr6v⟩ := Multilinear.multilinear_eval_spec
                  field.E.Insts.CoreMarkerCopy
                  (core.convert.Into.Blanket (core.convert.From.Blanket field.E)) id
                  (fun _ ↦ rfl) val1 tail (fun _ ↦ by
                    show 2 ^ tail.val.length ≤ _
                    rw [htl]
                    omega)
                rw [ite_eq_left ⟨by
                  show tail.val.length < 64
                  omega, by
                  show val1.val.length = 2 ^ tail.val.length
                  rw [htl, hval1l]⟩] at hr6v
                obtain ⟨val4, rfl, hval4v⟩ := hr6v
                obtain ⟨terminal, hterminal, hterminalv⟩ := E.mul_spec weight val4
                rust_steps [Multilinear.branch_ok (tail, claim), Transcript.checked_spec t7]
                rw [ite_eq_left hc7]
                rust_steps [Library.vec_deref v1, hpoint, Library.vec_deref tail, hpoint1,
                  Library.vec_deref o.glued, Library.vec_deref point1, hi4, hweight, hr6,
                  Multilinear.branch_ok val4, hterminal, E.eq_spec terminal claim]
                have hptS : (toWhirState o).alphas ++ toEs level_folds ++ toEs tail =
                    point1.val.map toE := by
                  simp [toWhirState, toEs, hpoint1v, hpointv, hv1v]
                have hcond : (toWhirState o).glued.foldl (fun weight glued ↦ weight +
                    glued.scalar * glued.weightAt ((point1.val.map toE).drop glued.foldStart))
                    (stackedBasis (scales.val.map toE) (toStackClaims claims.val)
                      ((point1.val.map toE).drop 6 ++ (point1.val.map toE).take 6)) *
                    multilinearEval (toEs val1) (toEs tail) = toE terminal := by
                  rw [hterminalv, hweightv, hval4v, hi4v]
                  rfl
                by_cases hE : toE terminal = toE claim
                · rust_steps [Multilinear.require_true _ _ (decide_eq_true hE),
                    Multilinear.branch_ok ()]
                  refine ⟨_, rfl, hwf7, hc7, fun _ ↦ ⟨fun _ ↦ rfl, ?_⟩, nofun⟩
                  show _ = some _
                  refine (hW _).mpr ?_
                  rw [runV_require, hptS, hlaneF]
                  exact (ite_eq_left (hcond.trans hE)).trans rfl
                · rust_steps [Multilinear.require_false _ _ (decide_eq_false hE),
                    Multilinear.branch_err _, Multilinear.from_residual_err _ _]
                  refine ⟨_, rfl, hwf7, hc7, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
                  show _ = none
                  refine (hW _).mpr ?_
                  rw [runV_require, hptS, hlaneF]
                  exact ite_eq_right (fun h ↦ hE (hcond.symm.trans h))
            · rust_steps [Multilinear.require_false _ _ (Bool.eq_false_of_ne_true hbb),
                Multilinear.branch_err _, Multilinear.from_residual_err _ _]
              refine ⟨_, rfl, hwf6, hc6, fun _ ↦ ⟨nofun, ?_⟩, nofun⟩
              show _ = none
              exact (hW _).mpr (runV_require_bind_neg (fun h ↦ hbb (hbv.trans h)))
    | cons next rest' =>
      have hne : ¬ level = i1 := by
        rw [UScalar.eq_equiv, hi1v', hclen]
        simp only [List.length_cons]
        omega
      rw [ite_eq_right hne]
      have hW : ∀ o', runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
          evaluateBasis level.val (lv :: next :: rest') (toWhirState o)) (toVState roots t) = o' ↔
          runV ((fun p : List E × E ↦ VerifierProgram.readCommitment
            (levelHeight (log_n.val - ((toWhirState o).alphas ++ p.1).length) next)
            (3 * 2 ^ next.fold) (3 * 2 ^ next.fold) >>= fun _ ↦
          VerifierProgram.sampleChallenges (log_n.val - ((toWhirState o).alphas ++ p.1).length) >>=
            fun oodPoint ↦
          VerifierProgram.readScalar >>= fun oodValue ↦
          VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
          sampleQueries (log_n.val - ((toWhirState o).alphas ++ p.1).length + lv.logInvRate)
            lv.queries >>= fun queries ↦
          VerifierProgram.sampleChallenge >>= fun lam ↦
          VerifierProgram.queryOpenings level.val queries >>= fun words ↦
          whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis (level.val + 1)
            (next :: rest')
            (glueLevel { toWhirState o with
                claim := p.2, alphas := (toWhirState o).alphas ++ p.1 } lam
              (log_n.val - ((toWhirState o).alphas ++ p.1).length) oodPoint oodValue queries
              (powers lam queries.length)
              (sumE (List.zipWith (fun row queryWeight ↦
                queryWeight * foldRow (lanesOf level.val row) p.1) words
                (powers lam queries.length))))) (toEs level_folds, toE folded))
            (toVState roots t2) = o' := by
        intro o'
        rw [whirLevels_next, runV_some_bind hS]
      simp only [hmuS] at hW
      obtain ⟨r1, t3, hr1, hwf3, hc3, hg3, hres1⟩ := Transcript.next_digest_spec roots t2
        (levelHeight mu.val next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold) hwf2 hg2
      have hc3 : t3.checked = true := hc3.trans hc2
      rust_steps [hr1]
      cases r1 with
      | Err err =>
        rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
        refine ⟨_, rfl, hwf3, hc3, nofun, fun _ _ _ ↦ ?_⟩
        exact (hW _).mpr (runV_none_bind hres1)
      | Ok val1 =>
        have hres1 : runV (VerifierProgram.readCommitment (levelHeight mu.val next)
            (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)) (toVState roots t2) =
            some ((), toVState (roots ++ [(toDigest val1, levelHeight mu.val next,
              3 * 2 ^ next.fold, 3 * 2 ^ next.fold)]) t3) := hres1
        generalize hroots1 : roots ++ [(toDigest val1, levelHeight mu.val next, 3 * 2 ^ next.fold,
          3 * 2 ^ next.fold)] = roots1 at hres1
        replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres1])
        obtain ⟨ood, t4, hood, hwf4, hc4, hg4, -, hrun4⟩ :=
          Transcript.samples_spec roots1 t3 mu hwf3
        have hoodl : ood.val.length = mu.val := by
          have := runV_sampleChallenges_length _ hrun4
          simpa [toEs] using this
        replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hrun4])
        obtain ⟨r2, t5, hr2, hwf5, hc5, hg5, hres5⟩ :=
          Transcript.next_scalar_spec roots1 t4 hwf4 (hg4 hg3)
        have hc5 : t5.checked = true := hc5.trans (hc4.trans hc3)
        rust_steps [Multilinear.branch_ok val1, hood, hr2]
        cases r2 with
        | Err err =>
          rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
          refine ⟨_, rfl, hwf5, hc5, nofun, fun _ _ _ ↦ ?_⟩
          exact (hW _).mpr (runV_none_bind hres5)
        | Ok val2 =>
          have hres5 : runV VerifierProgram.readScalar (toVState roots1 t4) =
            some (toE val2, toVState roots1 t5) := hres5
          replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres5])
          obtain ⟨r3, t6, hr3, hwf6, hc6, hres6⟩ := Transcript.grind_check_spec roots1 t5
            whir.QUERY_GRINDING_BITS hwf5 hg5 hc5
          rw [grinding_bits] at hres6
          have hc6 : t6.checked = true := hc6.trans hc5
          rust_steps [Multilinear.branch_ok val2, hr3]
          cases r3 with
          | Err err =>
            rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
            refine ⟨_, rfl, hwf6, hc6, nofun, fun _ _ _ ↦ ?_⟩
            exact (hW _).mpr (runV_none_bind hres6)
          | Ok u =>
            have hres6 : runV (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
              (toVState roots1 t5) = some ((), toVState roots1 t6) := hres6
            replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres6])
            obtain ⟨queries, t7, hq, hwf7, hc7, hread7, -, -, hg7, hql, hrun7⟩ :=
              sample_queries_spec roots1 t6 depth qc hwf6 hd hd'
            rw [hdepthv, hrtv, hqcv] at hrun7
            replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hrun7])
            obtain ⟨lam, t8, hlam, hwf8, hc8, hg8, hrun8⟩ :=
              Transcript.sample_spec roots1 t7 hwf7
            have hc8 : t8.checked = true := hc8.trans (hc7.trans hc6)
            replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hrun8])
            obtain ⟨qw, hqw, hqwv⟩ := powers_spec lam (Slice.len queries)
            have hopen8 : t8.read.openings.val.length = t.read.openings.val.length := by
              rw [openings_step NoQuery.sampleChallenge hrun8, hread7,
                openings_step (NoQuery.grindProofOfWork _) hres6,
                openings_step NoQuery.readScalar hres5,
                openings_step (NoQuery.sampleChallenges _) hrun4,
                openings_step (NoQuery.readCommitment _ _ _) hres1,
                openings_step (NoQuery.sumcheck _ _ _) hS]
            have hopen := hinv.openings
            have hroot1 : roots1[level.val]? =
                some (toDigest o.root, depth.val, rw0.val, rw1.val) := by
              rw [← hroots1, List.getElem?_append_left (by
                have := hinv.roots_length
                omega)]
              exact hroot
            obtain ⟨r4, t9, hr4, hwf9, hc9, hsp9, hres9⟩ := Transcript.merkle_spec roots1 level.val
              t8 o.root depth queries rw1 rw0 hwf8 hc8 hrowle (by omega) (by omega) (by
                simp only [Slice.length] at hql ⊢
                omega) (by
                show t8.read.openings.val.length < Usize.max
                omega) hroot1
            have hc9 : t9.checked = true := hc9.trans hc8
            rust_steps [Multilinear.branch_ok u, hqc, hq, hlam, Library.vec_len queries, hqw,
              Library.vec_deref queries, hr4]
            cases r4 with
            | Err err =>
              rust_steps [Multilinear.branch_err err, Multilinear.from_residual_err _ err]
              refine ⟨_, rfl, hwf9, hc9, nofun, fun _ _ _ ↦ ?_⟩
              exact (hW _).mpr (runV_none_bind hres9)
            | Ok rows =>
              have hres9 : runV (VerifierProgram.queryOpenings level.val (toQueries queries.val))
                (toVState roots1 t8) = some (toRows rows, toVState roots1 t9) := hres9
              obtain ⟨hrl, hrw, hop9⟩ := runV_queryOpenings hres9
                (show (toVState roots1 t8).roots[level.val]? = _ from hroot1) hrowle
              replace hW := fun o' ↦ (hW o').trans (by rw [runV_some_bind hres9])
              have hrows : ∀ row ∈ rows.val.take qw.length,
                  (lanesOf level.val (toRow row)).length / 2 ^ level_folds.length = 1 := by
                intro row hrow
                have hlen := hrw (toRow row) (List.mem_map_of_mem (List.mem_of_mem_take hrow))
                show _ / 2 ^ level_folds.val.length = 1
                rw [hlfl]
                exact lanesOf_length _ _ _ (by rw [hlen, hrw0v])
              obtain ⟨batched, hbatched, hbatchedv⟩ :=
                batched_rows_spec level rows qw level_folds hrows
              obtain ⟨e, he, hev⟩ := E.mul_spec lam val2
              obtain ⟨folded1, hfolded1, hfolded1v⟩ := E.add_assign_spec folded e
              have hgl := hinv.glued_length
              have hcl6 := facts.length_le
              obtain ⟨v2, hv2, hv2v⟩ := Loops.vec_push o.glued
                ({ scalar := lam, fold_start := Slice.len v1,
                   weight := whir.GluedWeight.Ood ood } : whir.GluedClaim) (by
                  show o.glued.val.length < Usize.max
                  omega)
              obtain ⟨lam2, hlam2, hlam2v⟩ := E.mul_spec lam lam
              obtain ⟨e1, he1, he1v⟩ := E.mul_spec lam2 batched
              obtain ⟨folded2, hfolded2, hfolded2v⟩ := E.add_assign_spec folded1 e1
              obtain ⟨v3, hv3, hv3v⟩ := Loops.vec_push v2
                ({ scalar := lam2, fold_start := Slice.len v1,
                   weight := whir.GluedWeight.Queries mu queries qw } : whir.GluedClaim) (by
                  show v2.val.length < Usize.max
                  rw [hv2v, List.length_append, List.length_singleton]
                  omega)
              rust_steps [Multilinear.branch_ok rows, Library.vec_deref rows,
                Library.vec_deref qw, hbatched, he, hfolded1, hv2, hlam2, he1, hfolded2, hv3]
              refine ⟨_, rfl, hwf9, hc9, nofun, fun next' rest'' heq ↦ ?_⟩
              refine ⟨roots1, hroots1 ▸ List.prefix_append _ _, ?_, ?_⟩
              · refine ⟨hwf9, hc9, by rw [hsp9]; exact hg8, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · have h9 : t9.read.openings.val.length = t8.read.openings.val.length + 1 := by
                    have := hop9
                    rwa [toVState_openings_length, toVState_openings_length] at this
                  show t9.read.openings.val.length + (config.length - (level.val + 1)) ≤ Usize.max
                  omega
                · show v1.val.length = _
                  rw [hv1l, hsum1, hfolds]
                · rw [← hroots1, List.length_append, hinv.roots_length]; rfl
                · intro level' hl'
                  have hnext : level' = next := by
                    have h := congrArg List.head? hdrop
                    simp only [List.head?_drop, List.head?_cons] at h
                    rw [hl'] at h
                    exact Option.some.inj h
                  subst hnext
                  rw [← hroots1, List.getElem?_append_right (by rw [hinv.roots_length]),
                    hinv.roots_length, Nat.sub_self]
                  show some (toDigest val1, levelHeight mu.val level', _, _) =
                    some (toDigest val1, levelHeight (log_n.val - v1.val.length) level',
                      if level.val + 1 = 0 then _ else _, if level.val + 1 = 0 then _ else _)
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), hmuv, hiv, hv1l]
                · show v3.val.length = 2 * (level.val + 1)
                  rw [hv3v, hv2v]
                  simp only [List.length_append, List.length_singleton]
                  omega
                · intro g hg
                  show g.fold_start.val ≤ v1.val.length ∧
                    GluedWeight.Fits g.weight (log_n.val - g.fold_start.val)
                  rw [hv3v, hv2v] at hg
                  simp only [List.mem_append, List.mem_singleton] at hg
                  rcases hg with (hg | rfl) | rfl
                  · obtain ⟨h1, h2⟩ := hinv.glued g hg
                    exact ⟨by omega, h2⟩
                  · refine ⟨by show (Slice.len v1).val ≤ _; omega, ?_⟩
                    show ood.val.length = log_n.val - (Slice.len v1).val
                    omega
                  · refine ⟨by show (Slice.len v1).val ≤ _; omega, ?_⟩
                    show mu.val < 64
                    omega
              · refine (hW _).mpr ?_
                refine congrArg (fun s ↦ runV (whirLevels _ _ _ _ _ s) _) ?_
                have hqw' : powers (toE lam) (toQueries queries.val).length = qw.val.map toE := by
                  rw [hqwv]; simp [toQueries]
                have hal : (toEs o.folds ++ toEs level_folds).length = (Slice.len v1).val := by
                  simp [toEs, hiv, hlfl]
                simp only [glueLevel, toWhirState, WhirState.mk.injEq, hqw']
                refine ⟨?_, ?_, ?_⟩
                · rw [hfolded2v, he1v, hlam2v, hfolded1v, hev, hbatchedv]; rfl
                · simp [toEs, hv1v]
                · rw [hv3v, hv2v, hal]
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                    List.cons_append, List.nil_append, toGlued, toGluedWeight, hlam2v]
                  rfl
/-- **`verify_level` at the final level** runs the statement's `whirLevels` on that level: `Ok`,
with the `finished` flag set, exactly when the statement's run accepts, with the same state. -/
theorem verify_level_final_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (folds log_inv_rates queries_at : Slice Std.Usize)
    (log_n lanes level : Std.Usize) (scales : Slice field.E)
    (claims : Slice (StackWeight × field.E)) (o : whir.Opening) (rate : Nat)
    (config : List Whir.Level) (lv : Whir.Level)
    (hcfg : Whir.ladder log_n.val rate = some config)
    (hrep : toLevels folds.val log_inv_rates.val queries_at.val = config)
    (hlen : folds.length = log_inv_rates.length ∧ queries_at.length = folds.length)
    (hlv : config.drop level.val = [lv]) (hlanes : lanes.val ≤ 64)
    (hscales : scales.length = claims.length)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 log_n.val)
    (hinv : LevelInv log_n.val lanes.val config level.val roots t o) :
    ∃ r t' o', whir.verify_level t folds log_inv_rates queries_at log_n lanes level scales claims
        o = ok (r, t', o') ∧
      Transcript.WF t' ∧ t'.checked = true ∧ (r = .Ok () → o'.finished = true) ∧
      Agrees (fun _ ↦ ()) roots r t'
        (runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
          (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) level.val [lv]
          (toWhirState o)) (toVState roots t)) := by
  obtain ⟨⟨r, t', o'⟩, he, hwf, hc, hfin, -⟩ := verify_level_run roots t folds log_inv_rates
    queries_at log_n lanes level scales claims o rate config lv []
    (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) hcfg hrep hlen hlv hlanes
    (fun _ ↦ ⟨hscales, hfit, rfl⟩) hinv
  exact ⟨r, t', o', he, hwf, hc, (hfin rfl).1, (hfin rfl).2⟩

/-- **`verify_level` before the final level** runs the statement's `whirLevels` up to the next
level: `Ok` with the loop's invariant at the next level, the statement's run from this level
being its run from the next on what the Rust leaves; an error exactly where the statement's run
rejects within this level. -/
theorem verify_level_next_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (folds log_inv_rates queries_at : Slice Std.Usize)
    (log_n lanes level : Std.Usize) (scales : Slice field.E)
    (claims : Slice (StackWeight × field.E)) (o : whir.Opening) (rate : Nat)
    (config : List Whir.Level) (lv next : Whir.Level) (rest : List Whir.Level)
    (hcfg : Whir.ladder log_n.val rate = some config)
    (hrep : toLevels folds.val log_inv_rates.val queries_at.val = config)
    (hlen : folds.length = log_inv_rates.length ∧ queries_at.length = folds.length)
    (hlv : config.drop level.val = lv :: next :: rest) (hlanes : lanes.val ≤ 64)
    (hinv : LevelInv log_n.val lanes.val config level.val roots t o)
    (evaluateBasis : List E → E) :
    ∃ r t' o', whir.verify_level t folds log_inv_rates queries_at log_n lanes level scales claims
        o = ok (r, t', o') ∧ Transcript.WF t' ∧ t'.checked = true ∧
      match r with
      | .Ok _ => ∃ roots', roots <+: roots' ∧
          LevelInv log_n.val lanes.val config (level.val + 1) roots' t' o' ∧
          runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
            level.val (lv :: next :: rest) (toWhirState o)) (toVState roots t) =
          runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
            (level.val + 1) (next :: rest) (toWhirState o')) (toVState roots' t')
      | .Err _ =>
          runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) evaluateBasis
            level.val (lv :: next :: rest) (toWhirState o)) (toVState roots t) = none := by
  obtain ⟨⟨r, t', o'⟩, he, hwf, hc, -, hnext⟩ := verify_level_run roots t folds log_inv_rates
    queries_at log_n lanes level scales claims o rate config lv (next :: rest) evaluateBasis hcfg
    hrep hlen hlv hlanes nofun hinv
  exact ⟨r, t', o', he, hwf, hc, hnext next rest rfl⟩

end VerifierProofs.Whir
