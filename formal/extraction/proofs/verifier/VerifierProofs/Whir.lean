import VerifierProofs.Whir.Level
import VerifierProofs.Whir.Run

/-!
# The WHIR opening: `crates/verifier/src/whir.rs`

`whir.rs` as extracted (after `patches/pre/13-whir-helpers-by-index.patch` and
`14-claim-weights-as-data.patch`) against the statement's WHIR opening
(`formal/Statement/Verifier/Whir.lean`), through the maps of `VerifierProofs/Whir/Defs.lean`.
One theorem per extracted function:

* `Whir/Config.lean`: `whir_queries`, `derive_config`, `level_shapes` (the ladder);
* `Whir/Subspace.lean`: `subspace_roots`, `Subspace::new`, `Subspace::at`, `novel_basis`,
  `novel_eval`, `induced_weight`;
* `Whir/Rows.lean`: `ext_row`, `lanes_of`, `fold_row`, `batched_rows`, `final_queries_hold`;
* `Whir/Stack.lean`: `StackWeight::at`, `stacked_basis`, `GluedWeight::at`, `terminal_weight`;
* `Whir/Queries.lean`: `sample_queries`;
* `Whir/Level.lean`: `verify_level`;
* this file: `verify_whir`.

The statement has no replay, so the theorems that read the transcript are for `checked = true`,
as the transcript layer's are.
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

/-- The levels' loop from level `i`, under the loop's invariant: the statement's `whirLevels` from
that level. -/
theorem verify_whir_levels (log_n lanes : Std.Usize) (scales : Slice field.E)
    (claims : Slice (StackWeight × field.E)) (folds rates queries : alloc.vec.Vec Std.Usize)
    (levels : Std.Usize) (rate : Nat) (config : List Whir.Level)
    (hcfg : Whir.ladder log_n.val rate = some config)
    (hrep : toLevels folds.val rates.val queries.val = config)
    (hlen : folds.length = rates.length ∧ queries.length = folds.length)
    (hlevels : levels.val = config.length) (hlanes : lanes.val ≤ 64)
    (hscales : scales.length = claims.length)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 log_n.val) :
    ∀ (n : Nat) (i : Std.Usize) (roots : List (Digest256 × Nat × Nat × Nat))
      (t : transcript.Transcript) (o : whir.Opening), i.val + n + 1 = config.length →
      LevelInv log_n.val lanes.val config i.val roots t o →
      ∃ r t', whir.verify_whir_loop { start := i, «end» := levels } t log_n lanes scales claims
          folds rates queries o = ok (r, t') ∧
        Transcript.WF t' ∧ t'.checked = true ∧
        match r with
        | .Ok _ => ∃ roots', roots <+: roots' ∧
            runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
              (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) i.val
              (config.drop i.val) (toWhirState o)) (toVState roots t) =
              some ((), toVState roots' t')
        | .Err _ =>
            runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
              (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) i.val
              (config.drop i.val) (toWhirState o)) (toVState roots t) = none := by
  intro n
  induction n with
  | zero =>
    intro i roots t o hi hinv
    have hlt : i.val < levels.val := by omega
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i levels hlt
    obtain ⟨lv, hlv⟩ : ∃ lv, config.drop i.val = [lv] := by
      have hl : (config.drop i.val).length = 1 := by simp; omega
      match hd : config.drop i.val, hl with
      | [lv], _ => exact ⟨lv, rfl⟩
    obtain ⟨r, t', o', hr, hwf', hc', hfin, hagree⟩ := verify_level_final_spec roots t folds rates
      queries log_n lanes i scales claims o rate config lv hcfg hrep hlen hlv hlanes hscales hfit
      hinv
    rw [hlv]
    unfold whir.verify_whir_loop
    cases r with
    | Ok u =>
      have hnone := Keccak256Proofs.range_next_ge i' levels (by omega)
      refine ⟨.Ok (), t', ?_, hwf', hc', roots, List.prefix_refl _, hagree⟩
      have h1 : whir.verify_whir_loop.body log_n lanes scales claims folds rates queries
          { start := i, «end» := levels } t o =
          ok (.cont ({ start := i', «end» := levels }, t', o')) :=
        (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_deref folds) _).trans
          ((bind_of_eq (Library.vec_deref rates) _).trans
          ((bind_of_eq (Library.vec_deref queries) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_ok u) _).trans rfl)))))
      have h2 : whir.verify_whir_loop.body log_n lanes scales claims folds rates queries
          { start := i', «end» := levels } t' o' = ok (.done (.Ok (), t')) := by
        refine (bind_of_eq hnone _).trans ?_
        simp [hfin rfl]
      exact (Keccak256Proofs.Permutation.loop_cont _ _ _ h1).trans
        (Keccak256Proofs.Permutation.loop_done _ _ _ h2)
    | Err e =>
      refine ⟨.Err e, t', ?_, hwf', hc', hagree⟩
      have h1 : whir.verify_whir_loop.body log_n lanes scales claims folds rates queries
          { start := i, «end» := levels } t o = ok (.done (.Err e, t')) :=
        (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_deref folds) _).trans
          ((bind_of_eq (Library.vec_deref rates) _).trans
          ((bind_of_eq (Library.vec_deref queries) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_err e) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))))))
      exact Keccak256Proofs.Permutation.loop_done _ _ _ h1
  | succ n ih =>
    intro i roots t o hi hinv
    have hlt : i.val < levels.val := by omega
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i levels hlt
    obtain ⟨lv, next, rest, hlv⟩ : ∃ lv next rest, config.drop i.val = lv :: next :: rest := by
      have hl : 2 ≤ (config.drop i.val).length := by simp; omega
      match hd : config.drop i.val, hl with
      | lv :: next :: rest, _ => exact ⟨lv, next, rest, rfl⟩
    have hdrop : config.drop i'.val = next :: rest := by
      rw [hi', ← List.drop_drop, hlv]; rfl
    obtain ⟨r, t', o', hr, hwf', hc', hres⟩ := verify_level_next_spec roots t folds rates queries log_n lanes
      i scales claims o rate config lv next rest hcfg hrep hlen hlv hlanes hinv
      (stackedBasis (scales.val.map toE) (toStackClaims claims.val))
    rw [hlv]
    unfold whir.verify_whir_loop
    cases r with
    | Ok u =>
      obtain ⟨roots1, hpre1, hinv1, hrun1⟩ := hres
      obtain ⟨r2, t2, hr2, hwf2, hc2, hres2⟩ := ih i' roots1 t' o' (by omega) (hi' ▸ hinv1)
      have h1 : whir.verify_whir_loop.body log_n lanes scales claims folds rates queries
          { start := i, «end» := levels } t o =
          ok (.cont ({ start := i', «end» := levels }, t', o')) :=
        (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_deref folds) _).trans
          ((bind_of_eq (Library.vec_deref rates) _).trans
          ((bind_of_eq (Library.vec_deref queries) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_ok u) _).trans rfl)))))
      refine ⟨r2, t2, ?_, hwf2, hc2, ?_⟩
      · exact (Keccak256Proofs.Permutation.loop_cont _ _ _ h1).trans hr2
      · rw [hrun1, ← hi', ← hdrop]
        cases r2 with
        | Ok u2 =>
          obtain ⟨roots2, hpre2, hrun2⟩ := hres2
          exact ⟨roots2, hpre1.trans hpre2, hrun2⟩
        | Err e2 => exact hres2
    | Err e =>
      refine ⟨.Err e, t', ?_, hwf', hc', hres⟩
      · have h1 : whir.verify_whir_loop.body log_n lanes scales claims folds rates queries
            { start := i, «end» := levels } t o = ok (.done (.Err e, t')) :=
          (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_deref folds) _).trans
            ((bind_of_eq (Library.vec_deref rates) _).trans
            ((bind_of_eq (Library.vec_deref queries) _).trans ((bind_of_eq hr _).trans
            ((bind_of_eq (Multilinear.branch_err e) _).trans
            ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))))))
        exact Keccak256Proofs.Permutation.loop_done _ _ _ h1

/-- **`verify_whir`** runs the statement's `verifyWhir`: `Ok` exactly when the statement's run
accepts, the transcript left standing for the state it returns (with the roots the levels read
joined to the statement's), an error exactly where it rejects.

The root the Rust is given must be the statement's only commitment so far, with the shape
`commitStack` recorded (`hroots`, asked only where the ladder exists); the Rust panics on more
than 64 lanes a leaf (`hlanes`); each level records an opening (`hopenings`, at most six levels);
`dot` asserts as many scales as claims (`hscales`); and each claim's weight is evaluated at a
point of `log_n` coordinates (`hfit`). -/
theorem verify_whir_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (log_n lanes log_inv_rate : Std.Usize) (target : field.E)
    (root : hash.Digest) (scales : Slice field.E) (claims : Slice (StackWeight × field.E))
    (h : Transcript.WF t) (hc : t.checked = true) (hg : t.sponge.ground = none)
    (hroots : ∀ level rest, Whir.ladder log_n.val log_inv_rate.val = some (level :: rest) →
      roots = [(toDigest root, levelHeight log_n.val level, 2 ^ level.fold, lanes.val)])
    (hlanes : lanes.val ≤ 64) (hopenings : t.read.openings.length + 6 ≤ Usize.max)
    (hscales : scales.length = claims.length)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 log_n.val) :
    ∃ r t', whir.verify_whir t log_n lanes log_inv_rate target root scales claims = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = true ∧
      match r with
      | .Ok _ => ∃ roots', roots <+: roots' ∧
          runV (verifyWhir log_n.val log_inv_rate.val (toE target)
            (stackedBasis (scales.val.map toE) (toStackClaims claims.val))) (toVState roots t) =
            some ((), toVState roots' t')
      | .Err _ =>
          runV (verifyWhir log_n.val log_inv_rate.val (toE target)
            (stackedBasis (scales.val.map toE) (toStackClaims claims.val))) (toVState roots t) =
            none := by
  have hstmt : ∀ basis, verifyWhir log_n.val log_inv_rate.val (toE target) basis =
      (liftOption (Whir.ladder log_n.val log_inv_rate.val) >>= fun config ↦
        whirLevels log_n.val ((config.head?.map (·.fold)).getD 0) basis 0 config
          ⟨toE target, [], []⟩) := fun _ ↦ rfl
  obtain ⟨r, hr, hres⟩ := level_shapes_spec log_n log_inv_rate
  unfold whir.verify_whir
  cases r with
  | Err e =>
    refine ⟨.Err e, t, ?_, h, hc, ?_⟩
    · exact (bind_of_eq hr _).trans ((bind_of_eq (Multilinear.branch_err e) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))
    · show _ = none
      rw [hstmt, show Whir.ladder log_n.val log_inv_rate.val = none from hres]
      exact runV_none_bind (runV_fail _)
  | Ok val =>
    obtain ⟨folds, rates, queries⟩ := val
    obtain ⟨hl1, hl2, hladder⟩ := hres
    generalize hconfig : toLevels folds.val rates.val queries.val = config at hladder
    have hfacts := ladder_facts hladder
    obtain ⟨q0, rest, hhead⟩ := hfacts.head
    have hroots' := hroots _ _ (hhead ▸ hladder)
    have hcl : config.length = folds.val.length := by
      rw [← hconfig]; exact toLevels_length _ _ _ hl1 hl2
    obtain ⟨v, hv, hvv⟩ := Loops.vec_new field.E
    obtain ⟨v1, hv1, hv1v⟩ := Loops.vec_new whir.GluedClaim
    have hl1' : folds.val.length = rates.val.length := hl1
    have hlevels : core.Usize.Insts.CoreCmpOrd.min (Slice.len folds) (Slice.len rates) =
        ok (Slice.len folds) := by
      rw [Keccak256Proofs.Hasher.usize_min, ite_eq_left (by simp [hl1'])]
    have hlv : (Slice.len folds).val = config.length := by simp [hcl]
    have hinv : LevelInv log_n.val lanes.val config (0#usize).val roots t
        { claim := target, folds := v, glued := v1, root, finished := false } := by
      have h0 : (0#usize).val = 0 := rfl
      rw [h0]
      refine ⟨h, hc, hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := hfacts.length_le
        have hopen : t.read.openings.val.length + 6 ≤ Usize.max := hopenings
        omega
      · simp [hvv]
      · simp [hroots']
      · intro level hlevel
        rw [hhead] at hlevel
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlevel
        subst hlevel
        simp [hroots', rootShape, hvv]
      · simp [hv1v]
      · simp [hv1v]
    obtain ⟨r, t', hr', hwf', hc', hres'⟩ := verify_whir_levels log_n lanes scales claims folds
      rates queries (Slice.len folds) log_inv_rate.val config hladder hconfig ⟨hl1, hl2⟩ hlv hlanes hscales
      hfit (config.length - 1) 0#usize roots t _ (by
        have : 0 < config.length := by rw [hhead]; simp
        have h0 : (0#usize).val = 0 := rfl
        omega) hinv
    have hrun : runV (verifyWhir log_n.val log_inv_rate.val (toE target)
        (stackedBasis (scales.val.map toE) (toStackClaims claims.val))) (toVState roots t) =
        runV (whirLevels log_n.val ((config.head?.map (·.fold)).getD 0)
          (stackedBasis (scales.val.map toE) (toStackClaims claims.val)) (0#usize).val
          (config.drop (0#usize).val) (toWhirState
            { claim := target, folds := v, glued := v1, root, finished := false }))
          (toVState roots t) := by
      rw [hstmt, hladder]
      refine (runV_some_bind (runV_ret _ _)).trans ?_
      simp [toWhirState, toEs, hvv, hv1v]
    refine ⟨r, t', ?_, hwf', hc', ?_⟩
    · exact (bind_of_eq hr _).trans ((bind_of_eq (Multilinear.branch_ok _) _).trans
        ((bind_of_eq hv _).trans ((bind_of_eq hv1 _).trans
        ((bind_of_eq (Library.vec_len folds) _).trans ((bind_of_eq (Library.vec_len rates) _).trans
        ((bind_of_eq hlevels _).trans hr'))))))
    · rw [hrun]; exact hres'

end VerifierProofs.Whir
