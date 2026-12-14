import VerifierProofs.Whir
import VerifierProofs.Whir.Run
import VerifierProofs.FieldExtra
import Statement.Verifier.Lib

/-!
# The stacked opening: `read_ood`, `ColumnClaim::on_stack`, `verify_stacked_opening`

The stacked-opening part of `crates/verifier/src/lib.rs` and `bus.rs`'s `on_stack`, as extracted
(after `patches/pre/14-claim-weights-as-data.patch`), against the statement's `readOod`
(`formal/Statement/Verifier/Lib.lean`), `ColumnClaim.onStack`
(`formal/Statement/Verifier/Layout.lean`) and `verifyStackedOpening`
(`formal/Statement/Verifier/Whir.lean`). A Rust claim `(StackWeight, E)` stands for the
statement's `toStackClaim` of it (`VerifierProofs/Whir/Defs.lean`); `StackWeight::at` and
`stacked_basis` are `VerifierProofs/Whir/Stack.lean`'s.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs

/-- **`read_ood`** runs the statement's `readOod`; its claim's weight takes points of `vars`
coordinates. The scalar is absorbed, so no grind's challenge may wait. -/
theorem read_ood_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (vars : Std.Usize) (h : Transcript.WF t) (hg : t.sponge.ground = none) :
    ∃ r t', read_ood t vars = ok (r, t') ∧ Transcript.WF t' ∧ t'.checked = t.checked ∧
      t'.sponge.ground = none ∧ (∀ c, r = .Ok c → StackWeight.Fits c.1 vars.val) ∧
      Agrees toStackClaim roots r t' (runV (readOod vars.val) (toVState roots t)) := by
  obtain ⟨z, t2, hz, hwf2, hc2, hg2, -, hrun2⟩ := Transcript.samples_spec roots t vars h
  obtain ⟨r, t3, hr, hwf3, hc3, hg3, hagree⟩ :=
    Transcript.next_scalar_spec roots t2 hwf2 (hg2 hg)
  have hzl : z.length = vars.val := by
    have := Whir.runV_sampleChallenges_length _ hrun2
    simpa [toEs] using this
  have hood : readOod vars.val = (VerifierProgram.sampleChallenges vars.val >>= fun z ↦
      VerifierProgram.readScalar >>= fun value ↦ .ret (fun x ↦ eqEval z x, value)) := rfl
  have hrun : runV (readOod vars.val) (toVState roots t) =
      (runV VerifierProgram.readScalar (toVState roots t2)).bind fun r ↦
        some ((fun x ↦ eqEval (toEs z) x, r.1), r.2) := by
    rw [hood, Whir.runV_some_bind hrun2, runV_bind]
    simp only [runV_ret]
  unfold read_ood
  cases r with
  | Ok val =>
    refine ⟨.Ok (StackWeight.Eq z, val), t3, ?_, hwf3, hc3.trans hc2, hg3, ?_, ?_⟩
    · exact (bind_of_eq hz _).trans ((bind_of_eq hr _).trans
        ((bind_of_eq (Multilinear.branch_ok val) _).trans rfl))
    · rintro c ⟨rfl⟩
      exact hzl
    · show _ = some _
      rw [hrun, show runV VerifierProgram.readScalar (toVState roots t2) = _ from hagree]
      rfl
  | Err e =>
    refine ⟨.Err e, t3, ?_, hwf3, hc3.trans hc2, hg3, ?_, ?_⟩
    · exact (bind_of_eq hz _).trans ((bind_of_eq hr _).trans
        ((bind_of_eq (Multilinear.branch_err e) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl)))
    · rintro c ⟨⟩
    · show _ = none
      rw [hrun, show runV VerifierProgram.readScalar (toVState roots t2) = _ from hagree]
      rfl

/-- **`ColumnClaim::on_stack`** is the statement's `ColumnClaim.onStack`, for a layout with the
Rust's placements and stack size. The Rust indexes the placements by the claim's column, where
the statement takes a column past them for one nothing commits (`hcolumn`); and it builds the
stack's point (`Placement::stack_point`'s shifts and subtraction, and a point that fits a `Vec`,
`hplaced`). The weight takes
points of `stack_log` coordinates when the claim's point fills its placement's variables. -/
theorem on_stack_spec (c : bus.ColumnClaim)
    (placements : Slice (core.option.Option multilinear.Placement)) (stack_log : Std.Usize)
    (layout : Layout)
    (hplacements : layout.placements = placements.val.map (Option.map Multilinear.toPlacement))
    (hstack : layout.stackLog = stack_log.val) (hcolumn : c.column.val < placements.length)
    (hplaced : ∀ p, placements.val[c.column.val]? = some (some p) →
      p.variables.val < 64 ∧ p.variables.val ≤ stack_log.val ∧
        stack_log.val - p.variables.val ≤ 64 ∧
        c.point.length + (stack_log.val - p.variables.val) ≤ Usize.max) :
    ∃ r, bus.ColumnClaim.on_stack c placements stack_log = ok r ∧
      Option.map toStackClaim r =
        ColumnClaim.onStack ⟨c.column.val, toEs c.point, toE c.value⟩ layout ∧
      ∀ p claim, placements.val[c.column.val]? = some (some p) → r = some claim →
        c.point.length = p.variables.val → StackWeight.Fits claim.1 stack_log.val := by
  obtain ⟨o, ho, hov⟩ := Library.slice_index placements c.column hcolumn
  unfold bus.ColumnClaim.on_stack
  refine Library.bind_exists ho ?_
  cases o with
  | none =>
    refine ⟨none, ?_, ?_, ?_⟩
    · exact (bind_of_eq (v := core.ops.control_flow.ControlFlow.Break none) rfl _).trans rfl
    · simp [ColumnClaim.onStack, hplacements, hov]
    · rintro p claim - ⟨⟩
  | some p =>
    obtain ⟨hv, hle, hw, hlen⟩ := hplaced p hov
    obtain ⟨point, hpoint, hpointv⟩ :=
      Multilinear.Placement.stack_point_spec p c.point stack_log hv hle hw hlen
    refine ⟨some (StackWeight.Eq point, c.value), ?_, ?_, ?_⟩
    · exact (bind_of_eq (v := core.ops.control_flow.ControlFlow.Continue p) rfl _).trans
        ((bind_of_eq (Library.vec_deref c.point) _).trans ((bind_of_eq hpoint _).trans rfl))
    · simp only [ColumnClaim.onStack, hplacements, List.getD_eq_getElem?_getD, List.getElem?_map,
        hov, Option.map_some, Option.getD_some, hstack]
      show some (toStackClaim (StackWeight.Eq point, c.value)) = _
      simp only [toStackClaim, toWeight, toEs, hpointv]
    · rintro p' claim hp' ⟨rfl⟩ hcp
      rw [hov] at hp'
      cases hp'
      show point.length = stack_log.val
      have := congrArg List.length hpointv
      simp only [List.length_map, Placement.stackPoint, List.length_append, selectorPoint,
        List.length_range, Multilinear.toPlacement] at this
      simp only [Slice.length] at hcp ⊢
      omega

/-- The statement's `powersFrom` returns `n` powers. -/
theorem powersFrom_length (acc base : E) : ∀ n, (powersFrom acc base n).length = n
  | 0 => rfl
  | n + 1 => by rw [powersFrom, List.length_cons, powersFrom_length]

theorem MAX_STACKED_CLAIMS_val : MAX_STACKED_CLAIMS.val = 512 := by
  unfold MAX_STACKED_CLAIMS
  rfl

/-- The claims' values, collected by index. -/
theorem stacked_values (claims : Slice (StackWeight × field.E)) (v0 : alloc.vec.Vec field.E)
    (hv0 : v0.val = []) :
    ∃ values : alloc.vec.Vec field.E,
      verify_stacked_opening_loop { start := 0#usize, «end» := Slice.len claims } claims v0 =
        ok values ∧ values.val = claims.val.map (·.2) := by
  unfold verify_stacked_opening_loop
  refine Loops.range_loop _ (Slice.len claims)
    (fun i (acc : alloc.vec.Vec field.E) ↦ acc.val = (claims.val.take i).map (·.2)) _ ?_ ?_
    0#usize v0 (by scalar_tac) (by simp [hv0])
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : claims.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len claims) hi
    obtain ⟨c, hc, hcv⟩ := Library.slice_index claims i (by simpa using hi)
    have hi2 : i.val < claims.val.length := by simpa using hi
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc c.2 (by
      have := claims.property
      simp [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans ((bind_of_eq hpush _).trans rfl))
    · rw [hacc', hinv, hi', List.take_add_one]
      simp [hcv]

/-- **`verify_stacked_opening`** runs the statement's `verifyStackedOpening`: `Ok` exactly when
the statement's run accepts, the transcript left standing for the state it returns (with the
roots the opening's levels read joined to the statement's), an error exactly where it rejects.

The hypotheses are `verify_whir`'s: the root is the statement's only commitment so far, with the
shape `commitStack` recorded; at most 64 lanes a leaf; room for six openings; and each claim's
weight takes points of `stack_log` coordinates. -/
theorem verify_stacked_opening_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (root : hash.Digest) (stack_log lanes log_inv_rate : Std.Usize)
    (claims : Slice (StackWeight × field.E)) (h : Transcript.WF t) (hc : t.checked = true)
    (hroots : ∀ level rest, Whir.ladder stack_log.val log_inv_rate.val = some (level :: rest) →
      roots = [(toDigest root, levelHeight stack_log.val level, 2 ^ level.fold, lanes.val)])
    (hlanes : lanes.val ≤ 64) (hopenings : t.read.openings.length + 6 ≤ Usize.max)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 stack_log.val) :
    ∃ r t', verify_stacked_opening t root stack_log lanes log_inv_rate claims = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = true ∧
      match r with
      | .Ok _ => ∃ roots', roots <+: roots' ∧
          runV (verifyStackedOpening stack_log.val log_inv_rate.val (toStackClaims claims.val))
            (toVState roots t) = some ((), toVState roots' t')
      | .Err _ =>
          runV (verifyStackedOpening stack_log.val log_inv_rate.val (toStackClaims claims.val))
            (toVState roots t) = none := by
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new field.E
  obtain ⟨values, hvalues, hvaluesv⟩ := stacked_values claims v0 hv0v
  have hstmt : verifyStackedOpening stack_log.val log_inv_rate.val (toStackClaims claims.val) =
      (VerifierProgram.require ((toStackClaims claims.val).length ≤ maxStackedClaims) >>= fun _ ↦
        VerifierProgram.sampleChallenge >>= fun c ↦
        verifyWhir stack_log.val log_inv_rate.val
          (dot (powers c (toStackClaims claims.val).length) ((toStackClaims claims.val).map (·.2)))
          (stackedBasis (powers c (toStackClaims claims.val).length)
            (toStackClaims claims.val))) := rfl
  have hlen : (toStackClaims claims.val).length = claims.val.length := by simp [toStackClaims]
  have hpre : ∀ {k : alloc.vec.Vec field.E → Std.Usize →
      RustM ((core.result.Result Unit VerifierError) × transcript.Transcript)},
      (do
        let i ← core.slice.Slice.len claims
        let values ← alloc.vec.Vec.with_capacity field.E i
        let values1 ← verify_stacked_opening_loop { start := 0#usize, «end» := i } claims values
        let i1 ← core.slice.Slice.len claims
        k values1 i1) = k values (Slice.len claims) := fun {k} ↦
    (bind_of_eq (Library.slice_len claims) _).trans ((bind_of_eq hv0 _).trans
      ((bind_of_eq hvalues _).trans (bind_of_eq (Library.slice_len claims) _)))
  unfold verify_stacked_opening
  by_cases hcount : claims.val.length ≤ 512
  · have hle : Slice.len claims ≤ MAX_STACKED_CLAIMS := by
      rw [UScalar.le_equiv, MAX_STACKED_CLAIMS_val]; simpa using hcount
    obtain ⟨e, t2, he, hwf2, hc2, hg2, hrun2⟩ := Transcript.sample_spec roots t h
    obtain ⟨scales, hscales, hscalesv⟩ := powers_spec e (Slice.len claims)
    have hscalesl : scales.length = claims.length := by
      have := congrArg List.length hscalesv
      simpa [powers, powersFrom_length, Slice.length] using this
    obtain ⟨target, htarget, htargetv⟩ := Multilinear.dot_spec scales values (by
      simp only [Slice.length, hvaluesv, List.length_map] at hscalesl ⊢
      exact hscalesl)
    have hopen2 : t2.read.openings.length + 6 ≤ Usize.max := by
      have := Whir.runV_openings Whir.NoQuery.sampleChallenge hrun2
      have := congrArg List.length this
      rw [Whir.toVState_openings_length, Whir.toVState_openings_length] at this
      omega
    obtain ⟨r, t', hr, hwf', hc', hres⟩ := Whir.verify_whir_spec roots t2 stack_log lanes
      log_inv_rate target root scales claims hwf2 (hc2.trans hc) hg2 hroots hlanes hopen2
      hscalesl hfit
    have hrun : runV (verifyStackedOpening stack_log.val log_inv_rate.val
        (toStackClaims claims.val)) (toVState roots t) =
        runV (verifyWhir stack_log.val log_inv_rate.val (toE target)
          (stackedBasis (scales.val.map toE) (toStackClaims claims.val))) (toVState roots t2) := by
      rw [hstmt, Whir.runV_some_bind (by
        rw [Whir.runV_require, ite_eq_left (by rw [hlen]; exact hcount)]), Whir.runV_some_bind hrun2,
        htargetv, hscalesv, hlen, hvaluesv]
      simp [toStackClaims, toStackClaim, List.map_map, Function.comp_def]
    refine ⟨r, t', ?_, hwf', hc', ?_⟩
    · refine hpre.trans ?_
      exact (bind_of_eq (Multilinear.require_true _ _ (decide_eq_true hle)) _).trans
        ((bind_of_eq (Multilinear.branch_ok ()) _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hscales _).trans ((bind_of_eq (Library.vec_deref scales) _).trans
        ((bind_of_eq (Library.vec_deref values) _).trans ((bind_of_eq htarget _).trans hr))))))
    · rw [hrun]; exact hres
  · have hle : ¬ Slice.len claims ≤ MAX_STACKED_CLAIMS := by
      rw [UScalar.le_equiv, MAX_STACKED_CLAIMS_val]; simpa using hcount
    refine ⟨.Err .StackedClaims, t, ?_, h, hc, ?_⟩
    · refine hpre.trans ?_
      exact (bind_of_eq (Multilinear.require_false _ _ (decide_eq_false hle)) _).trans
        ((bind_of_eq (Multilinear.branch_err _) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl))
    · show _ = none
      rw [hstmt, Whir.runV_none_bind (by
        rw [Whir.runV_require, ite_eq_right (by rw [hlen]; exact hcount)])]

end VerifierProofs
