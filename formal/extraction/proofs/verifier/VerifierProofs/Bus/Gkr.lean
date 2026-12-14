import VerifierProofs.Bus.Defs

/-!
# The bus's GKR: `products_of`, `children_at`, `read_children`, `gkr_step`, `verify_gkr_grand_products`

The batched GKR of `crates/verifier/src/bus.rs`, as extracted (after
`patches/pre/16-bus-loops-by-index.patch`), against the statement's `gkrStep`, `gkrLayers` and
`verifyGkrGrandProducts` (`formal/Statement/Verifier/Bus.lean`). None of it reaches an opaque
function.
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

/-- The inner loop of `products_of`: the product so far times the tree's children. -/
theorem products_inner (children : Slice (alloc.vec.Vec field.E)) (tree : Std.Usize)
    (c : alloc.vec.Vec field.E) (hc : children.val[tree.val]? = some c) (one : field.E) :
    ∃ p, bus.products_of_loop0_loop0 { start := 0#usize, «end» := Slice.len c } children tree
        one = ok p ∧ toE p = (toEs c).foldl (· * ·) (toE one) := by
  have htree : tree.val < children.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simpa [Slice.length] using hge)] at hc
    cases hc
  unfold bus.products_of_loop0_loop0
  refine Loops.range_loop _ (Slice.len c)
    (fun i (acc : field.E) ↦ toE acc = ((c.val.take i).map toE).foldl (· * ·) (toE one)) _ ?_ ?_
    0#usize one (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : c.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
      rfl
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len c) hi
    obtain ⟨c', hc', hc'v⟩ := Library.slice_index children tree htree
    rw [hc] at hc'v
    cases hc'v
    obtain ⟨e, he, hev⟩ := Library.vec_index c i (by simpa using hi)
    obtain ⟨acc', hmul, hacc'⟩ := E.mul_assign_spec acc e
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hc' _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hmul _).trans rfl)))
    · rw [hacc', hinv, hi', List.take_add_one, hev]
      simp

/-- `products_of`: each tree's children multiplied from one, the statement's `prodE`. -/
theorem products_of_spec (children : Slice (alloc.vec.Vec field.E)) :
    ∃ v, bus.products_of children = ok v ∧
      toEs v = children.val.map fun c ↦ prodE (toEs c) := by
  unfold bus.products_of
  rust_steps [Library.slice_len children, Whir.with_capacity_ok field.E _]
  unfold bus.products_of_loop0
  refine Loops.range_loop _ (Slice.len children)
    (fun i (acc : alloc.vec.Vec field.E) ↦
      toEs acc = (children.val.take i).map fun c ↦ prodE (toEs c)) _ ?_ ?_
    0#usize (Slice.new field.E) (by scalar_tac) (by simp [toEs])
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : children.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len children) hi
    obtain ⟨one, hone, honev⟩ := E.ONE_spec
    have hi2 : i.val < children.val.length := by simpa using hi
    obtain ⟨c, hc, hcv⟩ := Library.slice_index children i hi2
    obtain ⟨p, hp, hpv⟩ := products_inner children i c hcv one
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp [toEs] at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc p (by
      have := children.property
      simp [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hone _).trans ((bind_of_eq hc _).trans
        ((bind_of_eq (Library.vec_len c) _).trans ((bind_of_eq hp _).trans
        ((bind_of_eq hpush _).trans rfl)))))
    · have hinv' : acc.val.map toE = (children.val.take i.val).map fun c ↦ prodE (toEs c) := hinv
      show acc'.val.map toE = _
      rw [hacc', List.map_append, hinv', hi', List.take_add_one, hcv]
      simp [prodE, hpv, honev]

/-- `children_at`: each tree's children as a multilinear at `y`, where every tree has `2^|y|`
children (as `gkr_step` reads them). -/
theorem children_at_spec (children : Slice (alloc.vec.Vec field.E)) (y : Slice field.E)
    (hy : y.length < 64) (hfit : 2 ^ y.length ≤ Usize.max)
    (hsize : ∀ c ∈ children.val, c.length = 2 ^ y.length) :
    ∃ v, bus.children_at children y = ok (.Ok v) ∧
      toEs v = children.val.map fun c ↦ multilinearEval (toEs c) (toEs y) := by
  suffices hs : ∃ r, bus.children_at children y = ok r ∧ ∃ v, r = .Ok v ∧
      toEs v = children.val.map fun c ↦ multilinearEval (toEs c) (toEs y) by
    obtain ⟨_, hr, v, rfl, hv⟩ := hs
    exact ⟨v, hr, hv⟩
  unfold bus.children_at
  rust_steps [Library.slice_len children, Whir.with_capacity_ok field.E _]
  unfold bus.children_at_loop
  refine Loops.range_loop _ (Slice.len children)
    (fun i (acc : alloc.vec.Vec field.E) ↦
      toEs acc = (children.val.take i).map fun c ↦ multilinearEval (toEs c) (toEs y)) _ ?_ ?_
    0#usize (Slice.new field.E) (by scalar_tac) (by simp [toEs])
  · intro i acc hi hinv
    refine ⟨.Ok acc, ?_, acc, rfl, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : children.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len children) hi
    have hi2 : i.val < children.val.length := by simpa using hi
    obtain ⟨c, hc, hcv⟩ := Library.slice_index children i hi2
    obtain ⟨r, hr, hrv⟩ := Multilinear.multilinear_eval_spec field.E.Insts.CoreMarkerCopy
      (core.convert.Into.Blanket (core.convert.From.Blanket field.E)) id (fun _ ↦ rfl) c y
      (fun _ ↦ hfit)
    rw [ite_eq_left ⟨hy, hsize c (List.mem_of_getElem? hcv)⟩] at hrv
    obtain ⟨e, rfl, hev⟩ := hrv
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp [toEs] at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc e (by
      have := children.property
      simp [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans
        ((bind_of_eq (Library.vec_deref c) _).trans ((bind_of_eq hr _).trans
        ((bind_of_eq (Multilinear.branch_ok e) _).trans ((bind_of_eq hpush _).trans rfl)))))
    · have hinv' : acc.val.map toE =
          (children.val.take i.val).map fun c ↦ multilinearEval (toEs c) (toEs y) := hinv
      show acc'.val.map toE = _
      rw [hacc', List.map_append, hinv', hi', List.take_add_one, hcv]
      simp [hev, toEs]

/-- The statement's reads of the three trees' children, `count` each, as `gkrStep` makes them. -/
def readChildren (count : ℕ) : VerifierProgram (List (List E)) := do
  let child0 ← VerifierProgram.readScalars count
  let child1 ← VerifierProgram.readScalars count
  let child2 ← VerifierProgram.readScalars count
  return [child0, child1, child2]

theorem N_TREES_eq : bus.N_TREES = 3#usize := by
  unfold bus.N_TREES
  rfl

/-- `read_children`'s loop past the last tree: the children read. -/
theorem read_children_done (count i : Std.Usize) (t : transcript.Transcript)
    (ch : alloc.vec.Vec (alloc.vec.Vec field.E)) (hi : 3 ≤ i.val) :
    bus.read_children_loop { start := i, «end» := bus.N_TREES } t count ch = ok (.Ok ch, t) := by
  have hbody : bus.read_children_loop.body count { start := i, «end» := bus.N_TREES } t ch =
      ok (.done (.Ok ch, t)) :=
    (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by rw [N_TREES_eq]; exact hi)) _).trans rfl
  unfold bus.read_children_loop
  rw [loop.eq_def]
  simp only [hbody, Aeneas.Std.bind_ok]

/-- `read_children`'s loop at a tree whose read fails: the error. -/
theorem read_children_err (count i : Std.Usize) (t t2 : transcript.Transcript)
    (ch : alloc.vec.Vec (alloc.vec.Vec field.E)) (e : VerifierError) (hi : i.val < 3)
    (hread : transcript.Transcript.next_scalars t count = ok (.Err e, t2)) :
    bus.read_children_loop { start := i, «end» := bus.N_TREES } t count ch = ok (.Err e, t2) := by
  obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i bus.N_TREES (by
    rw [N_TREES_eq]; exact hi)
  have hbody : bus.read_children_loop.body count { start := i, «end» := bus.N_TREES } t ch =
      ok (.done (.Err e, t2)) :=
    (bind_of_eq hnext _).trans ((bind_of_eq hread _).trans
      ((bind_of_eq (Multilinear.branch_err e) _).trans
      ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl)))
  unfold bus.read_children_loop
  rw [loop.eq_def]
  simp only [hbody, Aeneas.Std.bind_ok]

/-- `read_children`'s loop at a tree whose read returns: on with the children joined to those
read. -/
theorem read_children_ok (count i : Std.Usize) (t t2 : transcript.Transcript)
    (ch v : alloc.vec.Vec (alloc.vec.Vec field.E)) (x : alloc.vec.Vec field.E) (hi : i.val < 3)
    (hread : transcript.Transcript.next_scalars t count = ok (.Ok x, t2))
    (hpush : alloc.vec.Vec.push ch x = ok v) :
    ∃ i' : Std.Usize, i'.val = i.val + 1 ∧
      bus.read_children_loop { start := i, «end» := bus.N_TREES } t count ch =
        bus.read_children_loop { start := i', «end» := bus.N_TREES } t2 count v := by
  obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i bus.N_TREES (by
    rw [N_TREES_eq]; exact hi)
  have hbody : bus.read_children_loop.body count { start := i, «end» := bus.N_TREES } t ch =
      ok (.cont ({ start := i', «end» := bus.N_TREES }, t2, v)) :=
    (bind_of_eq hnext _).trans ((bind_of_eq hread _).trans
      ((bind_of_eq (Multilinear.branch_ok x) _).trans ((bind_of_eq hpush _).trans rfl)))
  refine ⟨i', hi', ?_⟩
  unfold bus.read_children_loop
  rw [loop.eq_def]
  simp only [hbody, Aeneas.Std.bind_ok]

/-- The run of `readChildren`: three runs of `readScalars`. -/
theorem runV_readChildren (count : ℕ) (s : VerifierProgramState) :
    runV (readChildren count) s =
      (runV (VerifierProgram.readScalars count) s).bind fun r1 ↦
        (runV (VerifierProgram.readScalars count) r1.2).bind fun r2 ↦
          (runV (VerifierProgram.readScalars count) r2.2).bind fun r3 ↦
            some ([r1.1, r2.1, r3.1], r3.2) := by
  rw [show readChildren count = (VerifierProgram.readScalars count >>= fun c0 ↦
    VerifierProgram.readScalars count >>= fun c1 ↦
    VerifierProgram.readScalars count >>= fun c2 ↦ .ret [c0, c1, c2]) from rfl]
  simp only [runV_bind, runV_ret]

/-- **`read_children`** runs the statement's three `readScalars`. -/
theorem read_children_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) :
    ∃ r t', bus.read_children t count = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees (fun v : alloc.vec.Vec (alloc.vec.Vec field.E) ↦ v.val.map toEs) roots r t'
        (runV (readChildren count.val) (toVState roots t)) := by
  have hcap := Whir.with_capacity_ok (alloc.vec.Vec field.E) bus.N_TREES
  have hmax : (3 : ℕ) < Usize.max := by scalar_tac
  obtain ⟨r1, t1, h1, hwf1, hc1, hg1, ha1⟩ := Transcript.next_scalars_spec roots t count h hg
  unfold bus.read_children
  rw [runV_readChildren]
  cases r1 with
  | Err e =>
    refine ⟨.Err e, t1, ?_, hwf1, hc1, hg1, ?_⟩
    · exact (bind_of_eq hcap _).trans (read_children_err count 0#usize t t1 _ e (by simp) h1)
    · show _ = none
      rw [show runV _ _ = none from ha1]
      rfl
  | Ok x1 =>
    replace ha1 : runV _ _ = some _ := ha1
    obtain ⟨v1, hp1, hv1⟩ := Loops.vec_push (Slice.new (alloc.vec.Vec field.E)) x1 (by
      simpa [Slice.length] using by omega)
    obtain ⟨i1, hi1, hl1⟩ := read_children_ok count 0#usize t t1 _ v1 x1 (by simp) h1 hp1
    obtain ⟨r2, t2, h2, hwf2, hc2, hg2, ha2⟩ :=
      Transcript.next_scalars_spec roots t1 count hwf1 hg1
    cases r2 with
    | Err e =>
      refine ⟨.Err e, t2, ?_, hwf2, hc2.trans hc1, hg2, ?_⟩
      · exact (bind_of_eq hcap _).trans (hl1.trans
          (read_children_err count i1 t1 t2 _ e (by rw [hi1]; simp) h2))
      · show _ = none
        rw [ha1, Option.bind_some, show runV _ _ = none from ha2]
        rfl
    | Ok x2 =>
      replace ha2 : runV _ _ = some _ := ha2
      obtain ⟨v2, hp2, hv2⟩ := Loops.vec_push v1 x2 (by
        simp only [Slice.length, hv1]; simp; omega)
      obtain ⟨i2, hi2, hl2⟩ := read_children_ok count i1 t1 t2 _ v2 x2 (by rw [hi1]; simp) h2
        hp2
      obtain ⟨r3, t3, h3, hwf3, hc3, hg3, ha3⟩ :=
        Transcript.next_scalars_spec roots t2 count hwf2 hg2
      cases r3 with
      | Err e =>
        refine ⟨.Err e, t3, ?_, hwf3, hc3.trans (hc2.trans hc1), hg3, ?_⟩
        · exact (bind_of_eq hcap _).trans (hl1.trans (hl2.trans
            (read_children_err count i2 t2 t3 _ e (by rw [hi2, hi1]; simp) h3)))
        · show _ = none
          rw [ha1, Option.bind_some, ha2, Option.bind_some, show runV _ _ = none from ha3]
          rfl
      | Ok x3 =>
        replace ha3 : runV _ _ = some _ := ha3
        obtain ⟨v3, hp3, hv3⟩ := Loops.vec_push v2 x3 (by
          simp only [Slice.length, hv2, hv1]; simp; omega)
        obtain ⟨i3, hi3, hl3⟩ := read_children_ok count i2 t2 t3 _ v3 x3
          (by rw [hi2, hi1]; simp) h3 hp3
        refine ⟨.Ok v3, t3, ?_, hwf3, hc3.trans (hc2.trans hc1), hg3, ?_⟩
        · exact (bind_of_eq hcap _).trans (hl1.trans (hl2.trans (hl3.trans
            (read_children_done count i3 t3 v3 (by rw [hi3, hi2, hi1]; simp)))))
        · show _ = some _
          rw [ha1, Option.bind_some, ha2, Option.bind_some, ha3, Option.bind_some]
          show _ = some (List.map toEs v3.val, _)
          rw [hv3, hv2, hv1]
          rfl

/-- `some_each`: each coordinate in a `Some`. -/
theorem some_each_spec (point : Slice field.E) :
    ∃ v, multilinear.some_each point = ok v ∧ v.val = point.val.map some := by
  unfold multilinear.some_each
  rust_steps [Library.slice_len point, Whir.with_capacity_ok (core.option.Option field.E) _]
  unfold multilinear.some_each_loop
  refine Loops.range_loop _ (Slice.len point)
    (fun i (acc : alloc.vec.Vec (core.option.Option field.E)) ↦
      acc.val = (point.val.take i).map some) _ ?_ ?_
    0#usize (Slice.new _) (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : point.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len point) hi
    have hi2 : i.val < point.val.length := by simpa using hi
    obtain ⟨e, he, hev⟩ := Library.slice_index point i hi2
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc (some e) (by
      have := point.property
      simp [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hpush _).trans rfl))
    · rw [hacc', hinv, hi', List.take_add_one, hev]
      simp

/-- The statement's `readChildren` returns three trees' children, `count` each. -/
theorem runV_readChildren_length {count : ℕ} {s s' : VerifierProgramState} {l : List (List E)}
    (h : runV (readChildren count) s = some (l, s')) :
    l.length = 3 ∧ ∀ c ∈ l, c.length = count := by
  rw [runV_readChildren] at h
  cases h1 : runV (VerifierProgram.readScalars count) s with
  | none => simp [h1] at h
  | some r1 =>
    rw [h1, Option.bind_some] at h
    cases h2 : runV (VerifierProgram.readScalars count) r1.2 with
    | none => simp [h2] at h
    | some r2 =>
      rw [h2, Option.bind_some] at h
      cases h3 : runV (VerifierProgram.readScalars count) r2.2 with
      | none => simp [h3] at h
      | some r3 =>
        rw [h3, Option.bind_some] at h
        cases h
        have l1 := Whir.runV_readScalars_length count (l := r1.1) (s' := r1.2) h1
        have l2 := Whir.runV_readScalars_length count (l := r2.1) (s' := r2.2) h2
        have l3 := Whir.runV_readScalars_length count (l := r3.1) (s' := r3.2) h3
        simp [l1, l2, l3]

/-- The run of `gkrStep`, read by read. -/
theorem runV_gkrStep (step : ℕ) (st : GkrState) (s : VerifierProgramState) :
    runV (gkrStep step st) s =
      (runV VerifierProgram.sampleChallenge s).bind fun r0 ↦
        (runV (sumcheck (polyEval st.values r0.1) (2 ^ step + 1) (st.point.map some)) r0.2).bind
          fun r1 ↦ (runV (readChildren (2 ^ step)) r1.2).bind fun r2 ↦
            (runV (VerifierProgram.require (r1.1.2 = polyEval (r2.1.map prodE) r0.1)) r2.2).bind
              fun r3 ↦ (runV (VerifierProgram.sampleChallenges step) r3.2).bind fun r4 ↦
                some (⟨r2.1.map (multilinearEval · r4.1), r4.1 ++ r1.1.1⟩, r4.2) := by
  rw [show gkrStep step st = (VerifierProgram.sampleChallenge >>= fun combiner ↦
    sumcheck (polyEval st.values combiner) (2 ^ step + 1) (st.point.map some) >>= fun p ↦
    VerifierProgram.readScalars (2 ^ step) >>= fun child0 ↦
    VerifierProgram.readScalars (2 ^ step) >>= fun child1 ↦
    VerifierProgram.readScalars (2 ^ step) >>= fun child2 ↦
    VerifierProgram.require (p.2 = polyEval ([child0, child1, child2].map prodE) combiner) >>=
      fun _ ↦ VerifierProgram.sampleChallenges step >>= fun y ↦
    .ret ⟨[child0, child1, child2].map (multilinearEval · y), y ++ p.1⟩) from rfl]
  simp only [runV_bind, runV_ret, runV_readChildren, Option.bind_assoc, Option.bind_some]

/-- `gkr_step`, checked, runs the statement's `gkrStep`, and returns three values and a point
of `step` more coordinates. -/
theorem gkr_step_run (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (layer step : Std.Usize) (values point : Slice field.E) (h : Transcript.WF t)
    (hc : t.checked = true) (hstep : step.val ≤ 2)
    (hpoint : point.length + step.val ≤ Usize.max) :
    ∃ p : core.result.Result (alloc.vec.Vec field.E × alloc.vec.Vec field.E) VerifierError ×
        transcript.Transcript,
      bus.gkr_step layer step values point t = ok p ∧ Transcript.WF p.2 ∧
      p.2.checked = t.checked ∧ p.2.sponge.ground = none ∧
      (∀ a, p.1 = .Ok a → a.1.length = 3 ∧ a.2.length = step.val + point.length) ∧
      Agrees (fun p : alloc.vec.Vec field.E × alloc.vec.Vec field.E ↦
          (⟨toEs p.1, toEs p.2⟩ : GkrState)) roots p.1 p.2
        (runV (gkrStep step.val ⟨values.val.map toE, point.val.map toE⟩) (toVState roots t)) := by
  have hpow : 2 ^ step.val ≤ 4 := by
    calc 2 ^ step.val ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hstep
      _ = 4 := rfl
  have hmax : 5 ≤ Usize.max := by scalar_tac
  obtain ⟨combiner, t2, hsample, hwf2, hc2, hg2, hrun2⟩ := Transcript.sample_spec roots t h
  obtain ⟨claim, hclaim, hclaimv⟩ := Multilinear.poly_eval_spec values combiner
  obtain ⟨eqs, heqs, heqsv⟩ := some_each_spec point
  obtain ⟨i, hi, hiv⟩ := Library.usize_shl_one step (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add i 1#usize (by rw [hiv]; simp; omega)
  obtain ⟨r, t3, hsum, hwf3, hc3, hg3, hagree3⟩ := Transcript.sumcheck_spec roots t2 claim i1 eqs
    hwf2 hg2 (by
      intro e he
      rw [heqsv] at he
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
      rw [hi1v]; simp)
  have hi1v' : i1.val = 2 ^ step.val + 1 := by rw [hi1v, hiv]; rfl
  have heqs' : eqs.val.map (Option.map toE) = (point.val.map toE).map some := by
    rw [heqsv]; simp
  rw [hclaimv, hi1v', heqs'] at hagree3
  rw [runV_gkrStep, hrun2, Option.bind_some]
  unfold bus.gkr_step
  rust_steps [hsample, hclaim, heqs, hi, hi1, Library.vec_deref eqs, hsum]
  cases r with
  | Err e =>
    rust_steps [Multilinear.branch_err e]
    refine ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl, hwf3,
      hc3.trans hc2, hg3, ?_, ?_⟩
    · rintro a ⟨⟩
    · show _ = none
      rw [show runV _ _ = none from hagree3]
      rfl
  | Ok val =>
    obtain ⟨x, claim1⟩ := val
    replace hagree3 : runV _ _ = some _ := hagree3
    have hxl : x.length = point.length := by
      have := Whir.runV_sumcheck_length _ _ _ hagree3
      simpa [toEs, Slice.length] using this
    obtain ⟨r1, t4, hread, hwf4, hc4, hg4, hagree4⟩ := read_children_spec roots t3 i hwf3 hg3
    rw [hiv] at hagree4
    rw [hagree3, Option.bind_some]
    rust_steps [Multilinear.branch_ok (x, claim1), hread]
    cases r1 with
    | Err e =>
      rust_steps [Multilinear.branch_err e]
      refine ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl, hwf4,
        hc4.trans (hc3.trans hc2), hg4, ?_, ?_⟩
      · rintro a ⟨⟩
      · show _ = none
        rw [show runV _ _ = none from hagree4]
        rfl
    | Ok val1 =>
      replace hagree4 : runV _ _ = some _ := hagree4
      obtain ⟨hval1l, hval1s⟩ := runV_readChildren_length hagree4
      have hc4' : t4.checked = true := (hc4.trans (hc3.trans hc2)).trans hc
      obtain ⟨products, hproducts, hproductsv⟩ := products_of_spec val1
      obtain ⟨e, he, hev⟩ := Multilinear.poly_eval_spec products combiner
      have hprod : polyEval ((val1.val.map toEs).map prodE) (toE combiner) = toE e := by
        rw [hev]
        congr 1
        show _ = toEs products
        rw [hproductsv, List.map_map]
        rfl
      rw [hagree4, Option.bind_some, Whir.runV_require]
      rust_steps [Multilinear.branch_ok val1, Transcript.checked_spec t4]
      rw [ite_eq_left hc4']
      rust_steps [Library.vec_deref val1, hproducts, Library.vec_deref products, he,
        E.eq_spec claim1 e]
      by_cases heq : toE claim1 = toE e
      · obtain ⟨y, t5, hsamples, hwf5, hc5, hg5, -, hrun5⟩ :=
          Transcript.samples_spec roots t4 step hwf4
        have hyl : y.length = step.val := by
          have := Whir.runV_sampleChallenges_length _ hrun5
          simpa [toEs] using this
        obtain ⟨val2, hat, hatv⟩ := children_at_spec val1 y (by omega) (by rw [hyl]; omega) (by
          intro c hc
          have := hval1s (toEs c) (List.mem_map_of_mem hc)
          rw [hyl]
          simpa [toEs, Slice.length] using this)
        obtain ⟨y1, hext, hy1v⟩ := Library.extend_from_slice field.E.Insts.CoreCloneClone
          Multilinear.E.clone_eq y x (by rw [hyl, hxl]; omega)
        rust_steps [Multilinear.require_true _ _ (decide_eq_true heq), Multilinear.branch_ok (),
          hsamples, Library.vec_deref y, hat, Multilinear.branch_ok val2, Library.vec_deref x]
        refine ⟨_, (bind_of_eq hext _).trans rfl, hwf5, hc5.trans (hc4.trans (hc3.trans hc2)),
          hg5 hg4, ?_, ?_⟩
        · rintro a ⟨rfl⟩
          constructor
          · have := congrArg List.length hatv
            simp only [toEs, List.length_map] at this hval1l
            show val2.val.length = 3
            omega
          · have hyl' : y.val.length = step.val := hyl
            have hxl' : x.val.length = point.val.length := hxl
            show y1.val.length = step.val + point.val.length
            rw [hy1v, List.length_append, hyl', hxl']
        · show _ = some _
          rw [ite_eq_left (hprod.symm ▸ heq), Option.bind_some, hrun5, Option.bind_some]
          simp only [toEs, hy1v, List.map_append] at hatv ⊢
          rw [hatv, List.map_map]
          rfl
      · rust_steps [Multilinear.require_false _ _ (decide_eq_false heq), Multilinear.branch_err _]
        refine ⟨_, (bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl, hwf4,
          hc4.trans (hc3.trans hc2), hg4, ?_, ?_⟩
        · rintro a ⟨⟩
        · show _ = none
          rw [ite_eq_right (by rw [hprod]; exact heq)]
          rfl

theorem usize_mod_two (a : Std.Usize) : ∃ c : Std.Usize, a % 2#usize = ok c ∧ c.val = a.val % 2 := by
  have : a % 2#usize ⦃ c => c.val = a.val % 2 ⦄ := by step*
  exact WP.spec_imp_exists this

/-- The levels a step of the GKR walk takes with `n` left: one when `n` is odd, two otherwise. -/
def stepOf (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 2

theorem stepOf_le (n : ℕ) (hn : 0 < n) : 1 ≤ stepOf n ∧ stepOf n ≤ 2 ∧ stepOf n ≤ n := by
  unfold stepOf
  split <;> omega

/-- The statement's `gkrLayers` with levels left: a step, then the rest. -/
theorem gkrLayers_pos : ∀ (n : ℕ) (_ : 0 < n) (s : GkrState),
    gkrLayers n s = gkrStep (stepOf n) s >>= gkrLayers (n - stepOf n)
  | 1, _, _ => rfl
  | n + 2, _, s => by
    have hmod : (n + 2) % 2 = n % 2 := by omega
    rw [gkrLayers, stepOf, hmod]
    split
    · rfl
    · rfl

/-- The loop of `verify_gkr_grand_products` runs the statement's `gkrLayers` on the levels left. -/
theorem gkr_loop (roots : List (Digest256 × Nat × Nat × Nat)) (count : field.E) :
    ∀ (n : ℕ) (t : transcript.Transcript) (values point : alloc.vec.Vec field.E)
      (layer : Std.Usize), layer.val = n → Transcript.WF t → t.checked = true →
      t.sponge.ground = none → values.length = 3 → point.length + n ≤ Usize.max →
      ∃ p : core.result.Result (field.E × alloc.vec.Vec field.E × alloc.vec.Vec field.E)
          VerifierError × transcript.Transcript,
        bus.verify_gkr_grand_products_loop t count values point layer = ok p ∧
        Transcript.WF p.2 ∧ p.2.checked = true ∧ p.2.sponge.ground = none ∧
        (∀ a, p.1 = .Ok a → a.1 = count ∧ a.2.1.length = point.length + n ∧ a.2.2.length = 3) ∧
        Agrees (fun a : field.E × alloc.vec.Vec field.E × alloc.vec.Vec field.E ↦
            (⟨toEs a.2.2, toEs a.2.1⟩ : GkrState)) roots p.1 p.2
          (runV (gkrLayers n ⟨toEs values, toEs point⟩) (toVState roots t)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t values point layer hlayer hwf hc hg hvalues hpoint
    by_cases h0 : n = 0
    · subst h0
      have hgt : ¬ layer > 0#usize := by scalar_tac
      have hbody : bus.verify_gkr_grand_products_loop.body count t values point layer =
          ok (.done (.Ok (count, point, values), t)) := by
        unfold bus.verify_gkr_grand_products_loop.body
        rw [ite_eq_right hgt]
      refine ⟨(.Ok (count, point, values), t), ?_, hwf, hc, hg, ?_, ?_⟩
      · unfold bus.verify_gkr_grand_products_loop
        rw [loop.eq_def]
        simp only [hbody, Aeneas.Std.bind_ok]
      · rintro a ⟨rfl⟩
        exact ⟨rfl, rfl, hvalues⟩
      · show runV (gkrLayers 0 _) _ = some _
        rfl
    · have hn : 0 < n := Nat.pos_of_ne_zero h0
      obtain ⟨hs1, hs2, hsn⟩ := stepOf_le n hn
      have hgt : layer > 0#usize := by scalar_tac
      obtain ⟨i, hi, hiv⟩ := usize_mod_two layer
      obtain ⟨step, hstep, hstepv⟩ : ∃ u : Std.Usize,
          (if i = 1#usize then ok 1#usize else ok 2#usize : RustM Std.Usize) = ok u ∧
            u.val = stepOf n := by
        unfold stepOf
        by_cases hodd : n % 2 = 1
        · have h1 : i = 1#usize := by scalar_tac
          exact ⟨1#usize, by rw [ite_eq_left h1], by rw [ite_eq_left hodd]; rfl⟩
        · have h1 : ¬ i = 1#usize := by scalar_tac
          exact ⟨2#usize, by rw [ite_eq_right h1], by rw [ite_eq_right hodd]; rfl⟩
      obtain ⟨⟨r, t2⟩, hr, hwf2, hc2, hg2, hlen2, hagree2⟩ := gkr_step_run roots t layer step
        values point hwf hc (by omega) (by omega)
      have hrun : runV (gkrLayers n ⟨toEs values, toEs point⟩) (toVState roots t) =
          (runV (gkrStep step.val ⟨values.val.map toE, point.val.map toE⟩)
            (toVState roots t)).bind fun r ↦ runV (gkrLayers (n - stepOf n) r.1) r.2 := by
        rw [gkrLayers_pos n hn, runV_bind, hstepv]
        rfl
      cases r with
      | Err e =>
        have hbody : bus.verify_gkr_grand_products_loop.body count t values point layer =
            ok (.done (.Err e, t2)) := by
          unfold bus.verify_gkr_grand_products_loop.body
          rw [ite_eq_left hgt]
          exact (bind_of_eq hi _).trans ((bind_of_eq hstep _).trans
            ((bind_of_eq (Library.vec_deref values) _).trans
            ((bind_of_eq (Library.vec_deref point) _).trans ((bind_of_eq hr _).trans
            ((bind_of_eq (Multilinear.branch_err e) _).trans
            ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))))))
        refine ⟨(.Err e, t2), ?_, hwf2, hc2.trans hc, hg2, ?_, ?_⟩
        · unfold bus.verify_gkr_grand_products_loop
          rw [loop.eq_def]
          simp only [hbody, Aeneas.Std.bind_ok]
        · rintro a ⟨⟩
        · show _ = none
          rw [hrun, show runV _ _ = none from hagree2]
          rfl
      | Ok val =>
        obtain ⟨nv, np⟩ := val
        replace hagree2 : runV _ _ = some _ := hagree2
        obtain ⟨hnv, hnp⟩ := hlen2 (nv, np) rfl
        obtain ⟨layer1, hlayer1, hlayer1v⟩ := Multilinear.usize_sub layer step (by omega)
        have hbody : bus.verify_gkr_grand_products_loop.body count t values point layer =
            ok (.cont (t2, nv, np, layer1)) := by
          unfold bus.verify_gkr_grand_products_loop.body
          rw [ite_eq_left hgt]
          exact (bind_of_eq hi _).trans ((bind_of_eq hstep _).trans
            ((bind_of_eq (Library.vec_deref values) _).trans
            ((bind_of_eq (Library.vec_deref point) _).trans ((bind_of_eq hr _).trans
            ((bind_of_eq (Multilinear.branch_ok (nv, np)) _).trans
            ((bind_of_eq hlayer1 _).trans rfl))))))
        have hloop : bus.verify_gkr_grand_products_loop t count values point layer =
            bus.verify_gkr_grand_products_loop t2 count nv np layer1 := by
          unfold bus.verify_gkr_grand_products_loop
          rw [loop.eq_def]
          simp only [hbody, Aeneas.Std.bind_ok]
        have hnp' : np.length + (n - stepOf n) = point.length + n := by
          rw [hnp, hstepv]
          omega
        obtain ⟨p, hp, hwf', hc', hg', hlen', hagree'⟩ := ih (n - stepOf n) (by omega) t2 nv np
          layer1 (by omega) hwf2 (hc2.trans hc) hg2 hnv (by omega)
        refine ⟨p, hloop.trans hp, hwf', hc', hg', ?_, ?_⟩
        · intro a ha
          obtain ⟨h1, h2, h3⟩ := hlen' a ha
          exact ⟨h1, h2.trans hnp', h3⟩
        · rw [hrun, hagree2]
          exact hagree'

/-- **`gkr_step`**, checked, runs the statement's `gkrStep`. The Rust shifts `1usize` by `step`
(one or two) and appends the sumcheck's point to `y` (a point that fits a `Vec`). -/
theorem gkr_step_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (layer step : Std.Usize) (values point : Slice field.E) (h : Transcript.WF t)
    (hc : t.checked = true) (hstep : step.val ≤ 2)
    (hpoint : point.length + step.val ≤ Usize.max) :
    ∃ r t', bus.gkr_step layer step values point t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees (fun p : alloc.vec.Vec field.E × alloc.vec.Vec field.E ↦
          (⟨toEs p.1, toEs p.2⟩ : GkrState)) roots r t'
        (runV (gkrStep step.val ⟨values.val.map toE, point.val.map toE⟩) (toVState roots t)) := by
  obtain ⟨⟨r, t'⟩, hr, hwf, hc', hg, -, hagree⟩ :=
    gkr_step_run roots t layer step values point h hc hstep hpoint
  exact ⟨r, t', hr, hwf, hc', hg, hagree⟩

/-- **`verify_gkr_grand_products`**, checked, runs the statement's `verifyGkrGrandProducts`: the
count root, the point (of `depth` coordinates) and the three trees' values there. -/
theorem verify_gkr_grand_products_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (depth : Std.Usize) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hc : t.checked = true) :
    ∃ r t', bus.verify_gkr_grand_products depth t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      (∀ a, r = .Ok a → a.2.1.length = depth.val ∧ a.2.2.length = 3) ∧
      Agrees (fun a : field.E × alloc.vec.Vec field.E × alloc.vec.Vec field.E ↦
          (toE a.1, toEs a.2.1, toEs a.2.2)) roots r t'
        (runV (verifyGkrGrandProducts depth.val) (toVState roots t)) := by
  have hstmt : verifyGkrGrandProducts depth.val = (VerifierProgram.readScalar >>= fun shared ↦
      VerifierProgram.readScalar >>= fun count ↦
      gkrLayers depth.val ⟨[shared, shared, count], []⟩ >>= fun s ↦
      .ret (count, s.point, s.values)) := rfl
  obtain ⟨r1, t1, h1, hwf1, hc1, hg1, ha1⟩ := Transcript.next_scalar_spec roots t h hg
  rw [hstmt]
  unfold bus.verify_gkr_grand_products
  cases r1 with
  | Err e =>
    refine ⟨.Err e, t1, ?_, hwf1, hc1, hg1, ?_, ?_⟩
    · exact (bind_of_eq h1 _).trans ((bind_of_eq (Multilinear.branch_err e) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))
    · rintro a ⟨⟩
    · exact Whir.runV_none_bind ha1
  | Ok shared =>
    replace ha1 : runV _ _ = some _ := ha1
    obtain ⟨r2, t2, h2, hwf2, hc2, hg2, ha2⟩ := Transcript.next_scalar_spec roots t1 hwf1 hg1
    rw [Whir.runV_some_bind ha1]
    cases r2 with
    | Err e =>
      refine ⟨.Err e, t2, ?_, hwf2, hc2.trans hc1, hg2, ?_, ?_⟩
      · exact (bind_of_eq h1 _).trans ((bind_of_eq (Multilinear.branch_ok shared) _).trans
          ((bind_of_eq h2 _).trans ((bind_of_eq (Multilinear.branch_err e) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl))))
      · rintro a ⟨⟩
      · exact Whir.runV_none_bind ha2
    | Ok count =>
      replace ha2 : runV _ _ = some _ := ha2
      rw [Whir.runV_some_bind ha2]
      obtain ⟨point, hnew, hpointv⟩ := Loops.vec_new field.E
      let values : alloc.vec.Vec field.E :=
        Std.Array.to_slice (Array.make 3#usize [shared, shared, count] : Array field.E 3#usize)
      have hvaluesv : values.val = [shared, shared, count] := rfl
      obtain ⟨⟨r, t'⟩, hloop, hwf', hc', hg', hlen, hagree⟩ := gkr_loop roots count depth.val t2
        values point depth rfl hwf2 ((hc2.trans hc1).trans hc) hg2 rfl (by
          have := depth.hBounds
          simp only [Slice.length, hpointv, List.length_nil]
          scalar_tac)
      have hvals : (⟨[toE shared, toE shared, toE count], []⟩ : GkrState) =
          ⟨toEs values, toEs point⟩ := by
        simp only [toEs, hpointv, hvaluesv, List.map_cons, List.map_nil]
      rw [hvals]
      refine ⟨r, t', ?_, hwf', hc'.trans hc.symm, hg', ?_, ?_⟩
      · exact (bind_of_eq h1 _).trans ((bind_of_eq (Multilinear.branch_ok shared) _).trans
          ((bind_of_eq h2 _).trans ((bind_of_eq (Multilinear.branch_ok count) _).trans
          ((bind_of_eq (v := (values : Slice field.E)) rfl _).trans
          ((bind_of_eq (Transcript.Reads.into_vec_eq values) _).trans
          ((bind_of_eq hnew _).trans hloop))))))
      · rintro a rfl
        obtain ⟨-, h2, h3⟩ := hlen a rfl
        refine ⟨h2.trans ?_, h3⟩
        simp only [Slice.length, hpointv, List.length_nil, Nat.zero_add]
      · cases r with
        | Err e => exact Whir.runV_none_bind hagree
        | Ok a =>
          replace hagree : runV _ _ = some _ := hagree
          obtain ⟨ha, -, -⟩ := hlen a rfl
          show _ = some _
          rw [Whir.runV_some_bind hagree, runV_ret, ← ha]

end VerifierProofs.Bus
