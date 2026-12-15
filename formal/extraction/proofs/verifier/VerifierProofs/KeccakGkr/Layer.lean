import VerifierProofs.KeccakGkr.Sums
import VerifierProofs.Bus

/-!
# A layer of the Keccak reduction

`verify_layer` runs the statement's `verifyKeccakLayer`, and `verify_layers` its `keccakLayers`
over the `keccakDepth` layers.

A claim the layers pass on keeps its shape (`ClaimFits`): sixteen instance weights, a point that
is a pack then a segment, a weight per bit position. The Rust indexes each.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

/-- **The shape of a claim of the reduction over `2^logSteps` steps**: a weight per instance of
a pack, a point that is a pack index then a segment index, a weight per bit position. The first
claim has it (`verify_keccak` checks its arguments' sizes) and each layer keeps it. -/
structure ClaimFits (logSteps : ℕ) (c : keccak.Claim) : Prop where
  mu : c.mu.length = 16
  point : c.point.length = logSteps - 4 + keccakSegmentBits
  weights : c.weights.length = keccakBits

/-- What a step of the reduction leaves: a transcript that is well formed, still checked, with
no grind's challenge waiting, and a result that agrees with the statement's run `o`, standing for
its value by `f` and satisfying `good`. -/
def Post {α β : Type} (f : α → β) (good : α → Prop)
    (roots : List (Digest256 × Nat × Nat × Nat)) (o : Option (β × VerifierProgramState))
    (p : core.result.Result α VerifierError × transcript.Transcript) : Prop :=
  Transcript.WF p.2 ∧ p.2.checked = true ∧ p.2.sponge.ground = none ∧
    (∀ a, p.1 = .Ok a → good a) ∧ Agrees f roots p.1 p.2 o

/-- A step that ends on an error where the statement's run rejects. -/
theorem Post.err {α β : Type} (f : α → β) (good : α → Prop)
    (roots : List (Digest256 × Nat × Nat × Nat)) (o : Option (β × VerifierProgramState))
    (e : VerifierError) (t : transcript.Transcript) (h : Transcript.WF t)
    (hc : t.checked = true) (hg : t.sponge.ground = none) (ho : o = none) :
    Post f good roots o (.Err e, t) :=
  ⟨h, hc, hg, fun _ ha ↦ (by cases ha), ho⟩

/-- The statement's layer as its messages and challenges in order, the pure steps between them
in place. -/
theorem verifyKeccakLayer_eq (logSteps step : ℕ) (claim : KeccakClaim) :
    verifyKeccakLayer logSteps step claim =
      (VerifierProgram.readScalars productBits >>= fun product ↦
        VerifierProgram.require
          (sumE ((List.range productBits).map fun c ↦
              sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
                if mask.testBit c then some m else none) * product.getD c 0) +
            sumE ((List.range keccakSegments).map fun segment ↦
              (eqKernel (claim.point.drop (logSteps - 4))).getD segment 0 *
                sumE ((List.range 64).filterMap fun z ↦
                  if (keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0).toNat.testBit z
                  then some (claim.weights.getD z 0) else none)) * sumE claim.mu =
            claim.value) >>= fun _ ↦
        VerifierProgram.sampleChallenge >>= fun c ↦
        sumcheck (polyEval product (keccakLayerPoint c)) 3 (claim.point.map some) >>= fun pv ↦
        sumcheck pv.2 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
        VerifierProgram.readScalars 3 >>= fun t ↦
        VerifierProgram.require
          (dot ((eqKernel lv.1).take keccakBits) claim.weights *
              (sumE (keccakInstanceWeights (keccakLayerPoint c)) * t.getD 0 0 +
                (sumE (keccakInstanceWeights (keccakLayerPoint c)) + t.getD 1 0) * t.getD 2 0) =
            lv.2) >>= fun _ ↦
        VerifierProgram.sampleChallenge >>= fun beta ↦
        .ret ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0),
          keccakInstanceWeights (keccakLayerPoint c), pv.1,
          keccakLinearTranspose ((List.range keccakBits).map fun j ↦
            (eqKernel lv.1).getD j 0 + beta * ((eqKernel lv.1).getD (keccakAlong j 4) 0 +
              beta * (eqKernel lv.1).getD (keccakAlong j 3) 0))⟩) := rfl

/-- An entry of the scalars a vector stands for. -/
theorem toEs_getD (v : alloc.vec.Vec field.E) (i : ℕ) (x : field.E) (h : v.val[i]? = some x) :
    (toEs v).getD i 0 = toE x := by
  simp [toEs, List.getD_eq_getElem?_getD, h]

/-- **`verify_layer`**, checked, runs the statement's `verifyKeccakLayer`, and the claim it
returns has the shape of the one it took. The layer is one of the `keccakDepth` (`hstep`), the
batch has a pack (`hpack`), and no grind's challenge waits (`hg`): `verify_layers` gives each. -/
theorem verify_layer_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (shape : keccak.KeccakShape) (logSteps : ℕ) (step : Std.Usize)
    (claim : keccak.Claim) (h : Transcript.WF t) (hc : t.checked = true)
    (hg : t.sponge.ground = none) (hshape : ShapeRep shape logSteps) (hpack : 4 ≤ logSteps)
    (hstep : step.val < keccakDepth) (hclaim : ClaimFits logSteps claim) :
    ∃ p, keccak.verify_layer t shape step claim = ok p ∧
      Post toClaim (ClaimFits logSteps) roots
        (runV (verifyKeccakLayer logSteps step.val (toClaim claim)) (toVState roots t)) p := by
  rw [verifyKeccakLayer_eq]
  unfold keccak.verify_layer
  -- 1] the product polynomial
  obtain ⟨r, t2, hr, hwf2, hc2, hg2, hag2⟩ := Transcript.next_scalars_spec roots t 47#usize h hg
  have hc2' : t2.checked = true := hc2.trans hc
  rust_steps [PRODUCT_BITS_eq, hr]
  cases r with
  | Err e =>
    have hrun : runV (VerifierProgram.readScalars productBits) (toVState roots t) = none := hag2
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t2 hwf2 hc2' hg2 (Whir.runV_none_bind hrun)⟩
  | Ok product =>
  have hrun : runV (VerifierProgram.readScalars productBits) (toVState roots t) =
      some (toEs product, toVState roots t2) := hag2
  have hpl : product.val.length = 47 := by
    simpa [toEs, productBits, embedBits] using Whir.runV_readScalars_length _ hrun
  rw [Whir.runV_some_bind hrun]
  obtain ⟨proj, hproj, hprojv⟩ := projected_product_spec product claim.mu hpl hclaim.mu
  obtain ⟨iota, hiota, hiotav⟩ := iota_weight_spec shape logSteps step claim.point
    claim.weights hshape hpack hstep hclaim.point (by rw [hclaim.weights]; decide)
  obtain ⟨tot, htot, htotv⟩ := total_spec claim.mu
  obtain ⟨e1, he1, he1v⟩ := E.mul_spec iota tot
  obtain ⟨e2, he2, he2v⟩ := E.add_spec proj e1
  rust_steps [Multilinear.branch_ok product,
    (Transcript.checked_spec t2).trans (congrArg ok hc2')]
  rw [ite_eq_left rfl]
  rust_steps [Library.vec_deref product, Library.vec_deref claim.mu, hproj,
    Library.vec_deref claim.point, Library.vec_deref claim.weights, hiota, htot, he1, he2,
    E.eq_spec e2 claim.value]
  by_cases hchk : toE e2 = toE claim.value
  swap
  · rust_steps [Multilinear.require_false _ _ (decide_eq_false hchk), Multilinear.branch_err _]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl,
      Post.err _ _ _ _ _ t2 hwf2 hc2' hg2 (Whir.runV_require_bind_neg (by
        rw [he2v, he1v, hprojv, hiotav, htotv] at hchk; exact hchk))⟩
  rust_steps [Multilinear.require_true _ _ (decide_eq_true hchk), Multilinear.branch_ok ()]
  rw [Whir.runV_require_bind_pos (by
    rw [he2v, he1v, hprojv, hiotav, htotv] at hchk; exact hchk)]
  -- 2] the layer's point
  obtain ⟨c, t3, hs, hwf3, hc3, hg3, hrun3⟩ := Transcript.sample_spec roots t2 hwf2
  have hc3' : t3.checked = true := hc3.trans hc2'
  rw [Whir.runV_some_bind hrun3]
  obtain ⟨s4, hs4, hs4v⟩ := layer_point_spec c
  obtain ⟨mu, hmu, hmul, hmuv⟩ := instance_weights_spec s4
  obtain ⟨kappa, hkappa, hkappav⟩ := total_spec mu
  obtain ⟨value, hvalue, hvaluev⟩ := Multilinear.poly_eval_spec product s4
  -- 3] the pack and the segment
  obtain ⟨eqs, heqs, heqsv⟩ := Bus.some_each_spec claim.point
  obtain ⟨r2, t4, hr2, hwf4, hc4, hg4, hag4⟩ := Transcript.sumcheck_spec roots t3 value 3#usize
    eqs hwf3 hg3 (by
      intro e he
      rw [heqsv] at he
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
      simp)
  have hc4' : t4.checked = true := hc4.trans hc3'
  have heqs' : eqs.val.map (Option.map toE) = (toClaim claim).point.map some := by
    rw [heqsv]
    simp [toClaim, toEs]
  rw [heqs', hvaluev, hs4v] at hag4
  rust_steps [hs, hs4, hmu, Library.vec_deref mu, hkappa, hvalue, heqs, Library.vec_deref eqs,
    hr2]
  cases r2 with
  | Err e =>
    have hrun4 : runV (sumcheck (polyEval (toEs product) (keccakLayerPoint (toE c))) 3
        ((toClaim claim).point.map some)) (toVState roots t3) = none := hag4
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t4 hwf4 hc4' hg4 (Whir.runV_none_bind hrun4)⟩
  | Ok pv =>
  obtain ⟨point, value1⟩ := pv
  have hrun4 : runV (sumcheck (polyEval (toEs product) (keccakLayerPoint (toE c))) 3
      ((toClaim claim).point.map some)) (toVState roots t3) =
        some ((toEs point, toE value1), toVState roots t4) := hag4
  have hpointl : point.length = logSteps - 4 + keccakSegmentBits := by
    have := Whir.runV_sumcheck_length 3 _ _ hrun4
    simp only [toEs, toClaim, List.length_map] at this
    exact this.trans hclaim.point
  rw [Whir.runV_some_bind hrun4]
  -- 4] the bit position
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 11#usize
    (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) Whir.option_clone
    core.option.Option.None
  obtain ⟨r3, t5, hr3, hwf5, hc5, hg5, hag5⟩ := Transcript.sumcheck_spec roots t4 value1 4#usize
    a.to_slice hwf4 hg4 (by
      intro e he
      rw [show a.to_slice.val = a.val from by simp, hav] at he
      rw [List.eq_of_mem_replicate he]
      decide)
  have hc5' : t5.checked = true := hc5.trans hc4'
  have hnones : a.to_slice.val.map (Option.map toE) = List.replicate keccakLocalBits none := by
    rw [show a.to_slice.val = a.val from by simp, hav]
    rfl
  rw [hnones] at hag5
  rust_steps [Multilinear.branch_ok (point, value1), ha,
    (rfl : core.array.Array.as_slice a = ok a.to_slice), hr3]
  cases r3 with
  | Err e =>
    have hrun5 : runV (sumcheck (toE value1) 4 (List.replicate keccakLocalBits none))
        (toVState roots t4) = none := hag5
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t5 hwf5 hc5' hg5 (Whir.runV_none_bind hrun5)⟩
  | Ok lv =>
  obtain ⟨«local», value2⟩ := lv
  have hrun5 : runV (sumcheck (toE value1) 4 (List.replicate keccakLocalBits none))
      (toVState roots t4) = some ((toEs «local», toE value2), toVState roots t5) := hag5
  have hlocall : «local».val.length = 11 := by
    have := Whir.runV_sumcheck_length 4 _ _ hrun5
    simpa [toEs, keccakLocalBits] using this
  rw [Whir.runV_some_bind hrun5]
  obtain ⟨r4, t6, hr4, hwf6, hc6, hg6, hag6⟩ := Transcript.next_scalars_spec roots t5 3#usize
    hwf5 hg5
  have hc6' : t6.checked = true := hc6.trans hc5'
  rust_steps [Multilinear.branch_ok («local», value2), hr4]
  cases r4 with
  | Err e =>
    have hrun6 : runV (VerifierProgram.readScalars 3) (toVState roots t5) = none := hag6
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t6 hwf6 hc6' hg6 (Whir.runV_none_bind hrun6)⟩
  | Ok ts =>
  have hrun6 : runV (VerifierProgram.readScalars 3) (toVState roots t5) =
      some (toEs ts, toVState roots t6) := hag6
  have htsl : ts.val.length = 3 := by
    simpa [toEs] using Whir.runV_readScalars_length _ hrun6
  rw [Whir.runV_some_bind hrun6]
  obtain ⟨s8, hs8, hs8v⟩ := Bus.vec_index_to «local» 6#usize (by
    show 6 ≤ «local».val.length; omega)
  have h64 : (64 : ℕ) ≤ Usize.max := by scalar_tac
  obtain ⟨eq_z, heqz, heqzv⟩ := Multilinear.eq_kernel_spec s8 (by
    have : (2 : ℕ) ^ s8.val.length = 64 := by rw [hs8v, List.length_take, hlocall]; rfl
    exact this.trans_le h64)
  obtain ⟨s9, hs9, hs9v⟩ := vec_index_from «local» 6#usize (by
    show 6 ≤ «local».val.length; omega)
  obtain ⟨eq_lane, heql, heqlv⟩ := Multilinear.eq_kernel_spec s9 (by
    have : (2 : ℕ) ^ s9.val.length = 32 := by rw [hs9v, List.length_drop, hlocall]; rfl
    exact this.trans_le (by omega))
  have hz : eq_z.val.map toE = eqKernel ((toEs «local»).take 6) := by
    rw [heqzv, hs8v, List.map_take]; rfl
  have hlane : eq_lane.val.map toE = eqKernel ((toEs «local»).drop 6) := by
    rw [heqlv, hs9v, List.map_drop]; rfl
  have hll : (toEs «local»).length = keccakLocalBits := by
    simp only [toEs, List.length_map]; exact hlocall
  obtain ⟨atl, hatl, hatlv⟩ := weights_at_local_spec claim.weights eq_z eq_lane (toEs «local»)
    hclaim.weights hll hz hlane
  obtain ⟨t0, ht0, ht0v⟩ := Library.vec_index ts 0#usize (by show 0 < ts.val.length; omega)
  obtain ⟨t1, ht1, ht1v⟩ := Library.vec_index ts 1#usize (by show 1 < ts.val.length; omega)
  obtain ⟨t2', ht2, ht2v⟩ := Library.vec_index ts 2#usize (by show 2 < ts.val.length; omega)
  obtain ⟨e5, he5, he5v⟩ := E.mul_spec kappa t0
  obtain ⟨e7, he7, he7v⟩ := E.add_spec kappa t1
  obtain ⟨e9, he9, he9v⟩ := E.mul_spec e7 t2'
  obtain ⟨e10, he10, he10v⟩ := E.add_spec e5 e9
  obtain ⟨e11, he11, he11v⟩ := E.mul_spec atl e10
  rust_steps [Multilinear.branch_ok ts, hs8, heqz, hs9, heql,
    (Transcript.checked_spec t6).trans (congrArg ok hc6')]
  rw [ite_eq_left rfl]
  rust_steps [Library.vec_deref eq_z, Library.vec_deref eq_lane, hatl, ht0, he5, ht1, he7, ht2,
    he9, he10, he11, E.eq_spec e11 value2]
  have hmuv' : mu.val.map toE = keccakInstanceWeights (keccakLayerPoint (toE c)) := by
    rw [← hs4v]; exact hmuv
  have hg0 := toEs_getD ts 0 t0 ht0v
  have hg1 := toEs_getD ts 1 t1 ht1v
  have hg2' := toEs_getD ts 2 t2' ht2v
  have hcond : toE e11 = dot ((eqKernel (toEs «local»)).take keccakBits) (toClaim claim).weights *
      (sumE (keccakInstanceWeights (keccakLayerPoint (toE c))) * (toEs ts).getD 0 0 +
        (sumE (keccakInstanceWeights (keccakLayerPoint (toE c))) + (toEs ts).getD 1 0) *
          (toEs ts).getD 2 0) := by
    rw [he11v, he10v, he9v, he7v, he5v, hatlv, hkappav, hg0, hg1, hg2', hmuv']
    rfl
  by_cases hchk : toE e11 = toE value2
  swap
  · rust_steps [Multilinear.require_false _ _ (decide_eq_false hchk), Multilinear.branch_err _]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl,
      Post.err _ _ _ _ _ t6 hwf6 hc6' hg6 (Whir.runV_require_bind_neg (by
        rw [← hcond]; exact hchk))⟩
  rust_steps [Multilinear.require_true _ _ (decide_eq_true hchk), Multilinear.branch_ok ()]
  rw [Whir.runV_require_bind_pos (by rw [← hcond]; exact hchk)]
  -- 5] the claim on the round's input
  obtain ⟨beta, t7, hsb, hwf7, hc7, hg7, hrun7⟩ := Transcript.sample_spec roots t6 hwf6
  rw [Whir.runV_some_bind hrun7, runV_ret]
  obtain ⟨ws, hws, hwsl, hwsv⟩ := round_input_weights_spec eq_lane eq_z beta (toEs «local») hll hz
    hlane
  obtain ⟨e12, he12, he12v⟩ := E.mul_spec beta t2'
  obtain ⟨e13, he13, he13v⟩ := E.add_spec t1 e12
  obtain ⟨e14, he14, he14v⟩ := E.mul_spec beta e13
  obtain ⟨e15, he15, he15v⟩ := E.add_spec t0 e14
  obtain ⟨v, hv, hvl, hvv⟩ := linear_transpose_spec ws hwsl
  rust_steps [hsb, hws, he12, he13, he14, he15, Library.vec_deref ws, hv]
  refine ⟨_, rfl, hwf7, hc7.trans hc6', hg7, ?_, ?_⟩
  · rintro _ ⟨rfl⟩
    exact ⟨hmul, hpointl, hvl⟩
  · show some _ = some _
    refine congrArg (fun k : KeccakClaim ↦ some (k, toVState roots t7)) ?_
    simp only [toClaim]
    rw [he15v, he14v, he13v, he12v, hvv, hg0, hg1, hg2', ← hwsv]
    exact congrArg (fun m ↦ KeccakClaim.mk _ m _ _) hmuv'.symm

/-- `verify_layers`' loop from layer `i` on: the statement's `keccakLayers` over the layers left,
stopping at the first that fails. -/
theorem verify_layers_loop_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (shape : keccak.KeccakShape) (logSteps : ℕ) (hshape : ShapeRep shape logSteps)
    (hpack : 4 ≤ logSteps) :
    ∀ (n : ℕ) (i : Std.Usize) (t : transcript.Transcript) (claim : keccak.Claim),
      i.val + n = keccakDepth → Transcript.WF t → t.checked = true → t.sponge.ground = none →
      ClaimFits logSteps claim →
      ∃ p, loop (fun (x : core.ops.range.Range Std.Usize × transcript.Transcript × keccak.Claim) ↦
          keccak.verify_layers_loop.body shape.log_steps shape.depth x.1 x.2.1 x.2.2)
          ({ start := i, «end» := shape.depth }, t, claim) = ok p ∧
        Post toClaim (ClaimFits logSteps) roots
          (runV (keccakLayers logSteps (List.range' i.val n) (toClaim claim))
            (toVState roots t)) p := by
  intro n
  induction n with
  | zero =>
    intro i t claim hi h hc hg hclaim
    have hbody : keccak.verify_layers_loop.body shape.log_steps shape.depth
        { start := i, «end» := shape.depth } t claim = ok (.done (.Ok claim, t)) := by
      unfold keccak.verify_layers_loop.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge i shape.depth (by
        rw [hshape.depth]; omega)) _).trans rfl
    refine ⟨(.Ok claim, t), ?_, h, hc, hg, ?_, ?_⟩
    · rw [loop.eq_def]
      exact (bind_of_eq hbody _).trans rfl
    · rintro _ ⟨rfl⟩
      exact hclaim
    · exact runV_ret _ _
  | succ n ih =>
    intro i t claim hi h hc hg hclaim
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i shape.depth (by
      rw [hshape.depth]; omega)
    obtain ⟨⟨r, t2⟩, hr, hwf2, hc2, hg2, hgood, hag⟩ := verify_layer_spec roots t shape logSteps i
      claim h hc hg hshape hpack (by omega) hclaim
    have hstmt : keccakLayers logSteps (List.range' i.val (n + 1)) (toClaim claim) =
        (verifyKeccakLayer logSteps i.val (toClaim claim) >>= fun c ↦
          keccakLayers logSteps (List.range' (i.val + 1) n) c) := rfl
    rw [hstmt, loop.eq_def]
    cases r with
    | Err e =>
      have hrun : runV (verifyKeccakLayer logSteps i.val (toClaim claim)) (toVState roots t) =
          none := hag
      have hbody : keccak.verify_layers_loop.body shape.log_steps shape.depth
          { start := i, «end» := shape.depth } t claim = ok (.done (.Err e, t2)) := by
        unfold keccak.verify_layers_loop.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_err e) _).trans
            ((bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl)))
      exact ⟨(.Err e, t2), (bind_of_eq hbody _).trans rfl,
        Post.err _ _ _ _ e t2 hwf2 hc2 hg2 (Whir.runV_none_bind hrun)⟩
    | Ok val =>
      have hrun : runV (verifyKeccakLayer logSteps i.val (toClaim claim)) (toVState roots t) =
          some (toClaim val, toVState roots t2) := hag
      obtain ⟨p, hp, hpost⟩ := ih i' t2 val (by omega) hwf2 hc2 hg2 (hgood val rfl)
      rw [Whir.runV_some_bind hrun, ← hi']
      have hbody : keccak.verify_layers_loop.body shape.log_steps shape.depth
          { start := i, «end» := shape.depth } t claim =
            ok (.cont ({ start := i', «end» := shape.depth }, t2, val)) := by
        unfold keccak.verify_layers_loop.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_ok val) _).trans rfl))
      exact ⟨p, (bind_of_eq hbody _).trans hp, hpost⟩

/-- **`verify_layers`**, checked, runs the statement's `keccakLayers` over the `keccakDepth`
layers, and the claim it returns has the shape of the first. -/
theorem verify_layers_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (shape : keccak.KeccakShape) (logSteps : ℕ)
    (first : keccak.Claim) (h : Transcript.WF t) (hc : t.checked = true)
    (hg : t.sponge.ground = none) (hshape : ShapeRep shape logSteps) (hpack : 4 ≤ logSteps)
    (hfirst : ClaimFits logSteps first) :
    ∃ p, keccak.verify_layers t shape first = ok p ∧
      Post toClaim (ClaimFits logSteps) roots
        (runV (keccakLayers logSteps (List.range keccakDepth) (toClaim first))
          (toVState roots t)) p := by
  obtain ⟨⟨r, t2⟩, hr, hwf2, hc2, hg2, hgood, hag⟩ := verify_layer_spec roots t shape logSteps
    0#usize first h hc hg hshape hpack (by decide) hfirst
  have hstmt : keccakLayers logSteps (List.range keccakDepth) (toClaim first) =
      (verifyKeccakLayer logSteps 0 (toClaim first) >>= fun c ↦
        keccakLayers logSteps (List.range' 1 11) c) := rfl
  rw [hstmt]
  unfold keccak.verify_layers keccak.verify_layers_loop
  rust_steps [hr]
  cases r with
  | Err e =>
    have hrun : runV (verifyKeccakLayer logSteps 0 (toClaim first)) (toVState roots t) =
        none := hag
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t2 hwf2 hc2 hg2 (Whir.runV_none_bind hrun)⟩
  | Ok val =>
    have hrun : runV (verifyKeccakLayer logSteps 0 (toClaim first)) (toVState roots t) =
        some (toClaim val, toVState roots t2) := hag
    rw [Whir.runV_some_bind hrun]
    rust_steps [Multilinear.branch_ok val]
    exact verify_layers_loop_spec roots shape logSteps hshape hpack 11 1#usize t2 val (by decide)
      hwf2 hc2 hg2 (hgood val rfl)

end VerifierProofs.KeccakGkr
