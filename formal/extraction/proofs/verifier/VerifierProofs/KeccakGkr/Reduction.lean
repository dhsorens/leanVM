import VerifierProofs.KeccakGkr.Layer
import VerifierProofs.KeccakGkr.SlotRow
import VerifierProofs.KeccakGkr.Claims

/-!
# The Keccak reduction

`verify_keccak` runs the statement's `verifyKeccak`: the first claim at a random segment, the
layers (`KeccakGkr/Layer.lean`), then the three claims on `q_keccak` batched into one sumcheck and
its `64` slices checked against the opening's weights.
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

/-! ## The opening's weights -/

/-- `a[i]` within the array. -/
theorem array_index_some {α : Type} {N : Std.Usize} (a : Array α N) (i : Std.Usize)
    (h : i.val < N.val) : ∃ x, Array.index_usize a i = ok x ∧ a.val[i.val]? = some x := by
  have hs : Array.index_usize a i ⦃ x => a.val[i.val]? = some x ⦄ := by
    step*
    simp [x_post1]
  exact WP.spec_imp_exists hs

/-- An entry of the scalars a list stands for. -/
theorem map_getD (l : List field.E) (i : ℕ) (x : field.E) (h : l[i]? = some x) :
    (l.map toE).getD i 0 = toE x := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The weight of slice `z` of the opening, from the three rows and the two equality factors. -/
def sliceWeight (gamma onInputs onInstance : E) (inputsRow committedRow wordsRow : List E)
    (z : ℕ) : E :=
  onInputs * inputsRow.getD z 0 +
    onInstance * gamma * (committedRow.getD z 0 + gamma * wordsRow.getD z 0)

/-- `verify_keccak`'s loop over the slices: the opening's weights, slice by slice. -/
theorem opening_weights_spec (gamma on_inputs on_instance : field.E)
    (inputs_row committed_row words_row : Array field.E 64#usize) :
    ∃ w : alloc.vec.Vec field.E,
      keccak.verify_keccak_loop { start := 0#usize, «end» := 64#usize } gamma on_inputs
        on_instance inputs_row committed_row words_row (Slice.new field.E) = ok w ∧
      toEs w = (List.range 64).map (sliceWeight (toE gamma) (toE on_inputs) (toE on_instance)
        (inputs_row.val.map toE) (committed_row.val.map toE) (words_row.val.map toE)) := by
  unfold keccak.verify_keccak_loop
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ 64#usize
    (fun k (acc : Slice field.E) ↦ acc.val.map toE = (List.range k).map
      (sliceWeight (toE gamma) (toE on_inputs) (toE on_instance)
        (inputs_row.val.map toE) (committed_row.val.map toE) (words_row.val.map toE))) _ ?_ ?_
    0#usize (Slice.new field.E) (by decide) (by simp)
  · intro k acc hk hinv
    refine ⟨acc, ?_, ?_⟩
    · unfold keccak.verify_keccak_loop.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge k 64#usize hk.ge) _).trans rfl
    · rw [hk] at hinv
      exact hinv
  · intro k acc hk hinv
    have hk' : k.val < 64 := hk
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k 64#usize hk
    obtain ⟨x1, hx1, hx1v⟩ := array_index_some inputs_row k hk'
    obtain ⟨x3, hx3, hx3v⟩ := array_index_some committed_row k hk'
    obtain ⟨x4, hx4, hx4v⟩ := array_index_some words_row k hk'
    obtain ⟨e1, he1, he1v⟩ := E.mul_spec on_inputs x1
    obtain ⟨e2, he2, he2v⟩ := E.mul_spec on_instance gamma
    obtain ⟨e5, he5, he5v⟩ := E.mul_spec gamma x4
    obtain ⟨e6, he6, he6v⟩ := E.add_spec x3 e5
    obtain ⟨e7, he7, he7v⟩ := E.mul_spec e2 e6
    obtain ⟨e8, he8, he8v⟩ := E.add_spec e1 e7
    have hlen : acc.val.length = k.val := by
      have := congrArg List.length hinv
      simpa using this
    obtain ⟨acc', hacc', hacc'v⟩ := Loops.vec_push acc e8 (by
      show acc.val.length < _
      rw [hlen]; scalar_tac)
    refine ⟨k', acc', hk'v, ?_, ?_⟩
    · unfold keccak.verify_keccak_loop.body
      exact (bind_of_eq hnext _).trans
        ((bind_of_eq hx1 _).trans
        ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans
        ((bind_of_eq hx3 _).trans
        ((bind_of_eq hx4 _).trans
        ((bind_of_eq he5 _).trans ((bind_of_eq he6 _).trans ((bind_of_eq he7 _).trans
        ((bind_of_eq he8 _).trans ((bind_of_eq hacc' _).trans rfl))))))))))
    · rw [hk'v, List.range_succ, List.map_append, ← hinv, hacc'v, List.map_append]
      refine congrArg _ ?_
      simp only [List.map_cons, List.map_nil, sliceWeight, map_getD _ _ _ hx1v,
        map_getD _ _ _ hx3v, map_getD _ _ _ hx4v, he8v, he7v, he6v, he5v, he2v, he1v]

/-- The opening's weights, slice by slice, as the statement's `verifyKeccak` writes them: from
the first claim, the claim the layers leave, the batching challenge, the input words' weights and
the opening's point. -/
def openingWeights (logSteps : ℕ) (inst : List E) (first claim : KeccakClaim) (gamma : E)
    (rho point : List E) : List E :=
  (List.range kBits).map (sliceWeight gamma
    (multilinearEval claim.mu ((point.take logSteps).take 4) *
      eqEval (claim.point.take (logSteps - 4)) ((point.take logSteps).drop 4))
    (eqEval inst (point.take logSteps))
    (keccakSlotRow logSteps claim 0 keccakSegments (eqKernel (point.drop logSteps)))
    (keccakSlotRow logSteps first 1 (keccakSegments - 1) (eqKernel (point.drop logSteps)))
    (keccakInputSliceWeights rho (eqKernel (point.drop logSteps))))

/-- The statement's reduction as its messages and challenges in order, the pure steps between
them in place. -/
theorem verifyKeccak_eq (logSteps : ℕ) (inst : List E) (output inputs : List E × E) :
    verifyKeccak logSteps inst output inputs =
      (VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
        VerifierProgram.readScalar >>= fun committed ↦
        keccakLayers logSteps (List.range keccakDepth)
          (keccakFirstClaim inst segment output committed) >>= fun claim ↦
        VerifierProgram.sampleChallenge >>= fun gamma ↦
        sumcheck (claim.value + gamma * (committed + gamma * inputs.2)) 3
          (List.replicate (logSteps + qkeccakSlotBits) none) >>= fun pv ↦
        VerifierProgram.readScalars kBits >>= fun slices ↦
        VerifierProgram.require (dot (openingWeights logSteps inst
          (keccakFirstClaim inst segment output committed) claim gamma inputs.1 pv.1) slices =
            pv.2) >>= fun _ ↦
        .ret (pv.1, slices)) := rfl

/-- **`verify_keccak`**, checked, runs the statement's `verifyKeccak`. See
`VerifierProofs.KeccakGkr.verify_keccak_spec` (`KeccakGkr.lean`), which this proves, for the
hypotheses. -/
theorem verify_keccak_run (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (shape : keccak.KeccakShape) (logSteps : ℕ)
    («instance» output : Slice field.E) (output_value : field.E) (inputs : Slice field.E)
    (input_value : field.E) (h : Transcript.WF t) (hc : t.checked = true)
    (hshape : ShapeRep shape logSteps) (hinstance : «instance».length = logSteps)
    (houtput : output.length = keccakBits) (hinputs : inputs.length ≤ keccakInputWords)
    (hpack : 4 ≤ logSteps) (hfit : logSteps + qkeccakSlotBits ≤ Usize.max) :
    ∃ p, keccak.verify_keccak t shape «instance» (output, output_value)
        (inputs, input_value) = ok p ∧
      Post toOpened (fun p ↦ p.1.length = logSteps + qkeccakSlotBits ∧ p.2.length = kBits) roots
        (runV (verifyKeccak logSteps («instance».val.map toE)
          (output.val.map toE, toE output_value) (inputs.val.map toE, toE input_value))
          (toVState roots t)) p := by
  have hls : shape.log_steps.val = logSteps := hshape.logSteps
  have hil : «instance».val.length = logSteps := hinstance
  have hfit' : logSteps + 6 ≤ Usize.max := hfit
  rw [verifyKeccak_eq]
  unfold keccak.verify_keccak
  rw [PACK_BITS_eq, K_BITS_eq]
  -- the shape
  have h1 : Slice.len «instance» = shape.log_steps := (UScalar.eq_equiv _ _).2 (by
    rw [hls]; exact hinstance)
  have h2 : Slice.len output = 1600#usize := (UScalar.eq_equiv _ _).2 houtput
  have h3 : Slice.len inputs ≤ 21#usize := by
    have : inputs.val.length ≤ 21 := hinputs
    scalar_tac
  have h4 : shape.log_steps ≥ 4#usize := by scalar_tac
  rust_steps [Library.slice_len «instance»]
  refine Library.bind_exists (v := true) ?_ ?_
  · rw [ite_eq_left h1]
    refine (bind_of_eq (Library.slice_len output) _).trans ((bind_of_eq BITS_eq _).trans ?_)
    rw [ite_eq_left h2]
    refine (bind_of_eq (Library.slice_len inputs) _).trans
      ((bind_of_eq INPUT_WORDS_val _).trans ?_)
    rw [ite_eq_left h3]
    exact congrArg ok (decide_eq_true h4)
  -- the first claim, at a random segment
  obtain ⟨sb, hsb, hsbv⟩ := Multilinear.log2_ceil_spec (UScalar.cast .U64 2#usize)
  have hsb1 : sb = 1#usize := (UScalar.eq_equiv _ _).2 (by
    rw [hsbv, show (UScalar.cast .U64 2#usize).val = 2 by scalar_tac]
    decide)
  subst hsb1
  obtain ⟨segment, t2, hsamp, hwf2, hc2, -, hg2, hrun2⟩ := Transcript.samples_spec roots t
    1#usize h
  have hrun2 : runV (VerifierProgram.sampleChallenges keccakSegmentBits) (toVState roots t) =
      some (toEs segment, toVState roots t2) := hrun2
  have hc2' : t2.checked = true := hc2.trans hc
  have hsegl : segment.val.length = 1 := by
    simpa [toEs, keccakSegmentBits_eq] using Whir.runV_sampleChallenges_length _ hrun2
  rw [Whir.runV_some_bind hrun2]
  obtain ⟨s, hs, hsv⟩ := Library.slice_index_from «instance» 4#usize (by
    show 4 ≤ «instance».val.length; omega)
  obtain ⟨point, hpoint, hpointv⟩ := Library.to_vec field.E.Insts.CoreCloneClone (fun _ ↦ rfl) s
  obtain ⟨point1, hpoint1, hpoint1v⟩ := Library.extend_from_slice field.E.Insts.CoreCloneClone
    (fun _ ↦ rfl) point segment (by
      show point.val.length + segment.val.length ≤ _
      rw [hpointv, hsv, List.length_drop, hil, hsegl]
      show logSteps - 4 + 1 ≤ _
      omega)
  obtain ⟨r1, t3, hr1, hwf3, hc3, hg3, hag3⟩ := Transcript.next_scalar_spec roots t2 hwf2
    (hg2 (by decide))
  have hc3' : t3.checked = true := hc3.trans hc2'
  rust_steps [Multilinear.require_true _ _ rfl, Multilinear.branch_ok (), segments_spec hshape,
    (rfl : lift (UScalar.cast .U64 2#usize) = ok (UScalar.cast .U64 2#usize)), hsb, hsamp, hs,
    hpoint, Library.vec_deref segment, hpoint1, hr1]
  cases r1 with
  | Err e =>
    have hrun3 : runV VerifierProgram.readScalar (toVState roots t2) = none := hag3
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t3 hwf3 hc3' hg3 (Whir.runV_none_bind hrun3)⟩
  | Ok committed =>
  have hrun3 : runV VerifierProgram.readScalar (toVState roots t2) =
      some (toE committed, toVState roots t3) := hag3
  rw [Whir.runV_some_bind hrun3]
  obtain ⟨v, hv, hvv⟩ := Multilinear.eq_kernel_spec segment (by
    have : (2 : ℕ) ^ segment.val.length = 2 := by rw [hsegl]; rfl
    exact this.trans_le (by scalar_tac))
  have hvl : v.val.length = 2 := by
    have := congrArg List.length hvv
    rw [List.length_map, Bus.eqKernel_length, List.length_map, hsegl] at this
    exact this
  obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_sub 2#usize 1#usize (by decide)
  have hi31 : i3 = 1#usize := (UScalar.eq_equiv _ _).2 hi3v
  subst hi31
  obtain ⟨e, he, hev⟩ := Library.vec_index v 1#usize (by show 1 < v.val.length; omega)
  obtain ⟨e1, he1, he1v⟩ := E.mul_spec e output_value
  obtain ⟨e2, he2, he2v⟩ := E.add_spec committed e1
  obtain ⟨s2, hs2, hs2v⟩ := Whir.slice_index_to «instance» 4#usize (by
    show 4 ≤ «instance».val.length; omega)
  have hs2v : s2.val = «instance».val.take 4 := hs2v
  obtain ⟨v1, hv1, hv1v⟩ := Multilinear.eq_kernel_spec s2 (by
    have : (2 : ℕ) ^ s2.val.length = 16 := by
      rw [hs2v, List.length_take, hil, Nat.min_eq_left hpack]; rfl
    exact this.trans_le (by scalar_tac))
  obtain ⟨v2, hv2, hv2v⟩ := Library.to_vec field.E.Insts.CoreCloneClone (fun _ ↦ rfl) output
  have hfirst : ClaimFits logSteps { value := e2, mu := v1, point := point1, weights := v2 } := by
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg List.length hv1v
      rw [List.length_map, Bus.eqKernel_length, List.length_map, hs2v, List.length_take, hil,
        Nat.min_eq_left hpack] at this
      exact this
    · show point1.val.length = _
      rw [hpoint1v, List.length_append, hpointv, hsv, List.length_drop, hil, hsegl,
        keccakSegmentBits_eq]
      rfl
    · show v2.val.length = _
      rw [hv2v]; exact houtput
  have hfirstv : toClaim { value := e2, mu := v1, point := point1, weights := v2 } =
      keccakFirstClaim («instance».val.map toE) (toEs segment)
        (output.val.map toE, toE output_value) (toE committed) := by
    have hE : (eqKernel (segment.val.map toE)).getD (keccakSegments - 1) 0 = toE e := by
      rw [show eqKernel (segment.val.map toE) = v.val.map toE from hvv.symm]
      exact map_getD _ 1 _ hev
    simp only [toClaim, keccakFirstClaim, toEs, hE, he2v, he1v, hv1v, hs2v, hpoint1v, hpointv,
      hsv, hv2v, List.map_take, List.map_drop, List.map_append]
    rfl
  obtain ⟨⟨r2, t4⟩, hr2, hwf4, hc4, hg4, hgood4, hag4⟩ := verify_layers_spec roots t3 shape
    logSteps _ hwf3 hc3' hg3 hshape hpack hfirst
  rw [hfirstv] at hag4
  rust_steps [Multilinear.branch_ok committed, hv, hi3, he, he1, he2, hs2, hv1, hv2, hr2]
  cases r2 with
  | Err e =>
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t4 hwf4 hc4 hg4 (Whir.runV_none_bind hag4)⟩
  | Ok claim =>
  have hclaim : ClaimFits logSteps claim := hgood4 claim rfl
  rw [Whir.runV_some_bind (show _ = some (toClaim claim, toVState roots t4) from hag4)]
  -- the batched opening claim and its sumcheck
  obtain ⟨gamma, t5, hgam, hwf5, hc5, hg5, hrun5⟩ := Transcript.sample_spec roots t4 hwf4
  have hc5' : t5.checked = true := hc5.trans hc4
  rw [Whir.runV_some_bind hrun5]
  obtain ⟨e3, he3, he3v⟩ := E.mul_spec gamma input_value
  obtain ⟨e4, he4, he4v⟩ := E.add_spec committed e3
  obtain ⟨e5, he5, he5v⟩ := E.mul_spec gamma e4
  obtain ⟨value, hvalue, hvaluev⟩ := E.add_spec claim.value e5
  obtain ⟨i5, hi5, hi5v⟩ := Multilinear.usize_add shape.log_steps 6#usize (by
    rw [hls]; exact hfit')
  have hi5v : i5.val = logSteps + qkeccakSlotBits := by rw [hi5v, hls]; rfl
  obtain ⟨v3, hv3, hv3v⟩ := Library.from_elem
    (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) Whir.option_clone
    none i5
  obtain ⟨r3, t6, hr3, hwf6, hc6, hg6, hag6⟩ := Transcript.sumcheck_spec roots t5 value 3#usize
    v3 hwf5 hg5 (by
      intro e he
      rw [hv3v] at he
      rw [List.eq_of_mem_replicate he]
      decide)
  have hc6' : t6.checked = true := hc6.trans hc5'
  have hnones : v3.val.map (Option.map toE) =
      List.replicate (logSteps + qkeccakSlotBits) none := by
    rw [hv3v, hi5v]
    exact List.map_replicate
  have hvalE : toE value = (toClaim claim).value +
      toE gamma * (toE committed + toE gamma * toE input_value) := by
    rw [hvaluev, he5v, he4v, he3v]
    rfl
  rw [hnones, hvalE] at hag6
  rust_steps [Multilinear.branch_ok claim, hgam, he3, he4, he5, hvalue, slot_bits_spec hshape,
    hi5, hv3, Library.vec_deref v3, hr3]
  cases r3 with
  | Err e =>
    have hrun6 : runV (sumcheck ((toClaim claim).value +
        toE gamma * (toE committed + toE gamma * toE input_value)) 3
        (List.replicate (logSteps + qkeccakSlotBits) none)) (toVState roots t5) = none := hag6
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t6 hwf6 hc6' hg6 (Whir.runV_none_bind hrun6)⟩
  | Ok pv =>
  obtain ⟨«at», value1⟩ := pv
  have hrun6 : runV (sumcheck ((toClaim claim).value +
      toE gamma * (toE committed + toE gamma * toE input_value)) 3
      (List.replicate (logSteps + qkeccakSlotBits) none)) (toVState roots t5) =
      some ((toEs «at», toE value1), toVState roots t6) := hag6
  have hatl : «at».val.length = logSteps + 6 := by
    have := Whir.runV_sumcheck_length 3 _ _ hrun6
    rw [List.length_replicate, toEs, List.length_map] at this
    exact this
  rw [Whir.runV_some_bind hrun6]
  obtain ⟨r4, t7, hr4, hwf7, hc7, hg7, hag7⟩ := Transcript.next_scalars_spec roots t6 64#usize
    hwf6 hg6
  have hc7' : t7.checked = true := hc7.trans hc6'
  rust_steps [Multilinear.branch_ok («at», value1), hr4]
  cases r4 with
  | Err e =>
    have hrun7 : runV (VerifierProgram.readScalars kBits) (toVState roots t6) = none := hag7
    rust_steps [Multilinear.branch_err e]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ e) _).trans rfl,
      Post.err _ _ _ _ e t7 hwf7 hc7' hg7 (Whir.runV_none_bind hrun7)⟩
  | Ok slices =>
  have hrun7 : runV (VerifierProgram.readScalars kBits) (toVState roots t6) =
      some (toEs slices, toVState roots t7) := hag7
  have hsll : slices.val.length = 64 := by
    have := Whir.runV_readScalars_length _ hrun7
    rw [toEs, List.length_map] at this
    exact this
  rw [Whir.runV_some_bind hrun7]
  -- the opening's weights at the sumcheck's point
  obtain ⟨step, slot, hsplit, hstepv, hslotv⟩ := RingSwitch.split_at «at» shape.log_steps (by
    show shape.log_steps.val ≤ «at».val.length
    rw [hls, hatl]; omega)
  rw [hls] at hstepv hslotv
  have hstepl : step.val.length = logSteps := by
    rw [hstepv, List.length_take, hatl]; omega
  have hslotl : slot.val.length = 6 := by
    rw [hslotv, List.length_drop, hatl]; omega
  have h64 : (64 : ℕ) ≤ Usize.max := by scalar_tac
  obtain ⟨slots, hslots, hslotsv⟩ := Multilinear.eq_kernel_spec slot (by
    have : (2 : ℕ) ^ slot.val.length = 64 := by rw [hslotl]; rfl
    exact this.trans_le h64)
  have hslotsl : slots.val.length = 64 := by
    have := congrArg List.length hslotsv
    rw [List.length_map, Bus.eqKernel_length, List.length_map, hslotl] at this
    exact this
  obtain ⟨low, pack, hsplit2, hlowv, hpackv⟩ := RingSwitch.split_at step 4#usize (by
    show 4 ≤ step.val.length; omega)
  have hlowv : low.val = step.val.take 4 := hlowv
  have hpackv : pack.val = step.val.drop 4 := hpackv
  have hlowl : low.val.length = 4 := by
    rw [hlowv, List.length_take, hstepl]; omega
  have hpackl : pack.val.length = logSteps - 4 := by
    rw [hpackv, List.length_drop, hstepl]
  obtain ⟨r5, hr5, hr5v⟩ := Multilinear.multilinear_eval_spec field.E.Insts.CoreMarkerCopy
    (core.convert.Into.Blanket (core.convert.From.Blanket field.E)) id (fun _ ↦ rfl) claim.mu low
    (fun _ ↦ by
      have : (2 : ℕ) ^ low.val.length = 16 := by rw [hlowl]; rfl
      exact this.trans_le (by omega))
  rw [ite_eq_left ⟨(by show low.val.length < 64; omega), (by
    show claim.mu.val.length = 2 ^ low.val.length
    rw [hlowl]; exact hclaim.mu)⟩] at hr5v
  obtain ⟨val4, rfl, hval4v⟩ := hr5v
  obtain ⟨i6, hi6, hi6v⟩ := pack_bits_spec hshape hpack
  have hpl : claim.point.val.length = logSteps - 4 + 1 := hclaim.point
  obtain ⟨s6, hs6, hs6v⟩ := Bus.vec_index_to claim.point i6 (by
    show i6.val ≤ claim.point.val.length
    rw [hi6v, hpl]; omega)
  obtain ⟨e6, he6, he6v⟩ := Multilinear.eq_eval_spec s6 pack (by
    show s6.val.length = pack.val.length
    rw [hs6v, List.length_take, hi6v, hpl, hpackl]; omega)
  obtain ⟨on_inputs, honi, honiv⟩ := E.mul_spec val4 e6
  obtain ⟨on_instance, honinst, honinstv⟩ := Multilinear.eq_eval_spec «instance» step (by
    show «instance».val.length = step.val.length
    rw [hil, hstepl])
  obtain ⟨inputs_row, hir, hirv⟩ := slot_row_spec shape logSteps claim 0#usize 2#usize slots
    hshape hpack hclaim.point hclaim.weights (by decide) hslotsl
  obtain ⟨committed_row, hcr, hcrv⟩ := slot_row_spec shape logSteps
    { value := e2, mu := v1, point := point1, weights := v2 } 1#usize 1#usize slots hshape hpack
    hfirst.point hfirst.weights (by decide) hslotsl
  rw [hfirstv] at hcrv
  obtain ⟨words_row, hwr, hwrv⟩ := input_slice_weights_spec inputs slots
  obtain ⟨weights1, hw1, hw1v⟩ := opening_weights_spec gamma on_inputs on_instance inputs_row
    committed_row words_row
  have hw1l : weights1.val.length = 64 := by
    have := congrArg List.length hw1v
    rw [toEs, List.length_map, List.length_map, List.length_range] at this
    exact this
  obtain ⟨e7, he7, he7v⟩ := Multilinear.dot_spec weights1 slices (by
    show weights1.val.length = slices.val.length
    rw [hw1l, hsll])
  rust_steps [Multilinear.branch_ok slices,
    (Transcript.checked_spec t7).trans (congrArg ok hc7')]
  rw [ite_eq_left rfl]
  rust_steps [Library.vec_deref «at», hsplit, hslots, hsplit2, Library.vec_deref claim.mu, hr5,
    Multilinear.branch_ok val4, hi6, hs6, he6, honi, honinst, Library.vec_deref slots, hir, hi3,
    hcr, hwr, Whir.with_capacity_ok field.E 64#usize, hw1, Library.vec_deref weights1,
    Library.vec_deref slices, he7, E.eq_spec e7 value1]
  have hwE : toEs weights1 = openingWeights logSteps («instance».val.map toE)
      (keccakFirstClaim («instance».val.map toE) (toEs segment)
        (output.val.map toE, toE output_value) (toE committed)) (toClaim claim) (toE gamma)
      (inputs.val.map toE) (toEs «at») := by
    rw [hw1v, honiv, hval4v, he6v, honinstv, hirv, hcrv, hwrv, hslotsv, hs6v, hi6v, hpackv, hlowv,
      hstepv, hslotv]
    simp only [List.map_take, List.map_drop]
    rfl
  have hcond : toE e7 = dot (openingWeights logSteps («instance».val.map toE)
      (keccakFirstClaim («instance».val.map toE) (toEs segment)
        (output.val.map toE, toE output_value) (toE committed)) (toClaim claim) (toE gamma)
      (inputs.val.map toE) (toEs «at»)) (toEs slices) := by
    rw [he7v, ← hwE]
    rfl
  by_cases hchk : toE e7 = toE value1
  swap
  · rust_steps [Multilinear.require_false _ _ (decide_eq_false hchk), Multilinear.branch_err _]
    exact ⟨_, (bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl,
      Post.err _ _ _ _ _ t7 hwf7 hc7' hg7
        (Whir.runV_require_bind_neg fun hh ↦ hchk (hcond.trans hh))⟩
  rust_steps [Multilinear.require_true _ _ (decide_eq_true hchk), Multilinear.branch_ok ()]
  rw [Whir.runV_require_bind_pos (hcond.symm.trans hchk), runV_ret]
  exact ⟨_, rfl, hwf7, hc7', hg7, (by rintro _ ⟨rfl⟩; exact ⟨hatl, hsll⟩), rfl⟩

end VerifierProofs.KeccakGkr
