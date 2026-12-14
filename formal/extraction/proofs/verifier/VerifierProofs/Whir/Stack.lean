import VerifierProofs.Whir.Subspace

/-!
# The weights as data: `StackWeight::at`, `stacked_basis`, `GluedWeight::at`, `terminal_weight`

The patched Rust holds each weight closure of the source as data with an `at` method
(`patches/pre/14-claim-weights-as-data.patch`). Each is the statement's weight function
(`toWeight`, `toGluedWeight`) on a point it takes (`Fits`).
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

/-- `&s[..e]` within the slice. -/
theorem Whir.slice_index_to {T : Type} (s : Slice T) (e : Std.Usize) (h : e.val ≤ s.length) :
    ∃ r : Slice T, core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { «end» := e } = ok r ∧ r.val = s.val.take e.val := by
  have hb : e.val ≤ s.val.length := h
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]
  simp only [Aeneas.Std.bind_ok, UScalar.le_equiv, Slice.len_val, Slice.length, hb, ↓reduceIte]
  have h0 : (0#usize).val ≤ e.val ∧ True := ⟨by simp, trivial⟩
  rw [ite_eq_left h0]
  simp only [Aeneas.Std.bind_ok]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-- **`StackWeight::at`**: the statement's weight at the point, of the length the weight takes. -/
theorem StackWeight.at_spec (w : StackWeight) (x : Slice field.E)
    (h : StackWeight.Fits w x.length) :
    ∃ e, StackWeight.at w x = ok e ∧ toE e = toWeight w (x.val.map toE) := by
  unfold StackWeight.at
  cases w with
  | Eq point =>
    obtain ⟨e, he, hev⟩ := Multilinear.eq_eval_spec point x h
    exact ⟨e, (bind_of_eq (Library.vec_deref point) _).trans he, hev⟩
  | Ring weight =>
    obtain ⟨e, he, hev⟩ := RingSwitch.weight_at_spec weight x h
    exact ⟨e, he, hev⟩
  | Placed placement weight =>
    obtain ⟨hv, hle, hw, hp⟩ := h
    obtain ⟨e, he, hev⟩ := Multilinear.Placement.eq_above_spec placement x hv hle hw
    obtain ⟨s, hs, hsv⟩ := Whir.slice_index_to x placement.variables hle
    obtain ⟨e1, he1, he1v⟩ := RingSwitch.weight_at_spec weight s (by
      simp only [Slice.length, hsv, List.length_take]
      simp only [Slice.length] at hp hle
      omega)
    obtain ⟨c, hc, hcv⟩ := E.mul_spec e e1
    refine ⟨c, ?_, ?_⟩
    · exact (bind_of_eq he _).trans ((bind_of_eq hs _).trans ((bind_of_eq he1 _).trans hc))
    · rw [hcv, hev, he1v, hsv, List.map_take]
      rfl


/-- **`stacked_basis`**: the basis `verifyStackedOpening` hands `verifyWhir`. `dot` asserts as
many scales as claims. -/
theorem stacked_basis_spec (scales : Slice field.E) (claims : Slice (StackWeight × field.E))
    (point : Slice field.E) (hlen : scales.length = claims.length)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 point.length) :
    ∃ e, stacked_basis scales claims point = ok e ∧
      toE e = stackedBasis (scales.val.map toE) (toStackClaims claims.val) (point.val.map toE) := by
  obtain ⟨w0, hw0, hw0v⟩ := Loops.vec_new field.E
  have hloop : ∃ weights : alloc.vec.Vec field.E,
      stacked_basis_loop { start := 0#usize, «end» := Slice.len claims } claims point w0 =
        ok weights ∧
      weights.val.map toE = (toStackClaims claims.val).map fun c ↦ c.1 (point.val.map toE) := by
    unfold stacked_basis_loop
    refine Loops.range_loop _ (Slice.len claims)
      (fun i (acc : alloc.vec.Vec field.E) ↦ acc.val.map toE =
        ((toStackClaims claims.val).take i).map fun c ↦ c.1 (point.val.map toE)) _ ?_ ?_
      0#usize w0 (by scalar_tac) (by simp [hw0v])
    · intro i acc hi hinv
      refine ⟨acc, ?_, ?_⟩
      · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
      · have hi2 : claims.val.length ≤ i.val := by simpa using hi.ge
        rw [hinv, List.take_of_length_le (by simpa [toStackClaims] using hi2)]
    · intro i acc hi hinv
      obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len claims) hi
      obtain ⟨c, hc, hcv⟩ := Library.slice_index claims i (by simpa using hi)
      obtain ⟨e, he, hev⟩ := StackWeight.at_spec c.1 point (hfit c (List.mem_of_getElem? hcv))
      have hacc : acc.val.length = i.val := by
        have := congrArg List.length hinv
        simp [toStackClaims] at this
        have hi2 : i.val < claims.val.length := by simpa using hi
        omega
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc e (by
        have := claims.property
        have hi2 : i.val < claims.val.length := by simpa using hi
        simp [Slice.length, hacc]; omega)
      refine ⟨i', acc', hi', ?_, ?_⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans ((bind_of_eq he _).trans
          ((bind_of_eq hpush _).trans rfl)))
      · rw [hacc', List.map_append, hinv, hi', List.take_add_one]
        simp [toStackClaims, hcv, hev, toStackClaim]
  obtain ⟨weights, hweights, hweightsv⟩ := hloop
  obtain ⟨e, he, hev⟩ := Multilinear.dot_spec scales weights (by
    have := congrArg List.length hweightsv
    simp [toStackClaims] at this
    simp [Slice.length] at hlen ⊢
    omega)
  refine ⟨e, ?_, ?_⟩
  · unfold stacked_basis
    exact (bind_of_eq (Library.slice_len claims) _).trans ((bind_of_eq hw0 _).trans
      ((bind_of_eq hweights _).trans ((bind_of_eq (Library.vec_deref weights) _).trans he)))
  · rw [hev, hweightsv]; rfl


namespace Whir

/-- **`GluedWeight::at`**: the statement's glued weight at the point. -/
theorem GluedWeight.at_spec (w : whir.GluedWeight) (x : Slice field.E)
    (h : GluedWeight.Fits w x.length) :
    ∃ e, whir.GluedWeight.at w x = ok e ∧ toE e = toGluedWeight w (x.val.map toE) := by
  unfold whir.GluedWeight.at
  cases w with
  | Ood oodPoint =>
    obtain ⟨e, he, hev⟩ := Multilinear.eq_eval_spec oodPoint x h
    exact ⟨e, (bind_of_eq (Library.vec_deref oodPoint) _).trans he, hev⟩
  | Queries mu queries queryWeights =>
    obtain ⟨e, he, hev⟩ := induced_weight_spec mu queries queryWeights x h
    exact ⟨e, (bind_of_eq (Library.vec_deref queries) _).trans
      ((bind_of_eq (Library.vec_deref queryWeights) _).trans he), hev⟩


/-- **`terminal_weight`**: the weight of `whirLevels`' terminal check, the stacked basis at the
point rotated left by the lane fold, then each glued claim's weight from its level on. The Rust
slices the point at the lane fold and at each glued claim's start. -/
theorem terminal_weight_spec (scales : Slice field.E) (claims : Slice (StackWeight × field.E))
    (glued : Slice whir.GluedClaim) (point : Slice field.E) (lane_folds : Std.Usize)
    (hlen : scales.length = claims.length) (hlf : lane_folds.val ≤ point.length)
    (hfit : ∀ c ∈ claims.val, StackWeight.Fits c.1 point.length)
    (hglued : ∀ g ∈ glued.val, g.fold_start.val ≤ point.length ∧
      GluedWeight.Fits g.weight (point.length - g.fold_start.val)) :
    ∃ e, whir.terminal_weight scales claims glued point lane_folds = ok e ∧
      toE e = (glued.val.map toGlued).foldl
        (fun weight g ↦ weight + g.scalar * g.weightAt ((point.val.map toE).drop g.foldStart))
        (stackedBasis (scales.val.map toE) (toStackClaims claims.val)
          ((point.val.map toE).drop lane_folds.val ++ (point.val.map toE).take lane_folds.val)) := by
  have hlf' : lane_folds.val ≤ point.val.length := hlf
  obtain ⟨s, hs, hsv⟩ := Library.slice_index_from point lane_folds hlf
  obtain ⟨rotated, hrotated, hrotatedv⟩ :=
    Library.to_vec field.E.Insts.CoreCloneClone Multilinear.E.clone_eq s
  obtain ⟨s1, hs1, hs1v⟩ := slice_index_to point lane_folds hlf
  obtain ⟨rotated1, hrotated1, hrotated1v⟩ := Library.extend_from_slice
    field.E.Insts.CoreCloneClone Multilinear.E.clone_eq rotated s1 (by
      have := point.property
      simp only [Slice.length, hrotatedv, hsv, hs1v, List.length_drop, List.length_take]
      omega)
  have hrl : rotated1.length = point.length := by
    simp only [Slice.length, hrotated1v, hrotatedv, hsv, hs1v, List.length_append,
      List.length_drop, List.length_take]
    omega
  obtain ⟨weight, hweight, hweightv⟩ := stacked_basis_spec scales claims rotated1 hlen
    (fun c hc ↦ hrl ▸ hfit c hc)
  have hloop : ∃ e, whir.terminal_weight_loop { start := 0#usize, «end» := Slice.len glued }
        glued point weight = ok e ∧
      toE e = (glued.val.map toGlued).foldl
        (fun weight g ↦ weight + g.scalar * g.weightAt ((point.val.map toE).drop g.foldStart))
        (toE weight) := by
    unfold whir.terminal_weight_loop
    refine Loops.range_loop _ (Slice.len glued)
      (fun i (acc : field.E) ↦ toE acc = ((glued.val.map toGlued).take i).foldl
        (fun weight g ↦ weight + g.scalar * g.weightAt ((point.val.map toE).drop g.foldStart))
        (toE weight)) _ ?_ ?_ 0#usize weight (by scalar_tac) (by simp)
    · intro i acc hi hinv
      refine ⟨acc, ?_, ?_⟩
      · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
      · have hi2 : glued.val.length ≤ i.val := by simpa using hi.ge
        rw [hinv, List.take_of_length_le (by simpa using hi2)]
    · intro i acc hi hinv
      obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len glued) hi
      obtain ⟨gc, hgc, hgcv⟩ := Library.slice_index glued i (by simpa using hi)
      obtain ⟨hstart, hgfit⟩ := hglued gc (List.mem_of_getElem? hgcv)
      obtain ⟨sg, hsg, hsgv⟩ := Library.slice_index_from point gc.fold_start hstart
      obtain ⟨e, he, hev⟩ := GluedWeight.at_spec gc.weight sg (by
        have : sg.length = point.length - gc.fold_start.val := by
          simp [Slice.length, hsgv]
        rw [this]; exact hgfit)
      obtain ⟨e1, he1, he1v⟩ := E.mul_spec gc.scalar e
      obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e1
      refine ⟨i', acc', hi', ?_, ?_⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hgc _).trans ((bind_of_eq hsg _).trans
          ((bind_of_eq he _).trans ((bind_of_eq he1 _).trans ((bind_of_eq hacc' _).trans rfl)))))
      · rw [hacc'v, hinv, hi', List.take_add_one, List.foldl_append, he1v, hev, hsgv]
        simp [hgcv, toGlued]
  obtain ⟨e, he, hev⟩ := hloop
  refine ⟨e, ?_, ?_⟩
  · unfold whir.terminal_weight
    exact (bind_of_eq hs _).trans ((bind_of_eq hrotated _).trans ((bind_of_eq hs1 _).trans
      ((bind_of_eq hrotated1 _).trans ((bind_of_eq (Library.vec_deref rotated1) _).trans
      ((bind_of_eq hweight _).trans ((bind_of_eq (Library.slice_len glued) _).trans he))))))
  · rw [hev, hweightv, hrotated1v, hrotatedv, hsv, hs1v, List.map_append, List.map_drop,
      List.map_take]


end Whir

end VerifierProofs
