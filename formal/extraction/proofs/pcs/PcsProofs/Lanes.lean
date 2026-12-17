import PcsProofs.Lanes.Ops

/-!
# `stable_primitives::field::lanes`: eight values side by side

The portable lane types the prover's kernels compute with: `F64x8` and `F192x8`, eight field
elements, and `Acc8`, eight unreduced products whose sums are reduced once. In the extraction
each is an array of eight, so a lane value stands for the list of what its eight entries stand
for (`es`, `ks`), and an operation is the field's, entry by entry.

A product is stated with its reduction, as the pair the callers run, and as the `*` and
`mul_base` that run the pair. An `Acc8` stands, entry by entry, for what its unreduced values
reduce to (`Field.redU`): the unreduced products and `Acc8::reduce` are stated on that in
`Lanes/Ops.lean`, with the proofs' steps. `Acc8`'s own sum and `Acc8::sum`, which `dot` runs,
are `Field.acc_add_spec` and `Field.acc_sum_spec`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open PcsProofs.Field
open stable_primitives.field.lanes

namespace PcsProofs.Lanes

/-! ## Arrays in and out -/

/-- `F192x8::from_array` is the array. -/
theorem from_array_spec (a : Std.Array F192 8#usize) : portable.F192x8.from_array a = ok a := rfl

/-- `F192x8::to_array` is the lane's array. -/
theorem to_array_spec (a : portable.F192x8) : portable.F192x8.to_array a = ok a := rfl

/-- `F64x8::from_array` is the array. -/
theorem f64_from_array_spec (k : Std.Array F64 8#usize) : portable.F64x8.from_array k = ok k := rfl

/-- `F64x8::to_array` is the lane's array. -/
theorem f64_to_array_spec (k : portable.F64x8) : portable.F64x8.to_array k = ok k := rfl

/-- `F192x8::splat` is eight copies. -/
theorem splat_spec (e : F192) :
    ∃ a, portable.F192x8.splat e = ok a ∧ es a.val = List.replicate 8 (toE e) := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 8#usize
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl) e
  refine ⟨a, ?_, by rw [es, hav, List.map_replicate]; rfl⟩
  unfold portable.F192x8.splat
  rw [ha, Aeneas.Std.bind_ok]

/-- `F64x8::splat` is eight copies. -/
theorem f64_splat_spec (k : F64) :
    ∃ a, portable.F64x8.splat k = ok a ∧ ks a.val = List.replicate 8 (toK k) := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 8#usize
    stable_primitives.field.gf2_64.F64.Insts.CoreCloneClone (fun _ ↦ rfl) k
  refine ⟨a, ?_, by rw [ks, hav, List.map_replicate]; rfl⟩
  unfold portable.F64x8.splat
  rw [ha, Aeneas.Std.bind_ok]

/-- `expect` on an `Ok` is its value. -/
private theorem expect_ok {T : Type} (a : T) (msg : Str) :
    core.result.Result.expect core.array.TryFromSliceError.Insts.CoreFmtDebug
      (core.result.Result.Ok a) msg = ok a := rfl

/-- A slice of eight, as an array. -/
private theorem try_from_eight {T : Type} (s : Slice T) (h : s.length = 8) :
    ∃ a : Std.Array T 8#usize,
      core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from 8#usize s =
        ok (core.result.Result.Ok a) ∧ a.val = s.val := by
  have h' : s.val.length = (8#usize : Std.Usize).val := h
  refine ⟨Std.Array.make 8#usize s.val h', ?_, by simp [Std.Array.make]⟩
  unfold core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
  exact dite_eq_left h'

/-- `F192x8::load` of eight elements is the eight. -/
theorem load_spec (s : Slice F192) (h : s.length = 8) :
    ∃ a, F192x8.load s = ok a ∧ es a.val = es s.val := by
  obtain ⟨a, ha, hav⟩ := try_from_eight s h
  refine ⟨a, ?_, by rw [hav]⟩
  unfold F192x8.load
  exact (Keccak256Proofs.bind_of_eq ha _).trans
    ((Keccak256Proofs.bind_of_eq (expect_ok _ _) _).trans rfl)

/-- `F64x8::load` of eight words is the eight. -/
theorem f64_load_spec (s : Slice F64) (h : s.length = 8) :
    ∃ a, F64x8.load s = ok a ∧ ks a.val = ks s.val := by
  obtain ⟨a, ha, hav⟩ := try_from_eight s h
  refine ⟨a, ?_, by rw [hav]⟩
  unfold F64x8.load
  exact (Keccak256Proofs.bind_of_eq ha _).trans
    ((Keccak256Proofs.bind_of_eq (expect_ok _ _) _).trans rfl)

/-- `F192x8::store` over eight elements leaves the lane's eight. -/
theorem store_spec (a : portable.F192x8) (d : Slice F192) (h : d.length = 8) :
    ∃ s, F192x8.store a d = ok s ∧ es s.val = es a.val := by
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice a
  have hlen : d.length = s.length := by
    have h1 : s.val.length = a.val.length := congrArg List.length hsv
    have h2 : a.val.length = 8 := a.property
    show d.val.length = s.val.length
    rw [h1, h2]
    exact h
  refine ⟨s, ?_, by rw [hsv]⟩
  unfold F192x8.store
  exact (Keccak256Proofs.bind_of_eq (to_array_spec a) _).trans
    ((Keccak256Proofs.bind_of_eq hs _).trans (PcsProofs.Ntt.copy_from_slice
      stable_primitives.field.gf2_64x3.F192.Insts.CoreMarkerCopy (fun _ ↦ rfl) d s hlen))

/-! ## The sum -/

/-- `F192x8`'s sum is `E`'s, entry by entry. -/
theorem add_spec (a b : portable.F192x8) :
    ∃ c, portable.F192x8.Insts.CoreOpsArithAddF192x8F192x8.add a b = ok c ∧
      es c.val = List.zipWith (· + ·) (es a.val) (es b.val) :=
  xor_spec a b

/-! ## The products -/

/-- `F192x8`'s unreduced product, reduced, is `E`'s, entry by entry. -/
theorem mul_reduce_spec (a b : portable.F192x8) :
    ∃ u c, portable.F192x8.mul_unreduced a b = ok u ∧ portable.Acc8.reduce u = ok c ∧
      es c.val = List.zipWith (· * ·) (es a.val) (es b.val) := by
  obtain ⟨u, hu, huv⟩ := lanes_mul_unreduced_spec a b
  obtain ⟨c, hc, hcv⟩ := acc_reduce_spec u
  exact ⟨u, c, hu, hc, hcv.trans huv⟩

/-- `F192x8`'s product is `E`'s, entry by entry. -/
theorem mul_spec (a b : portable.F192x8) :
    ∃ c, portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul a b = ok c ∧
      es c.val = List.zipWith (· * ·) (es a.val) (es b.val) := by
  obtain ⟨u, c, hu, hc, hcv⟩ := mul_reduce_spec a b
  refine ⟨c, ?_, hcv⟩
  unfold portable.F192x8.Insts.CoreOpsArithMulF192x8F192x8.mul
  rw [hu, Aeneas.Std.bind_ok, hc]

/-- `F192x8`'s unreduced product with `K` words, reduced, is `E`'s with each word embedded,
entry by entry. -/
theorem mul_base_reduce_spec (a : portable.F192x8) (k : portable.F64x8) :
    ∃ u c, portable.F192x8.mul_base_unreduced a k = ok u ∧ portable.Acc8.reduce u = ok c ∧
      es c.val = List.zipWith (fun x y ↦ x * ofK y) (es a.val) (ks k.val) := by
  obtain ⟨u, hu, huv⟩ := mul_base_unreduced_spec a k
  obtain ⟨c, hc, hcv⟩ := acc_reduce_spec u
  exact ⟨u, c, hu, hc, hcv.trans huv⟩

/-- `F192x8::mul_base` is `E`'s product with each word embedded, entry by entry. -/
theorem mul_base_spec (a : portable.F192x8) (k : portable.F64x8) :
    ∃ c, F192x8.mul_base a k = ok c ∧
      es c.val = List.zipWith (fun x y ↦ x * ofK y) (es a.val) (ks k.val) := by
  obtain ⟨u, c, hu, hc, hcv⟩ := mul_base_reduce_spec a k
  refine ⟨c, ?_, hcv⟩
  unfold F192x8.mul_base
  rw [hu, Aeneas.Std.bind_ok, hc]

end PcsProofs.Lanes
