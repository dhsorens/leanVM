import PcsProofs.Field.Base
import VerifierProofs.KeccakGkr.SumsKernel

/-!
# Sums of unreduced products

`F192Unreduced`'s XOR is `E`'s sum on what the values stand for, and `Acc8`, eight unreduced
values side by side, stands for the sum of the eight (`sumA`): `F192x8::mul_unreduced` puts the
eight products there, `Acc8`'s sum adds two entry by entry, and `Acc8::sum` reduces their XOR.
`dot` runs on these.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier
open VerifierProofs.Field (clmulBits reduceBits redK)
open stable_primitives.field

namespace PcsProofs.Field

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## `F192Unreduced`'s XOR -/

/-- `bitxor`, on the entries. -/
def xorU (u v : gf2_64x3.F192Unreduced) : gf2_64x3.F192Unreduced :=
  Array.make 3#usize [u.val[0]! ^^^ v.val[0]!, u.val[1]! ^^^ v.val[1]!, u.val[2]! ^^^ v.val[2]!]

/-- A small counter's next value. -/
theorem usize_succ (k k' : Std.Usize) (h : k'.val = k.val + 1) : k + 1#usize = ok k' := by
  obtain ⟨z, hz, hv⟩ := VerifierProofs.Field.usize_add k 1#usize (by scalar_tac)
  rw [hz]
  exact congrArg ok ((UScalar.eq_equiv _ _).2 (by rw [hv, h]; rfl))

/-- **`bitxor`** returns `xorU`: the loop's three steps. -/
theorem bitxor_eq (u v : gf2_64x3.F192Unreduced) :
    gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorF192UnreducedF192Unreduced.bitxor u v =
      ok (xorU u v) := by
  obtain ⟨x, y, z, rfl⟩ := array3_eq u
  obtain ⟨x', y', z', rfl⟩ := array3_eq v
  have h0 : gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
      (Array.make 3#usize [x, y, z]) (Array.make 3#usize [x', y', z']) 0#usize =
      ok (.cont (Array.make 3#usize [x ^^^ x', y, z], Array.make 3#usize [x', y', z'],
        1#usize)) := by
    unfold gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
    simp [index3_0, lift, Array.update, usize_succ 0#usize 1#usize rfl]
    rfl
  have h1 : gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
      (Array.make 3#usize [x ^^^ x', y, z]) (Array.make 3#usize [x', y', z']) 1#usize =
      ok (.cont (Array.make 3#usize [x ^^^ x', y ^^^ y', z], Array.make 3#usize [x', y', z'],
        2#usize)) := by
    unfold gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
    simp [index3_1, lift, Array.update, usize_succ 1#usize 2#usize rfl]
    rfl
  have h2 : gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
      (Array.make 3#usize [x ^^^ x', y ^^^ y', z]) (Array.make 3#usize [x', y', z']) 2#usize =
      ok (.cont (Array.make 3#usize [x ^^^ x', y ^^^ y', z ^^^ z'],
        Array.make 3#usize [x', y', z'], 3#usize)) := by
    unfold gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
    simp [index3_2, lift, Array.update, usize_succ 2#usize 3#usize rfl]
    rfl
  have h3 : gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
      (Array.make 3#usize [x ^^^ x', y ^^^ y', z ^^^ z']) (Array.make 3#usize [x', y', z'])
      3#usize = ok (.done (Array.make 3#usize [x ^^^ x', y ^^^ y', z ^^^ z'])) := by
    unfold gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop.body
    simp
  unfold gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorF192UnreducedF192Unreduced.bitxor
    gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign
    gf2_64x3.F192Unreduced.Insts.CoreOpsBitBitXorAssignF192Unreduced.bitxor_assign_loop
  rw [Keccak256Proofs.Permutation.loop_cont _ _ _ h0,
    Keccak256Proofs.Permutation.loop_cont _ _ _ h1,
    Keccak256Proofs.Permutation.loop_cont _ _ _ h2,
    Keccak256Proofs.Permutation.loop_done _ _ _ h3]
  rfl

/-- **`xorU` stands for the sum.** -/
theorem redU_xorU (u v : gf2_64x3.F192Unreduced) : redU (xorU u v) = redU u + redU v := by
  rw [xorU, redU_make, VerifierProofs.Field.redK_bv_xor, VerifierProofs.Field.redK_bv_xor,
    VerifierProofs.Field.redK_bv_xor]
  rfl

/-- **`F192Unreduced::ZERO`** stands for `0`. -/
theorem unreduced_zero_spec : ∃ z, gf2_64x3.F192Unreduced.ZERO = ok z ∧ redU z = 0 := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 3#usize core.U128.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u128
  refine ⟨a, ?_, ?_⟩
  · unfold gf2_64x3.F192Unreduced.ZERO
    rw [ha, Aeneas.Std.bind_ok]
  · obtain ⟨x, y, z, rfl⟩ := array3_eq a
    obtain ⟨rfl, rfl, rfl⟩ : x = 0#u128 ∧ y = 0#u128 ∧ z = 0#u128 := by
      simpa [List.replicate] using hav
    rfl

/-! ## Lists read by index -/

/-- A list built entry by entry from two lists of its length is their `zipWith`. -/
theorem range_map_zipWith {α β γ : Type} [Inhabited α] [Inhabited β] (f : α → β → γ)
    (a : List α) (b : List β) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    (List.range n).map (fun i ↦ f a[i]! b[i]!) = List.zipWith f a b := by
  apply List.ext_getElem
  · simp [ha, hb]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    simp [List.getElem?_eq_getElem (show i < a.length by omega),
      List.getElem?_eq_getElem (show i < b.length by omega)]

/-- The sum of two lists of one length added entry by entry. -/
theorem sumE_zipWith_add : ∀ (a b : List E), a.length = b.length →
    sumE (List.zipWith (· + ·) a b) = sumE a + sumE b
  | [], [], _ => by simp [VerifierProofs.Bus.sumE_nil]
  | x :: a, y :: b, h => by
    rw [List.zipWith_cons_cons, VerifierProofs.Bus.sumE_cons, VerifierProofs.Bus.sumE_cons,
      VerifierProofs.Bus.sumE_cons, sumE_zipWith_add a b (by simpa using h)]
    ring

/-! ## `Acc8` -/

/-- The `E` element an `Acc8` stands for: the sum of what its eight entries stand for. -/
def sumA (acc : lanes.portable.Acc8) : E := sumE (acc.val.map redU)

/-- **`F192x8::mul_unreduced`** holds the eight products. -/
theorem lanes_mul_unreduced_spec (a b : lanes.portable.F192x8) :
    ∃ u, lanes.portable.F192x8.mul_unreduced a b = ok u ∧
      u.val.map redU = List.zipWith (· * ·) (es a.val) (es b.val) := by
  obtain ⟨u, hu, huv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    lanes.portable.F192x8.mul_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced
    (a, b) (fun i ↦ mulU a.val[i]! b.val[i]!) (by
      intro i hi
      simp only [lanes.portable.F192x8.mul_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced.call_mut,
        Aeneas.Std.bind_ok, mul_unreduced_eq]
      show (do
        let f ← Array.index_usize a i
        let f1 ← Array.index_usize b i
        ok (mulU f f1, a, b)) = _
      exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i hi) _).trans
        ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq b i hi) _).trans rfl))
  refine ⟨u, ?_, ?_⟩
  · unfold lanes.portable.F192x8.mul_unreduced
    rw [hu, Aeneas.Std.bind_ok]
  · rw [huv, List.map_map, es, es, List.zipWith_map,
      ← range_map_zipWith (fun x y ↦ toE x * toE y) a.val b.val 8 a.property b.property]
    exact List.map_congr_left fun i _ ↦ redU_mulU _ _

/-- **`Acc8`'s sum** adds what the two stand for. -/
theorem acc_add_spec (a b : lanes.portable.Acc8) :
    ∃ c, lanes.portable.Acc8.Insts.CoreOpsArithAddAcc8Acc8.add a b = ok c ∧
      c.val.map redU = List.zipWith (· + ·) (a.val.map redU) (b.val.map redU) := by
  obtain ⟨c, hc, hcv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    lanes.portable.Acc8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced
    (a, b) (fun i ↦ xorU a.val[i]! b.val[i]!) (by
      intro i hi
      simp only [lanes.portable.Acc8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced.call_mut,
        Aeneas.Std.bind_ok, bitxor_eq]
      show (do
        let fu ← Array.index_usize a i
        let fu1 ← Array.index_usize b i
        ok (xorU fu fu1, a, b)) = _
      exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i hi) _).trans
        ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq b i hi) _).trans rfl))
  refine ⟨c, ?_, ?_⟩
  · unfold lanes.portable.Acc8.Insts.CoreOpsArithAddAcc8Acc8.add lanes.portable.Acc8.xor
    rw [hc, Aeneas.Std.bind_ok]
  · rw [hcv, List.map_map, List.zipWith_map,
      ← range_map_zipWith (fun x y ↦ redU x + redU y) a.val b.val 8 a.property b.property]
    exact List.map_congr_left fun i _ ↦ redU_xorU _ _

/-- Adding eight products to an `Acc8` adds their sum to what it stands for. -/
theorem sumA_add (acc u c : lanes.portable.Acc8)
    (h : c.val.map redU = List.zipWith (· + ·) (acc.val.map redU) (u.val.map redU)) :
    sumA c = sumA acc + sumA u := by
  have ha : acc.val.length = 8 := acc.property
  have hu : u.val.length = 8 := u.property
  rw [sumA, h, sumE_zipWith_add _ _ (by simp [ha, hu])]
  rfl

/-- **`Acc8::ZERO`** stands for `0`. -/
theorem acc_zero_spec : ∃ z, lanes.portable.Acc8.ZERO = ok z ∧ sumA z = 0 := by
  obtain ⟨u, hu, huv⟩ := unreduced_zero_spec
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 8#usize
    gf2_64x3.F192Unreduced.Insts.CoreCloneClone (fun _ ↦ rfl) u
  refine ⟨a, ?_, ?_⟩
  · unfold lanes.portable.Acc8.ZERO
    rw [hu, Aeneas.Std.bind_ok, ha, Aeneas.Std.bind_ok]
  · rw [sumA, hav]
    simp [List.replicate, huv, sumE]

/-- The closure of `Acc8::sum`: `bitxor`. -/
theorem acc_sum_call (s x : gf2_64x3.F192Unreduced) :
    lanes.portable.Acc8.sum.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedF192UnreducedF192Unreduced.call_mut
      () (s, x) = ok (xorU s x, ()) := by
  unfold lanes.portable.Acc8.sum.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedF192UnreducedF192Unreduced.call_mut
  simp only [bitxor_eq, Aeneas.Std.bind_ok]
  rfl

/-- **`Acc8::sum`** returns the element the accumulator stands for. -/
theorem acc_sum_spec (acc : lanes.portable.Acc8) :
    ∃ c, lanes.portable.Acc8.sum acc = ok c ∧ toE c = sumA acc := by
  obtain ⟨z, hz, hzv⟩ := unreduced_zero_spec
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.Library.fold_list
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator gf2_64x3.F192Unreduced 8#usize)
    lanes.portable.Acc8.sum.closure.Insts.CoreOpsFunctionFnMutPairF192UnreducedF192UnreducedF192Unreduced
    () (fun (it : Slice gf2_64x3.F192Unreduced) l ↦ it.val = l) (· = ·)
    (fun it h ↦ ⟨it, VerifierProofs.Hash.Permutation.into_iter_next_nil it h⟩)
    (fun it a rest h ↦ by
      obtain ⟨it', hnext, hv⟩ := VerifierProofs.Hash.Permutation.into_iter_next_cons
        (N := 8#usize) it a rest h
      exact ⟨a, it', hnext, rfl, hv⟩)
    (fun l s ↦ redU s + sumE (l.map redU) = sumA acc)
    (fun a x rest s hax hinv ↦ by
      subst hax
      refine ⟨xorU s a, acc_sum_call s a, ?_⟩
      rw [← hinv, redU_xorU, List.map_cons, VerifierProofs.Bus.sumE_cons]
      ring)
    acc.val acc.to_slice z (by simp) (by rw [hzv, sumA]; ring)
  obtain ⟨c, hc, hcv⟩ := unreduced_reduce_spec r
  refine ⟨c, ?_, by rw [hcv, ← hrv]; simp [VerifierProofs.Bus.sumE_nil]⟩
  unfold lanes.portable.Acc8.sum
  simp only [core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    rust_primitives.sequence.seq_from_array]
  erw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
  rw [hz, Aeneas.Std.bind_ok]
  exact (Keccak256Proofs.bind_of_eq hr _).trans hc

end PcsProofs.Field
