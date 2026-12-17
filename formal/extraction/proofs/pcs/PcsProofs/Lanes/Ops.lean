import PcsProofs.Field
import PcsProofs.Ntt.Lib

/-!
# The lane operations, entry by entry

Each operation of `F192x8` and `Acc8` builds its array of eight from the entries of its
arguments: `from_fn` with a closure that reads entry `i` of each, or a `map`. So each returns the
list of the field's operation on the entries, and an `Acc8` stands, entry by entry, for what its
unreduced values reduce to (`redU`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq array_index_eq)
open PcsProofs.Field
open stable_primitives.field stable_primitives.field.lanes

namespace PcsProofs.Lanes

/-- `F192`'s sum, on the limbs. -/
def xorE (x y : F192) : F192 := ⟨x.c0 ^^^ y.c0, x.c1 ^^^ y.c1, x.c2 ^^^ y.c2⟩

/-- **`F192x8::xor`** is `E`'s sum, entry by entry. -/
theorem xor_spec (a b : portable.F192x8) :
    ∃ c, portable.F192x8.xor a b = ok c ∧
      es c.val = List.zipWith (· + ·) (es a.val) (es b.val) := by
  obtain ⟨c, hc, hcv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    portable.F192x8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192
    (a, b) (fun i ↦ xorE a.val[i]! b.val[i]!) (by
      intro i hi
      simp only [portable.F192x8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192.call_mut,
        Aeneas.Std.bind_ok, add_eq]
      show (do
        let f ← Array.index_usize a i
        let f1 ← Array.index_usize b i
        ok (xorE f f1, a, b)) = _
      exact (bind_of_eq (array_index_eq a i hi) _).trans
        ((bind_of_eq (array_index_eq b i hi) _).trans rfl))
  refine ⟨c, ?_, ?_⟩
  · unfold portable.F192x8.xor
    rw [hc, Aeneas.Std.bind_ok]
  · rw [es, hcv, List.map_map, es, es, List.zipWith_map,
      ← range_map_zipWith (fun x y ↦ toE x + toE y) a.val b.val 8 a.property b.property]
    exact List.map_congr_left fun i _ ↦ toE_xor _ _

/-- **`F192x8::mul_base_unreduced`** holds the eight products with the words embedded. -/
theorem mul_base_unreduced_spec (a : portable.F192x8) (k : portable.F64x8) :
    ∃ u, portable.F192x8.mul_base_unreduced a k = ok u ∧
      u.val.map redU = List.zipWith (fun x y ↦ x * ofK y) (es a.val) (ks k.val) := by
  obtain ⟨u, hu, huv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    portable.F192x8.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced
    (a, k) (fun i ↦ mulBaseU a.val[i]! k.val[i]!) (by
      intro i hi
      simp only [portable.F192x8.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced.call_mut,
        Aeneas.Std.bind_ok, mul_base_unreduced_eq]
      show (do
        let f ← Array.index_usize a i
        let f1 ← Array.index_usize k i
        ok (mulBaseU f f1, a, k)) = _
      exact (bind_of_eq (array_index_eq a i hi) _).trans
        ((bind_of_eq (array_index_eq k i hi) _).trans rfl))
  refine ⟨u, ?_, ?_⟩
  · unfold portable.F192x8.mul_base_unreduced
    rw [hu, Aeneas.Std.bind_ok]
  · rw [huv, List.map_map, es, ks, List.zipWith_map,
      ← range_map_zipWith (fun x y ↦ toE x * ofK (toK y)) a.val k.val 8 a.property k.property]
    exact List.map_congr_left fun i _ ↦ redU_mulBaseU _ _

/-- **`Acc8::reduce`** reduces each entry: the lane of what the eight stand for. -/
theorem acc_reduce_spec (u : portable.Acc8) :
    ∃ c, portable.Acc8.reduce u = ok c ∧ es c.val = u.val.map redU := by
  have hf : List.Forall₂ (fun x y ↦
      stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleF192UnreducedF192.call_mut
        gf2_64x3.F192Unreduced.reduce x = ok (y, gf2_64x3.F192Unreduced.reduce))
      u.val (u.val.map fun x ↦ (unreduced_reduce_spec x).choose) := by
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ ↦ ?_
    unfold stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleF192UnreducedF192.call_mut
    exact (bind_of_eq (unreduced_reduce_spec x).choose_spec.1 _).trans rfl
  obtain ⟨c, hc, hcv⟩ := VerifierProofs.Layout.array_map_spec
    stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleF192UnreducedF192 u _ _ hf
  refine ⟨c, ?_, ?_⟩
  · unfold portable.Acc8.reduce
    rw [hc, Aeneas.Std.bind_ok]
  · rw [hcv, es, List.map_map]
    exact List.map_congr_left fun x _ ↦ (unreduced_reduce_spec x).choose_spec.2

end PcsProofs.Lanes
