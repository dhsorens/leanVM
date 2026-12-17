import PcsProofs.Basis.Table

/-!
# `stack_open::basis::point_factors`

The factors of a placed claim's weight on the low bits of the stack index: on the point's
coordinates the equality weight's `(1 + p, p)`, above them the offset's bit, `(1, 0)` where it
is 0 and `(0, 1)` where it is 1.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Factor `i` of a claim at `point`, placed at `offset`. -/
def pointFactor (point : List E) (offset i : ℕ) : E × E :=
  if i < point.length then (1 + point.getD i 0, point.getD i 0)
  else if offset.testBit i then (0, 1) else (1, 0)

/-- The factors on the low `bits` bits of a claim at `point`, placed at `offset`. -/
def pointFactors (point : List E) (offset bits : ℕ) : List (E × E) :=
  (List.range bits).map (pointFactor point offset)

/-- **`point_factors`'s closure**: factor `b`. -/
theorem point_factor_eq (h64 : System.Platform.numBits = 64) (point : Slice F192)
    (offset b : Std.Usize) (hb : b.val < 64) :
    ∃ y, stack_open.basis.point_factors.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayF1922.call_mut
        (point, offset) b = ok (y, (point, offset)) ∧
      fac y = pointFactor (es point.val) offset.val b.val := by
  have hget : ∀ o, point.val[b.val]? = o →
      core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT F192) point b = ok o :=
    fun o ho ↦ ho ▸ VerifierProofs.Layout.slice_get point b
  unfold stack_open.basis.point_factors.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayF1922.call_mut
  have hlen : (es point.val).length = point.val.length := by simp [es]
  cases hg : point.val[b.val]? with
  | some p =>
    have hlt : b.val < point.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    obtain ⟨f1, hf1, hf1v⟩ := Field.add_spec ⟨1#u64, 0#u64, 0#u64⟩ p
    refine ⟨Array.make 2#usize [f1, p], ?_, ?_⟩
    · rust_run [hget _ hg, Field.one_eq, hf1]
    · rw [pointFactor, ite_eq_left (by omega), List.getD_eq_getElem?_getD]
      simp only [es, List.getElem?_map, hg, Option.map_some, Option.getD_some]
      show (toE f1, toE p) = _
      rw [hf1v]
      rfl
  | none =>
    have hge : point.val.length ≤ b.val := by
      by_contra hlt
      rw [List.getElem?_eq_getElem (by omega)] at hg
      cases hg
    obtain ⟨i1, hi1, hi1v⟩ := usize_shr offset b (by omega)
    have hbit : ((i1 &&& 1#usize) = 1#usize) ↔ offset.val.testBit b.val = true := by
      rw [UScalar.eq_equiv, usize_and_one, hi1v, Nat.testBit, Nat.shiftRight_eq_div_pow]
      simp [Nat.one_and_eq_mod_two]
    rw [pointFactor, ite_eq_right (by omega)]
    by_cases hb1 : (i1 &&& 1#usize) = 1#usize
    · refine ⟨Array.make 2#usize [⟨0#u64, 0#u64, 0#u64⟩, ⟨1#u64, 0#u64, 0#u64⟩], ?_, ?_⟩
      · refine (Keccak256Proofs.bind_of_eq (hget _ hg) _).trans
          ((Keccak256Proofs.bind_of_eq hi1 _).trans ?_)
        simp only [lift, Aeneas.Std.bind_ok, hb1, ↓reduceIte]
        rust_run [Field.zero_eq, Field.one_eq]
      · rw [ite_eq_left (hbit.1 hb1)]
        rfl
    · refine ⟨Array.make 2#usize [⟨1#u64, 0#u64, 0#u64⟩, ⟨0#u64, 0#u64, 0#u64⟩], ?_, ?_⟩
      · refine (Keccak256Proofs.bind_of_eq (hget _ hg) _).trans
          ((Keccak256Proofs.bind_of_eq hi1 _).trans ?_)
        simp only [lift, Aeneas.Std.bind_ok, hb1, ↓reduceIte]
        rust_run [Field.one_eq, Field.zero_eq]
      · rw [ite_eq_right (fun h ↦ hb1 (hbit.2 h))]
        rfl

/-- **`point_factors` is the claim's factors.** -/
theorem point_factors_eq (h64 : System.Platform.numBits = 64) (point : Slice F192)
    (offset bits : Std.Usize) (h : bits.val ≤ 64) :
    ∃ v, stack_open.basis.point_factors point offset bits = ok v ∧
      facs v.val = pointFactors (es point.val) offset.val bits.val := by
  obtain ⟨r, hr, hall⟩ := VerifierProofs.Library.collect_map
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
    stack_open.basis.point_factors.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayF1922
    (point, offset) VerifierProofs.Library.rangeRep (fun a x ↦ x.val = a)
    (fun it h ↦ ⟨it, VerifierProofs.Library.rangeRep_nil it h⟩)
    VerifierProofs.Library.rangeRep_cons
    (fun a y ↦ fac y = pointFactor (es point.val) offset.val a)
    (List.range' 0 bits.val) { start := 0#usize, «end» := bits }
    (by simp [VerifierProofs.Library.rangeRep])
    (fun a ha x hx ↦ by
      have : a < bits.val := by simpa using ha
      subst hx
      exact point_factor_eq h64 point offset x (by omega))
    (by have := bits.hBounds; simp only [List.length_range']; scalar_tac)
  have hmap : core.iter.traits.iterator.Iterator.map.default
      (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
      stack_open.basis.point_factors.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayF1922
      ({ start := 0#usize, «end» := bits } : core.ops.range.Range Std.Usize) (point, offset) =
        ok { iter := { start := 0#usize, «end» := bits }, f := (point, offset) } := rfl
  refine ⟨r, ?_, ?_⟩
  · unfold stack_open.basis.point_factors
    exact (Keccak256Proofs.bind_of_eq hmap _).trans hr
  · rw [facs, VerifierProofs.Library.forall₂_map _ _ _ _ hall, pointFactors,
      List.range_eq_range']

end PcsProofs.Basis
