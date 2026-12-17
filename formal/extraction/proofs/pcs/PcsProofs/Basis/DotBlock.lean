import PcsProofs.Basis.Chunk

/-!
# `dot_block`

A pattern's table against a block of words: the sum over the 64 positions of the table's entry
times the word, eight products at a time, reduced once.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `a.iter().zip(s)` of two slices. -/
theorem zip_slice {T U : Type} (a : Slice T) (b : Slice U) :
    core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U)
      (a : core.slice.iter.Iter T) b = ok { it1 := a, it2 := b } :=
  (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.slice_into_iter b) _).trans rfl

/-- **`dot_block` is the sum over a block** of the table's entry times the word. -/
theorem dot_block_spec (pi : Array stable_primitives.field.lanes.portable.F192x8 8#usize)
    (words : Array F64 64#usize) :
    ∃ d, stack_open.basis.dot_block pi words = ok d ∧
      toE d = ∑ x ∈ Finset.range 64, (lanesE pi).getD x 0 * ofK ((ks words.val).getD x 0) := by
  have hpl : pi.val.length = 8 := pi.property
  have hwl : words.val.length = 64 := words.property
  obtain ⟨z, hz, hzv⟩ := Field.acc_zero_spec
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice pi
  obtain ⟨s1, hs1, hs1v⟩ := Keccak256Proofs.array_as_slice words
  obtain ⟨c, rest, hch, hcv, -⟩ := Field.as_chunks_eight s1
  have hcl : c.val.length = 8 := by
    have := congrArg List.length hcv
    simpa [hs1v, hwl] using this
  have hlen : s.length = c.length := by
    show s.val.length = c.val.length
    rw [hsv, hpl, hcl]
  let full := s.val.zip c.val
  have hfl : full.length = 8 := by simp [full, hsv, hpl, hcl]
  let D : ℕ → E := fun i ↦ (full[i]?).elim 0 fun a ↦
    ∑ t ∈ Finset.range 8, (es a.1.val).getD t 0 * ofK ((ks a.2.val).getD t 0)
  have hloop : ∃ acc, stack_open.basis.dot_block_loop { it1 := s, it2 := c } z = ok acc ∧
      Field.sumA acc = ∑ i ∈ Finset.range 8, D i := by
    unfold stack_open.basis.dot_block_loop
    refine VerifierProofs.Loops.list_loop _ VerifierProofs.Library.zipRep
      (fun l (acc : stable_primitives.field.lanes.portable.Acc8) ↦ ∃ j, l = full.drop j ∧
        j ≤ 8 ∧ Field.sumA acc = ∑ i ∈ Finset.range j, D i) _ ?_ ?_ full _ z
      (VerifierProofs.Library.zipRep_init s c hlen) ⟨0, rfl, Nat.zero_le _, by simp [hzv]⟩
    · rintro it acc hrep ⟨j, hl, hj8, hacc⟩
      have hj : j = 8 := by
        have := congrArg List.length hl
        simp only [List.length_nil, List.length_drop, hfl] at this
        omega
      refine ⟨acc, ?_, by rw [hacc, hj]⟩
      unfold stack_open.basis.dot_block_loop.body
      rust_run [VerifierProofs.Library.zipRep_nil it hrep]
    · rintro it a xs acc hrep ⟨j, hl, hj8, hacc⟩
      have hjl : j < full.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hl
        cases hl
      have hdrop := List.drop_eq_getElem_cons hjl
      rw [← hl] at hdrop
      obtain ⟨ha, hxs⟩ := List.cons.inj hdrop
      obtain ⟨it', hnext, hrep'⟩ := VerifierProofs.Library.zipRep_cons it a xs hrep
      obtain ⟨u, hu, huv⟩ := mul_base_entries a.1 a.2
      obtain ⟨acc', hacc', hacc'v⟩ := acc_add_assign acc u
      refine ⟨it', acc', ?_, hrep', j + 1, hxs, by omega, ?_⟩
      · unfold stack_open.basis.dot_block_loop.body
        rust_run [hnext,
          (rfl : stable_primitives.field.lanes.portable.F64x8.from_array a.2 = ok a.2), hu, hacc']
      · have hDj : D j = Field.sumA u := by
          have hgj : full[j]? = some a := by rw [List.getElem?_eq_getElem hjl, ha]
          have h1 : a.1.val.length = 8 := a.1.property
          have h2 : a.2.val.length = 8 := a.2.property
          show (full[j]?).elim 0 _ = sumE (u.val.map Field.redU)
          rw [hgj, huv, Multilinear.sumE_eq_sum]
          simp only [Option.elim_some, List.length_zipWith, es, ks, List.length_map, h1, h2,
            Nat.min_self]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht' : t < 8 := Finset.mem_range.1 ht
          exact (zipWith_base_getD _ _ t (by simp [h1, ht']) (by simp [h2, ht'])).symm
        rw [Finset.sum_range_succ, Field.sumA_add acc u acc' hacc'v, hacc, hDj]
  obtain ⟨acc, hacc, haccv⟩ := hloop
  obtain ⟨d, hd, hdv⟩ := Field.acc_sum_spec acc
  refine ⟨d, ?_, ?_⟩
  · unfold stack_open.basis.dot_block
    rust_run [hz, hs, VerifierProofs.Library.slice_iter s, hs1, hch, zip_slice s c, hacc, hd]
  · rw [hdv, haccv]
    refine Eq.trans ?_ (Multilinear.sum_range_rows 8 8 _).symm
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 8 := Finset.mem_range.1 hi
    have hpi : i < pi.val.length := by omega
    have hci : i < c.val.length := by omega
    have hfi : full[i]? = some (pi.val[i], c.val[i]) := by
      simp [full, hsv, List.getElem?_zip_eq_some, hci]
    have hcw : (c.val[i]).val = (s1.val.drop (i * 8)).take 8 := by
      have := congrArg (fun l ↦ l.getD i []) hcv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, hs1v, hwl, hi'] using this
    show (full[i]?).elim 0 _ = _
    rw [hfi]
    simp only [Option.elim_some]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t < 8 := Finset.mem_range.1 ht
    rw [Nat.mul_comm i 8, lanesE_getD pi i t _ (List.getElem?_eq_getElem hpi) ht', hcw,
      ks_take_getD _ _ _ ht', ks_drop_getD, hs1v, Nat.mul_comm i 8]

end PcsProofs.Basis
