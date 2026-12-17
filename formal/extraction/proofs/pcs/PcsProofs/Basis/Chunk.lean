import PcsProofs.Basis.LiftBlock

/-!
# `lane_chunk`: eight positions of the folded stack

`LaneRounds::finish` folds the stack's lanes at the challenges eight positions at a time: a
chunk is the sum over the lanes of the lane's weight times its eight words, kept unreduced
until the end.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Eight unreduced products -/

/-- `Acc8::ZERO` is eight zeros. -/
theorem acc_zero_entries : ∃ z, stable_primitives.field.lanes.portable.Acc8.ZERO = ok z ∧
    z.val.map Field.redU = List.replicate 8 0 := by
  obtain ⟨u, hu, huv⟩ := Field.unreduced_zero_spec
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 8#usize
    stable_primitives.field.gf2_64x3.F192Unreduced.Insts.CoreCloneClone (fun _ ↦ rfl) u
  refine ⟨a, ?_, ?_⟩
  · unfold stable_primitives.field.lanes.portable.Acc8.ZERO
    rw [hu, Aeneas.Std.bind_ok, ha, Aeneas.Std.bind_ok]
  · rw [hav]
    simp [huv]

/-- `Acc8`'s `+=` adds what the two stand for, entry by entry. -/
theorem acc_add_assign (a b : stable_primitives.field.lanes.portable.Acc8) :
    ∃ c, stable_primitives.field.lanes.portable.Acc8.Insts.CoreOpsArithAddAssignAcc8.add_assign
        a b = ok c ∧
      c.val.map Field.redU = List.zipWith (· + ·) (a.val.map Field.redU) (b.val.map Field.redU) :=
  Field.acc_add_spec a b

/-- `F192x8`'s unreduced product with `K` words, entry by entry. -/
theorem mul_base_entries (a : stable_primitives.field.lanes.portable.F192x8)
    (k : stable_primitives.field.lanes.portable.F64x8) :
    ∃ u, stable_primitives.field.lanes.portable.F192x8.mul_base_unreduced a k = ok u ∧
      u.val.map Field.redU = List.zipWith (fun x y ↦ x * ofK y) (es a.val) (ks k.val) := by
  obtain ⟨u, hu, huv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    stable_primitives.field.lanes.portable.F192x8.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced
    (a, k) (fun i ↦ Field.mulBaseU a.val[i]! k.val[i]!) (by
      intro i hi
      simp only [stable_primitives.field.lanes.portable.F192x8.mul_base_unreduced.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192Unreduced.call_mut,
        Aeneas.Std.bind_ok, Field.mul_base_unreduced_eq]
      show (do
        let f ← Array.index_usize a i
        let f1 ← Array.index_usize k i
        ok (Field.mulBaseU f f1, a, k)) = _
      exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i hi) _).trans
        ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq k i hi) _).trans rfl))
  refine ⟨u, ?_, ?_⟩
  · unfold stable_primitives.field.lanes.portable.F192x8.mul_base_unreduced
    rw [hu, Aeneas.Std.bind_ok]
  · rw [huv, List.map_map, es, ks, List.zipWith_map,
      ← Field.range_map_zipWith (fun x y ↦ toE x * ofK (toK y)) a.val k.val 8 a.property
        k.property]
    exact List.map_congr_left fun i _ ↦ Field.redU_mulBaseU _ _

/-- `Acc8::reduce` is what the eight stand for. -/
theorem acc_reduce_entries (u : stable_primitives.field.lanes.portable.Acc8) :
    ∃ c, stable_primitives.field.lanes.portable.Acc8.reduce u = ok c ∧
      es c.val = u.val.map Field.redU := by
  choose g hg hgv using Field.unreduced_reduce_spec
  obtain ⟨b, hb, hbv⟩ := VerifierProofs.Layout.array_map_spec
    stable_primitives.P.Insts.CoreOpsFunctionFnMutTupleF192UnreducedF192 u
    stable_primitives.field.gf2_64x3.F192Unreduced.reduce (u.val.map g)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x _ ↦ by
      show (do
        let f ← stable_primitives.field.gf2_64x3.F192Unreduced.reduce x
        ok (f, stable_primitives.field.gf2_64x3.F192Unreduced.reduce)) = _
      exact Keccak256Proofs.bind_of_eq (hg x) _))
  refine ⟨b, ?_, ?_⟩
  · unfold stable_primitives.field.lanes.portable.Acc8.reduce
    rw [hb, Aeneas.Std.bind_ok]
  · rw [hbv, es, List.map_map]
    exact List.map_congr_left fun x _ ↦ hgv x

/-- `F64x8::load` on eight words: the words. -/
theorem load64_eq (s : Slice F64) (h : s.length = 8) :
    ∃ a, stable_primitives.field.lanes.F64x8.load s = ok a ∧ a.val = s.val := by
  have h' : s.val.length = (8#usize : Std.Usize).val := h
  refine ⟨Std.Array.make 8#usize s.val h', ?_, by simp [Std.Array.make]⟩
  unfold stable_primitives.field.lanes.F64x8.load
  have ht : core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
      8#usize s = ok (core.result.Result.Ok (Std.Array.make 8#usize s.val h')) := by
    unfold core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
    exact dite_eq_left h'
  exact (Keccak256Proofs.bind_of_eq ht _).trans
    ((Keccak256Proofs.bind_of_eq (expect_ok _ _) _).trans rfl)

/-! ## Words -/

/-- An entry of a Rust table of words, as an entry of its list. -/
theorem tableK_ks (l : List F64) (i : ℕ) : (tableK l).getD i 0 = (ks l).getD i 0 := by
  simp [tableK, Array.getD_eq_getD_getElem?]

/-- An entry of the head of a Rust table of words. -/
theorem ks_take_getD (l : List F64) (n x : ℕ) (h : x < n) :
    (ks (l.take n)).getD x 0 = (ks l).getD x 0 := by
  simp [ks, List.getD_eq_getElem?_getD, h]

/-- An entry of the tail of a Rust table of words. -/
theorem ks_drop_getD (l : List F64) (n x : ℕ) :
    (ks (l.drop n)).getD x 0 = (ks l).getD (n + x) 0 := by
  simp [ks, List.getD_eq_getElem?_getD]

/-- An entry of elements times words, entry by entry. -/
theorem zipWith_base_getD (A : List E) (B : List K) (j : ℕ) (hA : j < A.length)
    (hB : j < B.length) :
    (List.zipWith (fun x y ↦ x * ofK y) A B).getD j 0 = A.getD j 0 * ofK (B.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB]

/-! ## `lane_chunk` -/

/-- **`lane_chunk`'s loop**: the lanes' eight words at chunk `k`, each lane scaled by its
weight, summed. -/
theorem lane_chunk_loop_spec (stack : Slice F64)
    (weights : Slice stable_primitives.field.lanes.portable.F192x8) (eqs : List E)
    (hW : ∀ l, l < weights.val.length →
      ∃ fx, weights.val[l]? = some fx ∧ es fx.val = List.replicate 8 (eqs.getD l 0))
    (len k : Std.Usize) (hk : 8 * k.val + 8 ≤ len.val) (e : Std.Usize)
    (he : e.val * len.val ≤ stack.val.length) (he' : e.val ≤ weights.val.length)
    (acc0 : stable_primitives.field.lanes.portable.Acc8)
    (h0 : acc0.val.map Field.redU = List.replicate 8 0) :
    ∃ acc, whir_lanes.lane_chunk_loop { start := 0#usize, «end» := e } stack weights len k acc0 =
        ok acc ∧
      ∀ j, j < 8 → (acc.val.map Field.redU).getD j 0 = ∑ l ∈ Finset.range e.val,
        eqs.getD l 0 * ofK ((tableK stack.val).getD (l * len.val + 8 * k.val + j) 0) := by
  have hsmax := stack.property
  unfold whir_lanes.lane_chunk_loop
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (acc : stable_primitives.field.lanes.portable.Acc8) ↦ ∀ j, j < 8 →
      (acc.val.map Field.redU).getD j 0 = ∑ l ∈ Finset.range i,
        eqs.getD l 0 * ofK ((tableK stack.val).getD (l * len.val + 8 * k.val + j) 0)) _ ?_ ?_
    0#usize acc0 (by scalar_tac) (fun j hj ↦ by
      rw [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hj])
  · rintro i acc hi hinv
    refine ⟨acc, ?_, fun j hj ↦ by rw [hinv j hj, hi]⟩
    unfold whir_lanes.lane_chunk_loop.body
    rust_run [Keccak256Proofs.range_next_ge i e hi.ge]
  · rintro l acc hl hinv
    obtain ⟨l', hl', hnext⟩ := Keccak256Proofs.range_next_lt l e hl
    have hrow : (l.val + 1) * len.val ≤ stack.val.length :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) he
    have hrow' : (l.val + 1) * len.val = l.val * len.val + len.val := by
      rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul l len (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add l 1#usize (by scalar_tac)
    have hi1v' : i1.val = l.val + 1 := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul i1 len (by
      rw [hi1v']
      scalar_tac)
    have hiv' : i.val = l.val * len.val := hiv
    have hi2v' : i2.val = l.val * len.val + len.val := by rw [hi2v, hi1v', hrow']
    obtain ⟨lane, hlane, hlanev⟩ := PcsProofs.Ntt.slice_range stack i i2 (by omega) (by
      show i2.val ≤ stack.val.length
      omega)
    have hlanel : lane.val.length = len.val := by
      rw [hlanev, List.length_take, List.length_drop]
      omega
    obtain ⟨fx, hfx, hfxv⟩ := VerifierProofs.Library.slice_index weights l (by
      show l.val < weights.val.length
      omega)
    obtain ⟨fx', hfx', hfx'v⟩ := hW l.val (by omega)
    obtain rfl : fx' = fx := Option.some.inj (hfx'.symm.trans hfxv)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize k (by scalar_tac)
    have hi3v' : i3.val = 8 * k.val := hi3v
    obtain ⟨s, hs, hsv⟩ := VerifierProofs.Library.slice_index_from lane i3 (by
      show i3.val ≤ lane.val.length
      omega)
    obtain ⟨s1, hs1, hs1v⟩ := Keccak256Proofs.Hasher.slice_index_to s 8#usize (by
      show 8 ≤ s.val.length
      rw [hsv, List.length_drop]
      omega)
    obtain ⟨fx1, hfx1, hfx1v⟩ := load64_eq s1 (by
      show s1.val.length = 8
      rw [hs1v, List.length_take, hsv, List.length_drop]
      have : (8#usize : Std.Usize).val = 8 := rfl
      omega)
    obtain ⟨a, ha, hav⟩ := mul_base_entries fx' fx1
    obtain ⟨acc1, hacc1, hacc1v⟩ := acc_add_assign acc a
    refine ⟨l', acc1, hl', ?_, fun j hj ↦ ?_⟩
    · unfold whir_lanes.lane_chunk_loop.body
      rust_run [hnext, hi, hi1, hi2, hlane, hfx, hi3, hs, hs1, hfx1, ha, hacc1]
    · have h8 : (8#usize : Std.Usize).val = 8 := rfl
      rw [hacc1v, zipWith_getD _ _ _ _ (by simp [acc.property, hj]) (by simp [a.property, hj]),
        hinv j hj, hl', Finset.sum_range_succ, hav,
        zipWith_base_getD _ _ _ (by simp [es, fx'.property, hj])
          (by simp [ks, fx1.property, hj]),
        hfx'v, hfx1v, hs1v, h8, ks_take_getD _ _ _ hj, hsv, ks_drop_getD, hlanev,
        ks_take_getD _ _ _ (by omega), ks_drop_getD, hiv', hi3v', tableK_ks,
        show l.val * len.val + (8 * k.val + j) = l.val * len.val + 8 * k.val + j by omega]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hj]

/-- **`lane_chunk` is eight positions of the stack's lanes against the weights.** -/
theorem lane_chunk_spec (stack : Slice F64)
    (weights : Slice stable_primitives.field.lanes.portable.F192x8) (eqs : List E)
    (hW : ∀ l, l < weights.val.length →
      ∃ fx, weights.val[l]? = some fx ∧ es fx.val = List.replicate 8 (eqs.getD l 0))
    (len k : Std.Usize) (hk : 8 * k.val + 8 ≤ len.val) (lanes : ℕ)
    (hst : stack.val.length = lanes * len.val) (hlw : lanes ≤ weights.val.length) :
    ∃ arr, whir_lanes.lane_chunk stack weights len k = ok arr ∧
      ∀ j, j < 8 → (es arr.val).getD j 0 = ∑ l ∈ Finset.range lanes,
        eqs.getD l 0 * ofK ((tableK stack.val).getD (l * len.val + 8 * k.val + j) 0) := by
  obtain ⟨z, hz, hzv⟩ := acc_zero_entries
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len stack) len (by omega)
  have hqv' : q.val = lanes := by
    rw [hqv]
    show stack.val.length / len.val = lanes
    rw [hst]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨e, he, hev⟩ := VerifierProofs.Whir.Queries.usize_min q (Slice.len weights)
  have hev' : e.val = lanes := by
    rw [hev, hqv']
    exact Nat.min_eq_left hlw
  obtain ⟨acc, hacc, haccv⟩ := lane_chunk_loop_spec stack weights eqs hW len k hk e
    (by rw [hev', hst]) (by rw [hev']; exact hlw) z hzv
  obtain ⟨c, hc, hcv⟩ := acc_reduce_entries acc
  refine ⟨c, ?_, fun j hj ↦ by rw [hcv, haccv j hj, hev']⟩
  unfold whir_lanes.lane_chunk
  rust_run [hz, VerifierProofs.Library.slice_len stack, hq,
    VerifierProofs.Library.slice_len weights, he, hacc, hc]

end PcsProofs.Basis
