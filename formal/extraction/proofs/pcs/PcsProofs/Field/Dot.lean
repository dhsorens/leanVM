import PcsProofs.Field.Acc
import VerifierProofs.Multilinear

/-!
# `dot`

`dot` splits its two slices into chunks of eight (`as_chunks`), adds the eight products of each
pair of chunks into an `Acc8`, reduces the sum once (`Acc8::sum`), and adds the products of the
entries left over. The statement's `dot` of two lists is the sum of the `dot`s of their chunks
and of what is left (`dot_chunks`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open VerifierProofs.Bus (sumE_nil sumE_cons sumE_append)
open VerifierProofs.KeccakGkr (dot_append)
open stable_primitives.field

namespace PcsProofs.Field

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The statement's `dot`, by chunks -/

/-- The `dot`s of the first `c` chunks of `n` add up to the `dot` of the first `c n` entries. -/
theorem dot_take_chunks (n : ℕ) (a b : List E) (h : a.length = b.length) :
    ∀ c, c * n ≤ a.length →
      sumE ((List.range c).map fun i ↦ Verifier.dot ((a.drop (i * n)).take n) ((b.drop (i * n)).take n)) =
        Verifier.dot (a.take (c * n)) (b.take (c * n))
  | 0, _ => by simp [Verifier.dot, sumE]
  | c + 1, hc => by
    have hc' : c * n ≤ a.length := Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_succ c)) hc
    rw [List.range_succ, List.map_append, sumE_append, dot_take_chunks n a b h c hc',
      List.map_singleton, sumE_cons, sumE_nil, add_zero, Nat.succ_mul, List.take_add,
      List.take_add, dot_append _ _ _ _ (by simp [← h, hc'])]

/-- **The `dot` of two lists is the sum over their chunks of `n`, and of what is left.** -/
theorem dot_chunks (n : ℕ) (a b : List E) (h : a.length = b.length) :
    sumE ((List.range (a.length / n)).map fun i ↦
        Verifier.dot ((a.drop (i * n)).take n) ((b.drop (i * n)).take n)) +
      Verifier.dot (a.drop (a.length / n * n)) (b.drop (a.length / n * n)) = dot a b := by
  rw [dot_take_chunks n a b h _ (Nat.div_mul_le_self _ _),
    ← dot_append _ _ _ _ (by simp [← h]), List.take_append_drop, List.take_append_drop]

/-! ## The library calls -/

/-- `is_empty`, on the slice's list. -/
theorem is_empty_eq {T : Type} (s : Slice T) :
    core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  unfold core.slice.Slice.is_empty
  rw [VerifierProofs.Library.slice_len, Aeneas.Std.bind_ok]
  refine congrArg ok (decide_eq_decide.mpr ?_)
  rw [UScalar.eq_equiv]
  simp [List.length_eq_zero_iff]

/-- `as_chunks::<8>`: the chunks of eight, in order, and what is left. -/
theorem as_chunks_eight {T : Type} (s : Slice T) :
    ∃ (c : Slice (Std.Array T 8#usize)) (rest : Slice T),
      core.slice.Slice.as_chunks 8#usize s = ok (c, rest) ∧
      c.val.map (·.val) = (List.range (s.val.length / 8)).map (fun i ↦
        (s.val.drop (i * 8)).take 8) ∧
      rest.val = s.val.drop (s.val.length / 8 * 8) := by
  have h8 : ¬ (8#usize : Std.Usize).val = 0 := by decide
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right h8]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [Keccak256Proofs.slice_from_val, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    simp [Function.comp_def]
    rfl
  · rw [Keccak256Proofs.slice_from_val]
    rfl

/-! ## The two folds -/

/-- The closure of the fold over the chunks: the eight products of a pair of chunks, added to
the accumulator. -/
theorem dot_chunk_call (acc : lanes.portable.Acc8) (x y : Std.Array F192 8#usize) :
    ∃ acc', dot.closure.Insts.CoreOpsFunctionFnMutPairAcc8PairShared0ArrayF1928Shared1ArrayF1928Acc8.call_mut
        () (acc, (x, y)) = ok (acc', ()) ∧
      sumA acc' = sumA acc + Verifier.dot (es x.val) (es y.val) := by
  obtain ⟨u, hu, huv⟩ := lanes_mul_unreduced_spec x y
  obtain ⟨c, hc, hcv⟩ := acc_add_spec acc u
  refine ⟨c, ?_, ?_⟩
  · unfold dot.closure.Insts.CoreOpsFunctionFnMutPairAcc8PairShared0ArrayF1928Shared1ArrayF1928Acc8.call_mut
    show (do
      let fx ← lanes.portable.F192x8.from_array x
      let fx1 ← lanes.portable.F192x8.from_array y
      let a1 ← lanes.portable.F192x8.mul_unreduced fx fx1
      let a2 ← lanes.portable.Acc8.Insts.CoreOpsArithAddAcc8Acc8.add acc a1
      ok (a2, ())) = _
    exact (bind_of_eq (show lanes.portable.F192x8.from_array x = ok x from rfl) _).trans
      ((bind_of_eq (show lanes.portable.F192x8.from_array y = ok y from rfl) _).trans
        ((bind_of_eq hu _).trans ((bind_of_eq hc _).trans rfl)))
  · rw [sumA_add acc u c hcv]
    show _ + sumE (u.val.map redU) = _
    rw [huv]
    rfl

/-- The closure of the fold over what is left: one product, added to the sum. -/
theorem dot_rest_call (s x y : F192) :
    ∃ s', dot.closure_1.Insts.CoreOpsFunctionFnMutPairF192PairShared0F192Shared1F192F192.call_mut
        () (s, (x, y)) = ok (s', ()) ∧ toE s' = toE s + toE x * toE y := by
  obtain ⟨m, hm, hmv⟩ := f192_mul x y
  refine ⟨⟨s.c0 ^^^ m.c0, s.c1 ^^^ m.c1, s.c2 ^^^ m.c2⟩, ?_, by rw [toE_xor, hmv]⟩
  unfold dot.closure_1.Insts.CoreOpsFunctionFnMutPairF192PairShared0F192Shared1F192F192.call_mut
  show (do
    let f ← gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul x y
    let f1 ← gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add s f
    ok (f1, ())) = _
  exact (bind_of_eq hm _).trans ((bind_of_eq (add_eq s m) _).trans rfl)

/-- The `dot`s of the pairs of two lists of chunks, from the chunks' lists. -/
theorem chunk_dots {T : Type} (f : List T → List T → E) (n : ℕ) (N : Std.Usize) (a b : List T)
    (a8 b8 : List (Std.Array T N))
    (ha : a8.map (·.val) = (List.range n).map fun i ↦ (a.drop (i * 8)).take 8)
    (hb : b8.map (·.val) = (List.range n).map fun i ↦ (b.drop (i * 8)).take 8) :
    (a8.zip b8).map (fun p ↦ f p.1.val p.2.val) =
      (List.range n).map fun i ↦ f ((a.drop (i * 8)).take 8) ((b.drop (i * 8)).take 8) := by
  have h : List.zipWith (fun x y : Std.Array T N ↦ f x.val y.val) a8 b8 =
      List.zipWith f (a8.map (·.val)) (b8.map (·.val)) := by rw [List.zipWith_map]
  rw [List.zip_eq_zipWith, List.map_zipWith, h, ha, hb, List.zipWith_map, List.zipWith_self]

/-- **`dot`** is the statement's `dot`, on slices as long as each other. -/
theorem dot_eq (a b : Slice F192) (h : a.length = b.length) :
    ∃ c, stable_primitives.field.dot a b = ok c ∧ toE c = Verifier.dot (es a.val) (es b.val) := by
  have hlen : a.val.length = b.val.length := h
  unfold stable_primitives.field.dot
  rw [is_empty_eq, Aeneas.Std.bind_ok]
  by_cases ha : a.val = []
  · rw [ite_eq_left (by simpa using ha)]
    exact ⟨_, zero_eq, by rw [ha]; rfl⟩
  have hb : b.val ≠ [] := fun hb ↦ ha (List.length_eq_zero_iff.mp (by rw [hlen, hb]; rfl))
  rw [ite_eq_right (by simpa using ha), is_empty_eq, Aeneas.Std.bind_ok, ite_eq_right (by simpa using hb)]
  obtain ⟨a8, a1, hac, ha8, ha1⟩ := as_chunks_eight a
  obtain ⟨b8, b1, hbc, hb8, hb1⟩ := as_chunks_eight b
  rw [← hlen] at hb8 hb1
  obtain ⟨z, hz, hzv⟩ := acc_zero_spec
  have h8 : a8.length = b8.length := by
    have h1 := congrArg List.length ha8
    have h2 := congrArg List.length hb8
    simp only [List.length_map, List.length_range] at h1 h2
    show a8.val.length = b8.val.length
    rw [h1, h2]
  have h1 : a1.length = b1.length := by
    show a1.val.length = b1.val.length
    rw [ha1, hb1, List.length_drop, List.length_drop, hlen]
  -- The fold over the chunks.
  obtain ⟨acc, hacc, haccv⟩ := VerifierProofs.Library.fold_list
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Std.Array F192 8#usize))
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Std.Array F192 8#usize)))
    dot.closure.Insts.CoreOpsFunctionFnMutPairAcc8PairShared0ArrayF1928Shared1ArrayF1928Acc8
    () VerifierProofs.Library.zipRep (· = ·)
    (fun it hrep ↦ ⟨it, VerifierProofs.Library.zipRep_nil it hrep⟩)
    (fun it p rest hrep ↦ by
      obtain ⟨it', hnext, hrep'⟩ := VerifierProofs.Library.zipRep_cons it p rest hrep
      exact ⟨p, it', hnext, rfl, hrep'⟩)
    (fun l acc ↦ sumA acc + sumE (l.map fun p ↦ Verifier.dot (es p.1.val) (es p.2.val)) =
      sumE ((a8.val.zip b8.val).map fun p ↦ Verifier.dot (es p.1.val) (es p.2.val)))
    (fun p x rest acc hpx hinv ↦ by
      subst hpx
      obtain ⟨acc', hcall, hv⟩ := dot_chunk_call acc p.1 p.2
      refine ⟨acc', hcall, ?_⟩
      rw [← hinv, hv, List.map_cons, sumE_cons]
      ring)
    (a8.val.zip b8.val) { it1 := a8, it2 := b8 } z
    (VerifierProofs.Library.zipRep_init a8 b8 h8) (by rw [hzv]; ring)
  rw [List.map_nil, sumE_nil, add_zero] at haccv
  obtain ⟨f, hf, hfv⟩ := acc_sum_spec acc
  -- The fold over what is left.
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.Library.fold_list
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F192)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F192))
    dot.closure_1.Insts.CoreOpsFunctionFnMutPairF192PairShared0F192Shared1F192F192
    () VerifierProofs.Library.zipRep (· = ·)
    (fun it hrep ↦ ⟨it, VerifierProofs.Library.zipRep_nil it hrep⟩)
    (fun it p rest hrep ↦ by
      obtain ⟨it', hnext, hrep'⟩ := VerifierProofs.Library.zipRep_cons it p rest hrep
      exact ⟨p, it', hnext, rfl, hrep'⟩)
    (fun l s ↦ toE s + sumE (l.map fun p ↦ toE p.1 * toE p.2) =
      toE f + sumE ((a1.val.zip b1.val).map fun p ↦ toE p.1 * toE p.2))
    (fun p x rest s hpx hinv ↦ by
      subst hpx
      obtain ⟨s', hcall, hv⟩ := dot_rest_call s p.1 p.2
      refine ⟨s', hcall, ?_⟩
      rw [← hinv, hv, List.map_cons, sumE_cons]
      ring)
    (a1.val.zip b1.val) { it1 := a1, it2 := b1 } f
    (VerifierProofs.Library.zipRep_init a1 b1 h1) rfl
  rw [List.map_nil, sumE_nil, add_zero] at hrv
  refine ⟨r, ?_, ?_⟩
  · refine (bind_of_eq (VerifierProofs.Library.slice_len a) _).trans ?_
    refine (bind_of_eq (VerifierProofs.Library.slice_len b) _).trans ?_
    refine (bind_of_eq (VerifierProofs.Library.massert_len a b h) _).trans ?_
    refine (bind_of_eq hac _).trans ((bind_of_eq hbc _).trans ?_)
    refine (bind_of_eq (VerifierProofs.Library.slice_iter a8) _).trans ?_
    refine (bind_of_eq (VerifierProofs.Library.zip_slices a8 b8) _).trans ?_
    refine (bind_of_eq hz _).trans ((bind_of_eq hacc _).trans ?_)
    refine (bind_of_eq (VerifierProofs.Library.slice_iter a1) _).trans ?_
    refine (bind_of_eq (VerifierProofs.Library.zip_slices a1 b1) _).trans ?_
    exact (bind_of_eq hf _).trans hr
  · have hrest : sumE ((a1.val.zip b1.val).map fun p ↦ toE p.1 * toE p.2) =
        Verifier.dot (es a1.val) (es b1.val) := by
      rw [Verifier.dot, es, es, List.zipWith_map, List.zip_eq_zipWith, List.map_zipWith]
      rfl
    rw [hrv, hfv, haccv, hrest, chunk_dots (fun x y ↦ Verifier.dot (es x) (es y)) _ _ a.val b.val _ _
      ha8 hb8, ha1, hb1, ← dot_chunks 8 (es a.val) (es b.val) (by simp [es, hlen])]
    simp only [es, List.map_drop, List.map_take, List.length_map, hlen]

end PcsProofs.Field
