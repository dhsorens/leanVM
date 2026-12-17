import PcsProofs.Reps
import PcsProofs.WhirRounds.Message

/-!
# `Dense`: a deeper level's rounds

`Dense::message` adds its tasks' pairs of sums on the pool (`map_reduce` under the sum of
`[F192; 2]`, entry by entry), which is the round polynomial's constant and `X²` coefficients on
tables of an even size. `Dense::fold` is `fold_pairs` on both tables.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open stable_pcs
open PcsProofs.Ntt
open PcsProofs.Multilinear (xor3 toE_xor3 toE_inj)

namespace PcsProofs.WhirRounds

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Pairs of elements -/

/-- A pair of elements, as the array the tasks return. -/
def mk2 (x y : F192) : Std.Array F192 2#usize := Array.make 2#usize [x, y]

/-- An array of two is a pair. -/
theorem arr2_eq (a : Std.Array F192 2#usize) : ∃ x y, a = mk2 x y := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, a.val = [x, y] := List.length_eq_two.1 a.property
  exact ⟨x, y, Aeneas.Std.Array.ext _ _ hxy⟩

/-- The sum of two pairs, entry by entry. -/
def add2 (a b : Std.Array F192 2#usize) : Std.Array F192 2#usize :=
  mk2 (xor3 a.val[0]! b.val[0]!) (xor3 a.val[1]! b.val[1]!)

/-- The sum of two pairs, on their entries. -/
theorem add2_mk2 (x y x' y' : F192) :
    add2 (mk2 x y) (mk2 x' y') = mk2 (xor3 x x') (xor3 y y') := rfl

theorem xor3_assoc (a b c : F192) : xor3 (xor3 a b) c = xor3 a (xor3 b c) :=
  toE_inj (by rw [toE_xor3, toE_xor3, toE_xor3, toE_xor3, add_assoc])

theorem xor3_comm (a b : F192) : xor3 a b = xor3 b a :=
  toE_inj (by rw [toE_xor3, toE_xor3, add_comm])

theorem xor3_zero (a : F192) : xor3 ⟨0#u64, 0#u64, 0#u64⟩ a = a :=
  toE_inj (by rw [toE_xor3]; exact zero_add _)

/-- The reduction of `Dense::message`: the sum of two pairs. -/
theorem add2_call (a b : Std.Array F192 2#usize) :
    whir.FoldRoundsDense.message.closure_2.Insts.CoreOpsFunctionFnPairArrayF1922ArrayF1922ArrayF1922.call
      () (a, b) = ok (add2 a b) := by
  unfold whir.FoldRoundsDense.message.closure_2.Insts.CoreOpsFunctionFnPairArrayF1922ArrayF1922ArrayF1922.call
  show (do
    let f ← Array.index_usize a 0#usize
    let f1 ← Array.index_usize b 0#usize
    let f2 ← stable_primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add f f1
    let f3 ← Array.index_usize a 1#usize
    let f4 ← Array.index_usize b 1#usize
    let f5 ← stable_primitives.field.gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add f3 f4
    ok (Array.make 2#usize [f2, f5])) = _
  rsteps [Keccak256Proofs.array_index_eq a 0#usize (by decide),
    Keccak256Proofs.array_index_eq b 0#usize (by decide), Field.add_eq _ _,
    Keccak256Proofs.array_index_eq a 1#usize (by decide),
    Keccak256Proofs.array_index_eq b 1#usize (by decide), Field.add_eq _ _]
  rfl

/-- A left fold of `add2` stands, entry by entry, for the sum. -/
theorem toE_foldl_add2 (g : ℕ → Std.Array F192 2#usize) (l : List ℕ) :
    ∀ e : Std.Array F192 2#usize,
      toE (l.foldl (fun acc i ↦ add2 acc (g i)) e).val[0]! =
          l.foldl (fun acc i ↦ acc + toE (g i).val[0]!) (toE e.val[0]!) ∧
        toE (l.foldl (fun acc i ↦ add2 acc (g i)) e).val[1]! =
          l.foldl (fun acc i ↦ acc + toE (g i).val[1]!) (toE e.val[1]!) := by
  induction l with
  | nil => intro e; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro e
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    exact ih (add2 e (g a))

/-- **`map_reduce` under the sum of pairs from zero, for tasks specified by what they stand
for**: the sums of the tasks' entries. -/
theorem map_reduce_pairs {M : Type}
    (instM : core.ops.function.Fn M Std.Usize (Std.Array F192 2#usize)) (n : Std.Usize) (map : M)
    (P0 P1 : ℕ → E)
    (h : ∀ i : Std.Usize, i.val < n.val → ∃ y, instM.call map i = ok y ∧
      toE y.val[0]! = P0 i.val ∧ toE y.val[1]! = P1 i.val) :
    ∃ y, stable_parallel.map_reduce
        whir.FoldRoundsDense.message.closure.Insts.CoreOpsFunctionFnOnceTupleArrayF1922 instM
        whir.FoldRoundsDense.message.closure_2.Insts.CoreOpsFunctionFnPairArrayF1922ArrayF1922ArrayF1922
        n () map () = ok y ∧
      toE y.val[0]! = ∑ i ∈ Finset.range n.val, P0 i ∧
      toE y.val[1]! = ∑ i ∈ Finset.range n.val, P1 i := by
  have h' : ∀ k, k < n.val → ∃ y, (∀ i : Std.Usize, i.val = k → instM.call map i = ok y) ∧
      toE y.val[0]! = P0 k ∧ toE y.val[1]! = P1 k := by
    intro k hk
    obtain ⟨i, rfl⟩ := Multilinear.usize_of_lt n k hk
    obtain ⟨y, hy, hP⟩ := h i hk
    refine ⟨y, fun i' hi' ↦ ?_, hP⟩
    rw [(UScalar.eq_equiv _ _).2 hi']
    exact hy
  choose g hg using h'
  obtain ⟨e, he, hev⟩ := Keccak256Proofs.array_repeat 2#usize
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    (⟨0#u64, 0#u64, 0#u64⟩ : F192)
  obtain rfl : e = mk2 ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩ :=
    Aeneas.Std.Array.ext _ _ (hev.trans rfl)
  have hred := Pool.map_reduce_spec
    whir.FoldRoundsDense.message.closure.Insts.CoreOpsFunctionFnOnceTupleArrayF1922 instM
    whir.FoldRoundsDense.message.closure_2.Insts.CoreOpsFunctionFnPairArrayF1922ArrayF1922ArrayF1922
    n () map () (mk2 ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩)
    (fun k ↦ if hk : k < n.val then g k hk else mk2 ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩)
    add2
    ((bind_of_eq Field.zero_eq _).trans he)
    (fun i hi ↦ by
      rw [dite_eq_left hi]
      exact (hg i.val hi).1 i rfl)
    add2_call
    (fun a b c ↦ by
      obtain ⟨x, y, rfl⟩ := arr2_eq a
      obtain ⟨x', y', rfl⟩ := arr2_eq b
      obtain ⟨x'', y'', rfl⟩ := arr2_eq c
      rw [add2_mk2, add2_mk2, add2_mk2, add2_mk2, xor3_assoc, xor3_assoc])
    (fun a b ↦ by
      obtain ⟨x, y, rfl⟩ := arr2_eq a
      obtain ⟨x', y', rfl⟩ := arr2_eq b
      rw [add2_mk2, add2_mk2, xor3_comm, xor3_comm y])
    (fun a ↦ by
      obtain ⟨x, y, rfl⟩ := arr2_eq a
      rw [add2_mk2, xor3_zero, xor3_zero])
  obtain ⟨h0, h1⟩ := toE_foldl_add2
    (fun k ↦ if hk : k < n.val then g k hk else mk2 ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩)
    (List.range n.val) (mk2 ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩)
  refine ⟨_, hred, ?_, ?_⟩
  · rw [h0, Multilinear.foldl_range_add]
    refine (zero_add _).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk' : k < n.val := Finset.mem_range.1 hk
    rw [dite_eq_left hk']
    exact (hg k hk').2.1
  · rw [h1, Multilinear.foldl_range_add]
    refine (zero_add _).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk' : k < n.val := Finset.mem_range.1 hk
    rw [dite_eq_left hk']
    exact (hg k hk').2.2

/-! ## The message -/

/-- **`Dense::message`**, on two tables of one even size: the sums over the pairs of the
products at zero and at infinity. -/
theorem dense_message (d : whir.Dense) (hlen : d.w.length = d.f.length)
    (heven : 2 ∣ d.f.length) :
    ∃ m, whir.Dense.Insts.Stable_pcsWhirFoldRounds.message d = ok (m, d) ∧
      toE m.val[0]! = ∑ u ∈ Finset.range (d.f.length / 2),
        atZero (tableE d.w.val) (tableE d.f.val) u ∧
      toE m.val[1]! = ∑ u ∈ Finset.range (d.f.length / 2),
        atInf (tableE d.w.val) (tableE d.f.val) u := by
  obtain ⟨N, hN, M, rfl⟩ := usize_half
  have hfl : d.f.val.length ≤ Usize.max := d.f.property
  have hlen' : d.w.val.length = d.f.val.length := hlen
  obtain ⟨c, hc⟩ := heven
  have hc' : d.f.val.length = 2 * c := hc
  obtain ⟨pairs, hpairs, hpairsv⟩ := VerifierProofs.Multilinear.usize_div_two (Slice.len d.f)
  have hpv : pairs.val = c := by
    rw [hpairsv]
    show d.f.val.length / 2 = c
    omega
  obtain ⟨n, hn, hn1, hn2⟩ := div_ceil_spec pairs 4096#usize (by decide) (by
    show pairs.val + 4096 ≤ _; omega)
  have hn1' : pairs.val ≤ n.val * 4096 := hn1
  have hn2' : n.val * 4096 < pairs.val + 4096 := hn2
  have hWs : (tableE d.w.val).size = 2 * c := by simp [tableE, es, hlen', hc']
  have hFs : (tableE d.f.val).size = 2 * c := by simp [tableE, es, hc']
  obtain ⟨m, hm, hm0, hm1⟩ := map_reduce_pairs
    whir.FoldRoundsDense.message.closure_1.Insts.CoreOpsFunctionFnTupleUsizeArrayF1922 n
    (d.f, d.w, pairs)
    (fun t ↦ ∑ l ∈ Finset.range 4096, atZero (tableE d.w.val) (tableE d.f.val) (t * 4096 + l))
    (fun t ↦ ∑ l ∈ Finset.range 4096, atInf (tableE d.w.val) (tableE d.f.val) (t * 4096 + l))
    (fun t ht ↦ by
      have ht' : t.val < n.val := ht
      obtain ⟨y, hy, hy0, hy1⟩ := message_task_spec d.f d.w pairs t
        (by show d.f.val.length ≤ _; omega) (by show d.w.val.length ≤ _; omega) (by omega)
      exact ⟨y, (bind_of_eq (VerifierProofs.Library.vec_deref d.f) _).trans
        ((bind_of_eq (VerifierProofs.Library.vec_deref d.w) _).trans hy), hy0, hy1⟩)
  have hdiv : d.f.length / 2 = pairs.val := by
    show d.f.val.length / 2 = _
    omega
  refine ⟨m, ?_, ?_, ?_⟩
  · unfold whir.Dense.Insts.Stable_pcsWhirFoldRounds.message
    rsteps [VerifierProofs.Library.vec_len d.f, hpairs, WhirRounds.chunk_eq, hn, hm]
    rfl
  · rw [hm0, hdiv]
    exact sum_tasks _ _ _ hn1' fun u hu ↦ atZero_past _ _ u (by omega)
  · rw [hm1, hdiv]
    exact sum_tasks _ _ _ hn1' fun u hu ↦ atInf_past _ _ u (by omega) (by omega)

/-! ## The rounds -/

/-- The round polynomial's constant and `X²` coefficients, as sums over the pairs. -/
theorem prodRound_getD (st : Array E × Array E) :
    (prodRound st).getD 0 0 = ∑ u ∈ Finset.range (st.1.size / 2), atZero st.1 st.2 u ∧
      (prodRound st).getD 2 0 = ∑ u ∈ Finset.range (st.1.size / 2), atInf st.1 st.2 u := by
  unfold prodRound
  rw [Multilinear.sumCoeffs_three]
  exact ⟨rfl, rfl⟩

/-- **`Dense` stands for its two tables**, of one size that `k` halvings divide: with `k`
rounds to go. -/
theorem dense_rounds_of : ∀ (k : ℕ) (d : whir.Dense) (st : Array E × Array E),
    DenseIs d st → st.1.size = st.2.size → 2 ^ k ∣ st.1.size →
      Rounds denseRounds DenseIs k d st
  | 0, _, _, hd, _, _ => hd
  | k + 1, d, st, hd, hsize, hpow => by
    obtain ⟨hw, hf⟩ := hd
    have hwl : d.w.length = st.1.size := by rw [← hw]; simp [tableE, es]
    have hfl : d.f.length = st.2.size := by rw [← hf]; simp [tableE, es]
    obtain ⟨c, hc⟩ := hpow
    have hc' : st.1.size = 2 * (2 ^ k * c) := by rw [hc, pow_succ]; ring
    obtain ⟨m, hm, hm0, hm1⟩ := dense_message d (by rw [hwl, hfl, hsize])
      ⟨2 ^ k * c, by rw [hfl, ← hsize, hc']⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, m.val = [x, y] := List.length_eq_two.1 m.property
    obtain ⟨p0, p2⟩ := prodRound_getD st
    rw [hw, hf, hfl, ← hsize] at hm0 hm1
    refine ⟨m, d, hm, ?_, ?_, fun alpha ↦ ?_⟩
    · rw [p0, ← hm0, hxy]
      rfl
    · rw [p2, ← hm1, hxy]
      rfl
    · obtain ⟨f', hf', hf'v⟩ := fold_pairs_eq d.f alpha
      obtain ⟨w', hw', hw'v⟩ := fold_pairs_eq d.w alpha
      refine ⟨⟨f', w'⟩, ?_, ?_⟩
      · show whir.Dense.Insts.Stable_pcsWhirFoldRounds.fold d alpha = _
        unfold whir.Dense.Insts.Stable_pcsWhirFoldRounds.fold
        rsteps [VerifierProofs.Library.vec_deref d.f, hf', VerifierProofs.Library.vec_deref d.w,
          hw']
        rfl
      · refine dense_rounds_of k ⟨f', w'⟩ (prodFold st (toE alpha)) ⟨?_, ?_⟩ ?_ ?_
        · rw [hw'v, hw]; rfl
        · rw [hf'v, hf]; rfl
        · show (foldPairsA _ _).size = (foldPairsA _ _).size
          rw [Multilinear.foldPairsA_size, Multilinear.foldPairsA_size, hsize]
        · show 2 ^ k ∣ (foldPairsA _ _).size
          rw [Multilinear.foldPairsA_size, hc']
          exact ⟨c, by omega⟩

end PcsProofs.WhirRounds
