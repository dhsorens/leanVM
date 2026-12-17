import PcsProofs.WhirRounds.Pairs

/-!
# `Dense::message`'s tasks

A task of the round's message adds, over its `CHUNK` pairs of entries, the products of the two
tables at zero and at infinity, eight pairs a turn in two accumulators (`message_task`). A turn
reads whole blocks of eight, so it reads past the pairs where they are not a multiple of eight:
on tables of at most twice as many entries as pairs those entries are zero, and a task's sums
are over all its `CHUNK` pairs.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open stable_pcs
open PcsProofs.Ntt
open stable_primitives.field.lanes.portable (F192x8 Acc8)

namespace PcsProofs.WhirRounds

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The product of the two tables at zero, on pair `u`. -/
def atZero (W F : Array E) (u : ℕ) : E := W.getD (2 * u) 0 * F.getD (2 * u) 0

/-- The product of the two tables at infinity, on pair `u`. -/
def atInf (W F : Array E) (u : ℕ) : E :=
  (W.getD (2 * u) 0 + W.getD (2 * u + 1) 0) * (F.getD (2 * u) 0 + F.getD (2 * u + 1) 0)

/-- A pair past both tables adds nothing at zero. -/
theorem atZero_past (W F : Array E) (u : ℕ) (hW : W.size ≤ 2 * u) : atZero W F u = 0 := by
  simp [atZero, Array.getD_eq_getD_getElem?, hW]

/-- A pair past both tables adds nothing at infinity. -/
theorem atInf_past (W F : Array E) (u : ℕ) (hW : W.size ≤ 2 * u) (hF : F.size ≤ 2 * u) :
    atInf W F u = 0 := by
  have hW1 : W.size ≤ 2 * u + 1 := by omega
  have hF1 : F.size ≤ 2 * u + 1 := by omega
  simp [atInf, Array.getD_eq_getD_getElem?, hW, hF, hW1, hF1]

/-- `CHUNK` is `4096`. -/
theorem chunk_eq : whir.CHUNK = ok 4096#usize := by
  unfold whir.CHUNK
  have hb : (12#i32).toNat < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have : (1#usize <<< 12#i32) ⦃ z => z.val = 4096 ⦄ := by
    step*
    rw [z_post]
    have : (4096 : ℕ) < Usize.size := by scalar_tac
    exact Nat.mod_eq_of_lt this
  obtain ⟨c, hc, hv⟩ := WP.spec_imp_exists this
  rw [hc]
  exact congrArg ok ((UScalar.eq_equiv _ _).2 hv)

/-- The sum of the products of two lane values, entry by entry. -/
theorem sumE_zipWith_mul (a b : F192x8) :
    sumE (List.zipWith (· * ·) (es a.val) (es b.val)) =
      ∑ n ∈ Finset.range 8, toE a.val[n]! * toE b.val[n]! := by
  have ha : a.val.length = 8 := a.property
  have hb : b.val.length = 8 := b.property
  rw [Multilinear.sumE_eq_sum, show (List.zipWith (· * ·) (es a.val) (es b.val)).length = 8 by
    simp [es, ha, hb]]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : n < 8 := Finset.mem_range.1 hn
  rw [zipWith_getD _ _ _ _ (by simp [es, ha, hn']) (by simp [es, hb, hn']),
    es_getD _ _ (by omega), es_getD _ _ (by omega)]

/-- `Acc8`'s `+=` adds what the two stand for. -/
theorem acc_add_assign (acc u : Acc8) :
    ∃ c, Acc8.Insts.CoreOpsArithAddAssignAcc8.add_assign acc u = ok c ∧
      Field.sumA c = Field.sumA acc + Field.sumA u := by
  obtain ⟨c, hc, hcv⟩ := Field.acc_add_spec acc u
  exact ⟨c, hc, Field.sumA_add acc u c hcv⟩

/-- **A turn of `message_task`'s loop**: eight pairs' products added to both accumulators. -/
theorem message_turn (f w : Slice F192) (e : Std.Usize) (zero inf : Acc8) (q : Std.Usize)
    (hlt : q.val < e.val) (hq : 2 * (q.val + 7) + 1 ≤ Usize.max) :
    ∃ z i q', whir.message_task_loop.body f w e zero inf q = ok (.cont (z, i, q')) ∧
      q'.val = q.val + 8 ∧
      Field.sumA z = Field.sumA zero +
        ∑ n ∈ Finset.range 8, atZero (tableE w.val) (tableE f.val) (q.val + n) ∧
      Field.sumA i = Field.sumA inf +
        ∑ n ∈ Finset.range 8, atInf (tableE w.val) (tableE f.val) (q.val + n) := by
  obtain ⟨f0, f1, hpf, hf0, hf1⟩ := pairs8_spec f q hq
  obtain ⟨w0, w1, hpw, hw0, hw1⟩ := pairs8_spec w q hq
  obtain ⟨a, ha, hav⟩ := Field.lanes_mul_unreduced_spec w0 f0
  obtain ⟨z, hz, hzv⟩ := acc_add_assign zero a
  obtain ⟨ws, hws, hwsv⟩ := Lanes.add_spec w0 w1
  obtain ⟨fs, hfs, hfsv⟩ := Lanes.add_spec f0 f1
  obtain ⟨a1, ha1, ha1v⟩ := Field.lanes_mul_unreduced_spec ws fs
  obtain ⟨i, hi, hiv⟩ := acc_add_assign inf a1
  obtain ⟨q', hq', hq'v⟩ := VerifierProofs.Multilinear.usize_add q 8#usize (by
    show q.val + 8 ≤ _; omega)
  have l8 : ∀ a : F192x8, a.val.length = 8 := fun a ↦ a.property
  have e8 : ∀ a : F192x8, (es a.val).length = 8 := fun a ↦ by simp [es, l8 a]
  have hlt' : q < e := by scalar_tac
  refine ⟨z, i, q', ?_, hq'v, ?_, ?_⟩
  · unfold whir.message_task_loop.body
    rw [ite_eq_left hlt']
    rsteps [hpf, hpw]
    show (do
      let a ← F192x8.mul_unreduced w0 f0
      let zero1 ← Acc8.Insts.CoreOpsArithAddAssignAcc8.add_assign zero a
      let fx ← F192x8.Insts.CoreOpsArithAddF192x8F192x8.add w0 w1
      let fx1 ← F192x8.Insts.CoreOpsArithAddF192x8F192x8.add f0 f1
      let a1 ← F192x8.mul_unreduced fx fx1
      let infinity1 ← Acc8.Insts.CoreOpsArithAddAssignAcc8.add_assign inf a1
      let q1 ← q + 8#usize
      ok (ControlFlow.cont (zero1, infinity1, q1))) = _
    rsteps [ha, hz, hws, hfs, ha1, hi, hq']
    rfl
  · rw [hzv, show Field.sumA a = sumE (a.val.map Field.redU) from rfl, hav, sumE_zipWith_mul]
    refine congrArg (Field.sumA zero + ·) (Finset.sum_congr rfl fun n hn ↦ ?_)
    have hn' : n < 8 := Finset.mem_range.1 hn
    rw [hw0 n hn', hf0 n hn']
    rfl
  · rw [hiv, show Field.sumA a1 = sumE (a1.val.map Field.redU) from rfl, ha1v, sumE_zipWith_mul]
    refine congrArg (Field.sumA inf + ·) (Finset.sum_congr rfl fun n hn ↦ ?_)
    have hn' : n < 8 := Finset.mem_range.1 hn
    rw [← es_getD _ _ (by rw [l8]; exact hn'), ← es_getD _ _ (by rw [l8]; exact hn'), hwsv, hfsv,
      zipWith_getD _ _ _ _ (by rw [e8]; exact hn') (by rw [e8]; exact hn'),
      zipWith_getD _ _ _ _ (by rw [e8]; exact hn') (by rw [e8]; exact hn'),
      es_getD _ _ (by rw [l8]; exact hn'), es_getD _ _ (by rw [l8]; exact hn'),
      es_getD _ _ (by rw [l8]; exact hn'), es_getD _ _ (by rw [l8]; exact hn'),
      hw0 n hn', hw1 n hn', hf0 n hn', hf1 n hn']
    rfl

/-- **`message_task`**: the sums, over the task's `CHUNK` pairs, of the products at zero and at
infinity, on tables that end where the pairs do. -/
theorem message_task_spec (f w : Slice F192) (pairs t : Std.Usize)
    (hf : f.length ≤ 2 * pairs.val) (hw : w.length ≤ 2 * pairs.val)
    (ht : 2 * ((t.val + 1) * 4096) ≤ Usize.max + 1) :
    ∃ y : Std.Array F192 2#usize, whir.message_task f w pairs t = ok y ∧
      toE y.val[0]! = ∑ l ∈ Finset.range 4096,
        atZero (tableE w.val) (tableE f.val) (t.val * 4096 + l) ∧
      toE y.val[1]! = ∑ l ∈ Finset.range 4096,
        atInf (tableE w.val) (tableE f.val) (t.val * 4096 + l) := by
  obtain ⟨zero, hzero, hzerov⟩ := Field.acc_zero_spec
  obtain ⟨t1, ht1, ht1v⟩ := VerifierProofs.Multilinear.usize_add t 1#usize (by
    show t.val + 1 ≤ _; omega)
  have ht1v' : t1.val = t.val + 1 := ht1v
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul t1 4096#usize (by
    show t1.val * 4096 ≤ _; omega)
  have hi2v' : i2.val = (t.val + 1) * 4096 := by rw [← ht1v']; exact hi2v
  obtain ⟨e, he, hev⟩ := VerifierProofs.Whir.Queries.usize_min i2 pairs
  obtain ⟨q0, hq0, hq0v⟩ := VerifierProofs.Multilinear.usize_mul t 4096#usize (by
    show t.val * 4096 ≤ _; omega)
  have hq0v' : q0.val = t.val * 4096 := hq0v
  have hWs : (tableE w.val).size ≤ 2 * pairs.val := by simpa [tableE, es] using hw
  have hFs : (tableE f.val).size ≤ 2 * pairs.val := by simpa [tableE, es] using hf
  obtain ⟨r, hr, c, hc4, hc, hrz, hri⟩ := PcsProofs.Ntt.loop_measure
    (fun x : Acc8 × Acc8 × Std.Usize ↦ whir.message_task_loop.body f w e x.1 x.2.1 x.2.2)
    (fun x ↦ ∃ c, x.2.2.val = t.val * 4096 + 8 * c ∧ 8 * c ≤ 4096 ∧
      Field.sumA x.1 = ∑ l ∈ Finset.range (8 * c), atZero (tableE w.val) (tableE f.val) (t.val * 4096 + l) ∧
      Field.sumA x.2.1 = ∑ l ∈ Finset.range (8 * c), atInf (tableE w.val) (tableE f.val) (t.val * 4096 + l))
    (fun r : Acc8 × Acc8 ↦ ∃ c, 8 * c ≤ 4096 ∧
      (8 * c = 4096 ∨ pairs.val ≤ t.val * 4096 + 8 * c) ∧
      Field.sumA r.1 = ∑ l ∈ Finset.range (8 * c), atZero (tableE w.val) (tableE f.val) (t.val * 4096 + l) ∧
      Field.sumA r.2 = ∑ l ∈ Finset.range (8 * c), atInf (tableE w.val) (tableE f.val) (t.val * 4096 + l))
    (fun x ↦ t.val * 4096 + 4096 + 8 - x.2.2.val) (by
      rintro ⟨z, i, q⟩ ⟨c, hqc, hc, hz, hi⟩
      replace hqc : q.val = t.val * 4096 + 8 * c := hqc
      by_cases hlt : q.val < e.val
      · right
        have hc' : 8 * c < 4096 := by omega
        obtain ⟨z', i', q', hbody, hq', hz', hi'⟩ := message_turn f w e z i q hlt (by omega)
        refine ⟨(z', i', q'), hbody, ⟨c + 1, by show q'.val = _; omega, by omega, ?_, ?_⟩,
          by show _ - q'.val < _ - q.val; omega⟩
        · show Field.sumA z' = _
          rw [hz', show 8 * (c + 1) = 8 * c + 8 by omega, Finset.sum_range_add,
            show Field.sumA z = _ from hz, hqc]
          simp only [Nat.add_assoc]
        · show Field.sumA i' = _
          rw [hi', show 8 * (c + 1) = 8 * c + 8 by omega, Finset.sum_range_add,
            show Field.sumA i = _ from hi, hqc]
          simp only [Nat.add_assoc]
      · left
        have hlt' : ¬ q < e := by scalar_tac
        refine ⟨(z, i), ?_, c, hc, by omega, hz, hi⟩
        show whir.message_task_loop.body f w e z i q = _
        unfold whir.message_task_loop.body
        rw [ite_eq_right hlt'])
    (zero, zero, q0) ⟨0, hq0v'.trans (Nat.add_zero _).symm, by norm_num,
      by rw [Nat.mul_zero, Finset.sum_range_zero]; exact hzerov,
      by rw [Nat.mul_zero, Finset.sum_range_zero]; exact hzerov⟩
  obtain ⟨y0, hy0, hy0v⟩ := Field.acc_sum_spec r.1
  obtain ⟨y1, hy1, hy1v⟩ := Field.acc_sum_spec r.2
  have hrest : ∀ g : ℕ → E, (∀ u, pairs.val ≤ u → g u = 0) →
      ∑ l ∈ Finset.range 4096, g (t.val * 4096 + l) =
        ∑ l ∈ Finset.range (8 * c), g (t.val * 4096 + l) := by
    intro g hg
    rcases hc with hc | hc
    · rw [hc]
    · obtain ⟨d, hd⟩ : ∃ d, 8 * c + d = 4096 := ⟨4096 - 8 * c, by omega⟩
      rw [show Finset.range 4096 = Finset.range (8 * c + d) by rw [hd], Finset.sum_range_add,
        Finset.sum_eq_zero (s := Finset.range d) (fun l _ ↦ hg _ (by omega)), add_zero]
  refine ⟨Array.make 2#usize [y0, y1], ?_, ?_, ?_⟩
  · unfold whir.message_task whir.message_task_loop
    refine (bind_of_eq hzero _).trans ((bind_of_eq ht1 _).trans ((bind_of_eq chunk_eq _).trans
      ((bind_of_eq hi2 _).trans ((bind_of_eq he _).trans ((bind_of_eq hq0 _).trans ?_)))))
    exact (bind_of_eq hr _).trans ((bind_of_eq hy0 _).trans ((bind_of_eq hy1 _).trans rfl))
  · show toE y0 = _
    rw [hy0v, hrz, hrest _ fun u hu ↦ atZero_past _ _ u (by omega)]
  · show toE y1 = _
    rw [hy1v, hri, hrest _ fun u hu ↦ atInf_past _ _ u (by omega) (by omega)]

end PcsProofs.WhirRounds
