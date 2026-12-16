import PcsProofs.Basis.Parts

/-!
# `Terms::project`, the parts added

`project` adds the parts of a lane, one per range of blocks, into the lane's row.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`project` adds a part to its lane's row.** -/
theorem sum_task (row nr : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec F192))
    (rows : alloc.vec.Vec F192) (task : Std.Usize) (hnr : 0 < nr.val)
    (part : alloc.vec.Vec F192) (hpart : parts.val[task.val]? = some part)
    (hpl : part.val.length = row.val)
    (hfit : (task.val / nr.val + 1) * row.val ≤ rows.val.length) :
    ∃ rows', stack_open.basis.Terms.project_loop0_loop0 { start := 0#usize, «end» := row } row nr
        parts rows task = ok rows' ∧ rows'.val.length = rows.val.length ∧
      ∀ m, (es rows'.val).getD m 0 = (es rows.val).getD m 0 +
        if task.val / nr.val * row.val ≤ m ∧ m < task.val / nr.val * row.val + row.val
        then (es part.val).getD (m - task.val / nr.val * row.val) 0 else 0 := by
  have hs : (task.val / nr.val + 1) * row.val = task.val / nr.val * row.val + row.val :=
    Nat.succ_mul _ _
  have hrmax : rows.val.length ≤ Usize.max := by scalar_tac
  have htl : task.val < parts.val.length := (List.getElem?_eq_some_iff.mp hpart).1
  unfold stack_open.basis.Terms.project_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ row
    (fun t (acc : alloc.vec.Vec F192) ↦ acc.val.length = rows.val.length ∧
      ∀ m, (es acc.val).getD m 0 = (es rows.val).getD m 0 +
        if task.val / nr.val * row.val ≤ m ∧ m < task.val / nr.val * row.val + t
        then (es part.val).getD (m - task.val / nr.val * row.val) 0 else 0) _ ?_ ?_
    0#usize rows (by scalar_tac)
    ⟨rfl, fun m ↦ by
      rw [ite_eq_right (by show ¬ (_ ∧ m < _ + 0); omega), add_zero]⟩
  · rintro t acc ht ⟨hlen, hinv⟩
    refine ⟨acc, ?_, hlen, fun m ↦ by rw [hinv m, ht]⟩
    unfold stack_open.basis.Terms.project_loop0_loop0.body
    rust_run [Keccak256Proofs.range_next_ge t row ht.ge]
  · rintro t acc ht ⟨hlen, hinv⟩
    obtain ⟨t', ht'v, hnext⟩ := Keccak256Proofs.range_next_lt t row ht
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.KeccakGkr.usize_div task nr hnr
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul i row (by rw [hiv]; omega)
    rw [hiv] at hi1v
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 t (by omega)
    rw [hi1v] at hi2v
    obtain ⟨f, back, hidx, hfv, hback⟩ := VerifierProofs.Library.vec_index_mut acc i2 (by
      show i2.val < acc.val.length
      omega)
    obtain ⟨v, hv, hvv⟩ := VerifierProofs.Library.vec_index parts task htl
    rw [hpart] at hvv
    cases Option.some.inj hvv
    obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.vec_index part t (by
      show t.val < part.val.length
      omega)
    obtain ⟨f2, hf2, hf2v⟩ := Field.add_assign_spec f f1
    have hfe : (es acc.val).getD i2.val 0 = toE f := by
      simp [es, List.getD_eq_getElem?_getD, hfv]
    have hf1e : (es part.val).getD t.val 0 = toE f1 := by
      simp [es, List.getD_eq_getElem?_getD, hf1v]
    refine ⟨t', back f2, ht'v, ?_, by rw [hback, List.length_set, hlen], fun m ↦ ?_⟩
    · unfold stack_open.basis.Terms.project_loop0_loop0.body
      rust_run [hnext, hi, hi1, hi2, hidx, hv, hf1, hf2]
    · rw [hback, es_set_getD _ _ _ _ (by omega), ht'v]
      by_cases hm : m = i2.val
      · rw [ite_eq_left hm, hf2v, ← hfe, ← hm, hinv m, ite_eq_right (by omega),
          ite_eq_left (by omega), add_zero,
          show m - task.val / nr.val * row.val = t.val by omega, hf1e]
      · rw [ite_eq_right hm, hinv m]
        congr 1
        split_ifs <;> first | rfl | (exfalso; omega)

/-- **`project` adds a lane's parts into the lane's row.** -/
theorem sum_rows (row nr : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec F192))
    (rows : alloc.vec.Vec F192) (lanes : ℕ) (hnr : 0 < nr.val)
    (hpl : parts.val.length = lanes * nr.val)
    (hpart : ∀ part ∈ parts.val, part.val.length = row.val)
    (hrl : rows.val.length = lanes * row.val) :
    ∃ rows', stack_open.basis.Terms.project_loop0
        { start := 0#usize, «end» := Slice.len parts } row nr parts rows = ok rows' ∧
      rows'.val.length = rows.val.length ∧
      ∀ lane < lanes, ∀ t < row.val, (es rows'.val).getD (lane * row.val + t) 0 =
        (es rows.val).getD (lane * row.val + t) 0 +
          ∑ k ∈ Finset.range nr.val, (es ((parts.val.map (·.val)).getD (lane * nr.val + k) [])).getD t 0 := by
  have hlen0 : (Slice.len parts).val = parts.val.length := rfl
  unfold stack_open.basis.Terms.project_loop0
  refine VerifierProofs.Loops.range_loop _ (Slice.len parts)
    (fun T (acc : alloc.vec.Vec F192) ↦ acc.val.length = rows.val.length ∧
      ∀ lane < lanes, ∀ t < row.val, (es acc.val).getD (lane * row.val + t) 0 =
        (es rows.val).getD (lane * row.val + t) 0 +
          ∑ k ∈ Finset.range nr.val, if lane * nr.val + k < T
            then (es ((parts.val.map (·.val)).getD (lane * nr.val + k) [])).getD t 0 else 0) _ ?_ ?_
    0#usize rows (by scalar_tac)
    ⟨rfl, fun lane _ t _ ↦ by simp⟩
  · rintro T acc hT ⟨hlen, hinv⟩
    refine ⟨acc, ?_, hlen, fun lane hlane t ht ↦ ?_⟩
    · unfold stack_open.basis.Terms.project_loop0.body
      rust_run [Keccak256Proofs.range_next_ge T _ hT.ge]
    · rw [hinv lane hlane t ht]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < nr.val := Finset.mem_range.1 hk
      have h1 : (lane + 1) * nr.val ≤ lanes * nr.val := Nat.mul_le_mul_right _ hlane
      have h2 : (lane + 1) * nr.val = lane * nr.val + nr.val := Nat.succ_mul _ _
      rw [ite_eq_left (by omega)]
  · rintro T acc hT ⟨hlen, hinv⟩
    obtain ⟨T', hT'v, hnext⟩ := Keccak256Proofs.range_next_lt T _ hT
    have hTl : T.val < parts.val.length := hT
    have hdm : T.val / nr.val * nr.val + T.val % nr.val = T.val := Nat.div_add_mod' _ _
    have hmod : T.val % nr.val < nr.val := Nat.mod_lt _ hnr
    have hdl : T.val / nr.val < lanes :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpl]; exact hTl)
    have h1 : (T.val / nr.val + 1) * row.val ≤ lanes * row.val := Nat.mul_le_mul_right _ hdl
    obtain ⟨acc', hacc', hlen', hacc'v⟩ := sum_task row nr parts acc T hnr parts.val[T.val]
      (List.getElem?_eq_getElem hTl) (hpart _ (List.getElem_mem hTl)) (by omega)
    have hget : (parts.val.map (·.val)).getD T.val [] = parts.val[T.val].val := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hTl,
        Option.map_some, Option.getD_some]
    refine ⟨T', acc', hT'v, ?_, hlen'.trans hlen, fun lane hlane t ht ↦ ?_⟩
    · unfold stack_open.basis.Terms.project_loop0.body
      rust_run [hnext, hacc']
    · rw [hacc'v, hinv lane hlane t ht, add_assoc]
      congr 1
      by_cases hl : lane = T.val / nr.val
      · have hdm' : lane * nr.val + T.val % nr.val = T.val := by rw [hl]; exact hdm
        have hsum : ∑ k ∈ Finset.range nr.val, (if lane * nr.val + k < T'.val
            then (es ((parts.val.map (·.val)).getD (lane * nr.val + k) [])).getD t 0 else 0) =
            (∑ k ∈ Finset.range nr.val, if lane * nr.val + k < T.val
              then (es ((parts.val.map (·.val)).getD (lane * nr.val + k) [])).getD t 0 else 0) +
            ∑ k ∈ Finset.range nr.val, if k = T.val % nr.val
              then (es ((parts.val.map (·.val)).getD (lane * nr.val + k) [])).getD t 0 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> first | (exfalso; omega) | simp
        rw [hsum, Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_range.2 hmod),
          ite_eq_left (by rw [hl]; omega), hl, hdm,
          show T.val / nr.val * row.val + t - T.val / nr.val * row.val = t by omega,
          hget]
      · have hne : ¬ (T.val / nr.val * row.val ≤ lane * row.val + t ∧
            lane * row.val + t < T.val / nr.val * row.val + row.val) := by
          rintro ⟨ha, hb⟩
          rcases Nat.lt_or_gt_of_ne hl with h | h
          · have := Nat.mul_le_mul_right row.val (show lane + 1 ≤ T.val / nr.val from h)
            rw [Nat.succ_mul] at this
            omega
          · have := Nat.mul_le_mul_right row.val (show T.val / nr.val + 1 ≤ lane from h)
            rw [Nat.succ_mul] at this
            omega
        rw [ite_eq_right hne, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < nr.val := Finset.mem_range.1 hk
        have hneq : lane * nr.val + k ≠ T.val := fun h ↦
          hl (idx_inj nr.val _ _ _ _ hmod hk' (h.trans hdm.symm)).1
        split_ifs <;> first | rfl | (exfalso; omega)

end PcsProofs.Basis
