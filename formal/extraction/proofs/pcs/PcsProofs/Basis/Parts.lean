import PcsProofs.Basis.Range

/-!
# The parts of `Terms::project`

`project` splits a lane's blocks into ranges of `per` blocks and projects each range in a task
of the pool. The ranges partition the blocks, so the parts of a lane add up to its projection.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `a.div_ceil(b)`: the least count of `b`s that covers `a`. -/
theorem div_ceil_spec (a b : Std.Usize) (hb : 0 < b.val) :
    ∃ z, core.num.Usize.div_ceil a b = ok z ∧ a.val ≤ b.val * z.val ∧
      b.val * z.val < a.val + b.val := by
  obtain ⟨d, hd, hdv⟩ := VerifierProofs.KeccakGkr.usize_div a b hb
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_mod a b hb
  have hdm : b.val * d.val + r.val = a.val := by
    rw [hdv, hrv]
    exact Nat.div_add_mod _ _
  have hrb : r.val < b.val := by
    rw [hrv]
    exact Nat.mod_lt _ hb
  have hsucc : b.val * (d.val + 1) = b.val * d.val + b.val := Nat.mul_succ _ _
  have hdle : d.val ≤ b.val * d.val := Nat.le_mul_of_pos_left _ hb
  unfold core.num.Usize.div_ceil
  by_cases h0 : r > 0#usize
  · have h0' : 0 < r.val := by scalar_tac
    have hamax : a.val ≤ Usize.max := by scalar_tac
    obtain ⟨z, hz, hzv⟩ := VerifierProofs.Multilinear.usize_add d 1#usize (by
      show d.val + 1 ≤ _
      omega)
    replace hzv : z.val = d.val + 1 := hzv
    refine ⟨z, ?_, by rw [hzv]; omega, by rw [hzv]; omega⟩
    refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
    rw [ite_eq_left h0]
    exact hz
  · have h0' : r.val = 0 := by scalar_tac
    refine ⟨d, ?_, by omega, by omega⟩
    refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
    rw [ite_eq_right h0]

/-- `as_chunks::<64>`: the chunks of 64, in order, and what is left. -/
theorem as_chunks_block {T : Type} (s : Slice T) :
    ∃ (c : Slice (Std.Array T 64#usize)) (rest : Slice T),
      core.slice.Slice.as_chunks 64#usize s = ok (c, rest) ∧
      c.val.map (·.val) = (List.range (s.val.length / 64)).map (fun i ↦
        (s.val.drop (i * 64)).take 64) ∧
      rest.val = s.val.drop (s.val.length / 64 * 64) := by
  have h64 : ¬ (64#usize : Std.Usize).val = 0 := by decide
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right h64]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [Keccak256Proofs.slice_from_val, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    simp [Function.comp_def]
    rfl
  · rw [Keccak256Proofs.slice_from_val]
    rfl

/-- **The ranges of `per` blocks partition the blocks.** -/
theorem sum_parts (f : ℕ → E) (per n : ℕ) : ∀ K,
    ∑ k ∈ Finset.range K, ∑ h ∈ Finset.Ico (k * per) (min ((k + 1) * per) n), f h =
      ∑ h ∈ Finset.range (min (K * per) n), f h
  | 0 => by simp
  | K + 1 => by
    have hs : (K + 1) * per = K * per + per := Nat.succ_mul _ _
    rw [Finset.sum_range_succ, sum_parts f per n K]
    rcases Nat.le_total (K * per) n with h | h
    · rw [Nat.min_eq_left h, Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega), Finset.Ico_eq_empty_of_le h,
        Finset.sum_empty, add_zero]

/-- An entry of a part of a list. -/
theorem take_drop_get {T : Type} [Inhabited T] (l : List T) (a n h : ℕ) (hh : h < n) :
    ((l.drop a).take n)[h]! = l[a + h]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, hh, ↓reduceIte,
    List.getElem?_drop]

/-- **A task of `project`** projects a range of a lane's blocks. -/
theorem part_call {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (hfits : nTerms cl rg ≤ Usize.max)
    (hq : (cl.length + 1) * 2 ^ (lv - 6) ≤ Usize.max) (blocks : Slice (Array F64 64#usize))
    (nb per nr : Std.Usize) (lanes : ℕ) (hnb : nb.val = 2 ^ (lv - 6))
    (hbl : blocks.length = lanes * nb.val) (hper : 0 < per.val)
    (hnr1 : nb.val ≤ per.val * nr.val) (hnr2 : per.val * nr.val < nb.val + per.val)
    (hmax : nb.val + per.val ≤ Usize.max) (task : Std.Usize) (htask : task.val < lanes * nr.val) :
    ∃ v, stack_open.basis.Terms.project.closure.Insts.CoreOpsFunctionFnTupleUsizeVecF192.call
        (nr, terms, blocks, nb, per) task = ok v ∧ v.val.length = nTerms cl rg ∧
      ∀ t < nTerms cl rg, (es v.val).getD t 0 =
        ∑ h ∈ Finset.Ico (task.val % nr.val * per.val)
            (min ((task.val % nr.val + 1) * per.val) nb.val),
          ∑ x ∈ Finset.range 64,
            ofK ((ks (blocks.val[task.val / nr.val * nb.val + h]!).val).getD x 0) *
              termAt lv cl rg t (64 * h + x) := by
  have hnbpos : 0 < nb.val := by rw [hnb]; exact Nat.pos_of_ne_zero (by positivity)
  have hnr : 0 < nr.val := by
    rcases Nat.eq_zero_or_pos nr.val with h | h
    · rw [h, Nat.mul_zero] at hnr1
      omega
    · exact h
  replace hbl : blocks.val.length = lanes * nb.val := hbl
  have hblmax : blocks.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨lane, hlane, hlanev⟩ := VerifierProofs.KeccakGkr.usize_div task nr hnr
  obtain ⟨k, hk, hkv⟩ := VerifierProofs.KeccakGkr.usize_mod task nr hnr
  have hll : lane.val < lanes := by
    rw [hlanev]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htask)
  have hkl : k.val < nr.val := by
    rw [hkv]
    exact Nat.mod_lt _ hnr
  have hlb : (lane.val + 1) * nb.val ≤ lanes * nb.val := Nat.mul_le_mul_right _ hll
  have hlb' : (lane.val + 1) * nb.val = lane.val * nb.val + nb.val := Nat.succ_mul _ _
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul lane nb (by omega)
  obtain ⟨s1, hs1, hs1v⟩ := VerifierProofs.Library.slice_index_from blocks i3 (by
    show i3.val ≤ blocks.val.length
    omega)
  obtain ⟨s2, hs2, hs2v⟩ := PcsProofs.Ntt.slice_range_to s1 nb (by
    show nb.val ≤ s1.val.length
    rw [hs1v, List.length_drop]
    omega)
  have hkp : (k.val + 1) * per.val ≤ nr.val * per.val := Nat.mul_le_mul_right _ hkl
  have hkp' : (k.val + 1) * per.val = k.val * per.val + per.val := Nat.succ_mul _ _
  have hcomm : nr.val * per.val = per.val * nr.val := Nat.mul_comm _ _
  obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_mul k per (by omega)
  obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Multilinear.usize_add k 1#usize (by scalar_tac)
  replace hi5v : i5.val = k.val + 1 := hi5v
  obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Multilinear.usize_mul i5 per (by rw [hi5v]; omega)
  rw [hi5v] at hi6v
  obtain ⟨i7, hi7, hi7v⟩ := PcsProofs.Ntt.usize_min i6 nb
  obtain ⟨v, hv, hvl, hvv⟩ := project_range_spec hT hfits hq s2 { start := i4, «end» := i7 }
    (by show i4.val < i7.val; omega) (by show i7.val ≤ _; omega) (by
      show i7.val ≤ s2.val.length
      rw [hs2v, List.length_take, hs1v, List.length_drop]
      omega)
  refine ⟨v, ?_, hvl, fun t ht ↦ ?_⟩
  · unfold stack_open.basis.Terms.project.closure.Insts.CoreOpsFunctionFnTupleUsizeVecF192.call
    rust_run [hlane, hk, hi3, hs1, hs2, hi4, hi5, hi6, hi7, hv]
  · rw [hvv t ht]
    show ∑ h ∈ Finset.Ico i4.val i7.val, _ = _
    rw [hi4v, hi7v, hi6v, hkv]
    refine Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mem_Ico] at hh
    rw [hs2v, hs1v, take_drop_get _ _ _ _ (by omega), hi3v, hlanev]

end PcsProofs.Basis
