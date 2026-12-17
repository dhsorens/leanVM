import PcsProofs.RingSwitch.Defs

/-!
# `F192::bit`, `RingWeight::apply`'s loop and `transpose_s_hat`'s loops

Both functions walk the 192 coordinates and test each with `F192::bit`. `apply` adds the image at
each set coordinate. `transpose_s_hat` sets bit `i` of word `w` where coordinate `w` of slice `i`
is set: after the slices below `i` and the coordinates below `w` of slice `i`, bit `k` of word
`w'` is coordinate `w'` of slice `k` where that slice and coordinate were reached, and clear
elsewhere (`Reached`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier
open stable_pcs

namespace PcsProofs.RingSwitch

/-- **`F192::bit` is the coordinate**: `1` exactly where it is set. -/
theorem bit_spec (x : F192) (w : Std.Usize) (hw : w.val < 192) :
    ∃ b, stable_primitives.field.gf2_64x3.F192.bit x w = ok b ∧
      (b = 1#u64 ↔ bitOf x w.val = true) := by
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.KeccakGkr.usize_div w 64#usize (by decide)
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_mod w 64#usize (by decide)
  have hqv' : q.val = w.val / 64 := hqv
  have hrv' : r.val = w.val % 64 := hrv
  obtain ⟨z, hz, hzv⟩ := VerifierProofs.Field.u64_shr_usize
    ((Array.make 3#usize [x.c0, x.c1, x.c2]).val[q.val]!) r (by omega)
  refine ⟨z &&& 1#u64, ?_, ?_⟩
  · unfold stable_primitives.field.gf2_64x3.F192.bit
      stable_primitives.field.gf2_64x3.F192.to_limbs
    rw [Aeneas.Std.bind_ok, hq, Aeneas.Std.bind_ok,
      Keccak256Proofs.array_index_eq _ q (by show q.val < 3; omega), Aeneas.Std.bind_ok, hr,
      Aeneas.Std.bind_ok, hz, Aeneas.Std.bind_ok]
  · rw [VerifierProofs.Field.u64_and_one, hzv, bitOf, Nat.testBit_eq_decide_div_mod_eq, hrv', hqv']
    simp only [decide_eq_true_eq]
    have hcases : w.val / 64 = 0 ∨ w.val / 64 = 1 ∨ w.val / 64 = 2 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> rfl

/-! ## `RingWeight::apply` -/

/-- **`RingWeight::apply` sums the images at the set coordinates.** -/
theorem apply_eq (rw : ring_switch.RingWeight) (value : F192) :
    ∃ r, ring_switch.RingWeight.apply rw value = ok r ∧
      toE r = sumE (((List.range 192).filter (bitOf value)).map fun w ↦
        (es rw.phi.val).getD w 0) := by
  have h192 : ring_switch.DEGREE_E = 192#usize := by unfold ring_switch.DEGREE_E; rfl
  unfold ring_switch.RingWeight.apply ring_switch.RingWeight.apply_loop
  rw [Field.zero_eq, Aeneas.Std.bind_ok, h192]
  refine VerifierProofs.Loops.range_loop _ 192#usize
    (fun i acc ↦ toE acc = sumE (((List.range i).filter (bitOf value)).map fun w ↦
      (es rw.phi.val).getD w 0)) _ ?_ ?_ 0#usize ⟨0#u64, 0#u64, 0#u64⟩ (by scalar_tac) rfl
  · rintro i acc hi hinv
    refine ⟨acc, ?_, by rw [hinv, hi]; rfl⟩
    simp only [ring_switch.RingWeight.apply_loop.body,
      Keccak256Proofs.range_next_ge i 192#usize hi.ge, Aeneas.Std.bind_ok]
    rfl
  · rintro i acc hi hinv
    have hi' : i.val < 192 := hi
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i 192#usize hi
    obtain ⟨b, hb, hbv⟩ := bit_spec value i hi'
    have hlen : i.val < rw.phi.val.length := by
      have : rw.phi.val.length = 192 := rw.phi.property
      omega
    have hstep : ∀ c : Bool, bitOf value i.val = c →
        sumE (((List.range i'.val).filter (bitOf value)).map fun w ↦ (es rw.phi.val).getD w 0) =
          if c then sumE (((List.range i.val).filter (bitOf value)).map fun w ↦
            (es rw.phi.val).getD w 0) + toE (rw.phi.val[i.val]!) else
            sumE (((List.range i.val).filter (bitOf value)).map fun w ↦
              (es rw.phi.val).getD w 0) := by
      intro c hc
      rw [hi'v, List.range_succ, List.filter_append, List.map_append, sumE, List.foldl_append]
      cases c
      · simp [hc, sumE]
      · simp [hc, sumE, es, List.getElem?_eq_getElem hlen, getElem!_pos rw.phi.val i.val hlen]
    by_cases hset : b = 1#u64
    · obtain ⟨s, hs, hsv⟩ := Field.add_assign_spec acc (rw.phi.val[i.val]!)
      refine ⟨i', s, hi'v, ?_, ?_⟩
      · refine (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hb _).trans
          ((ite_eq_left hset).trans ?_))
        exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq rw.phi i hi') _).trans
          ((Keccak256Proofs.bind_of_eq hs _).trans rfl)
      · rw [hstep true (hbv.1 hset), hsv, hinv]
        rfl
    · refine ⟨i', acc, hi'v, ?_, ?_⟩
      · exact (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hb _).trans
          (ite_eq_right hset))
      · rw [hstep false (by simpa using fun h ↦ hset (hbv.2 h)), hinv]
        rfl

/-! ## `transpose_s_hat` -/

/-- **The transpose so far**, after the slices below `i` and the coordinates below `w` of slice
`i`: bit `k` of word `w'` is coordinate `w'` of slice `k` where that was reached. -/
def Reached (v : Array F192 64#usize) (u : Array F64 192#usize) (i w : ℕ) : Prop :=
  ∀ k w', k < 64 → w' < 192 → (u.val[w']!).val.testBit k =
    (decide (k < i ∨ (k = i ∧ w' < w)) && bitOf (v.val[k]!) w')

/-- **`transpose_s_hat`'s inner loop**: the coordinates of slice `i`. -/
theorem transpose_row (v : Array F192 64#usize) (u : Array F64 192#usize) (i : Std.Usize)
    (hi : i.val < 64) (hu : Reached v u i.val 0) :
    ∃ u', ring_switch.transpose_s_hat_loop0_loop0 { start := 0#usize, «end» := 192#usize } v u i =
        ok u' ∧ Reached v u' (i.val + 1) 0 := by
  unfold ring_switch.transpose_s_hat_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ 192#usize (fun w acc ↦ Reached v acc i.val w) _ ?_ ?_
    0#usize u (by scalar_tac) hu
  · rintro w acc hw hinv
    refine ⟨acc, ?_, fun k w' hk hw' ↦ ?_⟩
    · simp only [ring_switch.transpose_s_hat_loop0_loop0.body,
        Keccak256Proofs.range_next_ge w 192#usize hw.ge, Aeneas.Std.bind_ok]
      rfl
    · rw [hinv k w' hk hw', hw]
      congr 2
      have : (192#usize : Std.Usize).val = 192 := rfl
      simp only [eq_iff_iff]
      omega
  · rintro w acc hw hinv
    have hw' : w.val < 192 := hw
    obtain ⟨w1, hw1v, hnext⟩ := Keccak256Proofs.range_next_lt w 192#usize hw
    obtain ⟨b, hb, hbv⟩ := bit_spec (v.val[i.val]!) w hw'
    have hidx := Keccak256Proofs.array_index_eq v i hi
    by_cases hset : b = 1#u64
    · obtain ⟨m, hm, hmv⟩ := VerifierProofs.Whir.u64_shl_one i hi
      obtain ⟨a, ha, hav⟩ := Keccak256Proofs.Hasher.array_update acc w (acc.val[w.val]! ||| m) hw'
      have hal : w.val < acc.val.length := by
        have : acc.val.length = 192 := acc.property
        omega
      refine ⟨w1, a, hw1v, ?_, fun k w' hk hw'' ↦ ?_⟩
      · refine (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hidx _).trans
          ((Keccak256Proofs.bind_of_eq hb _).trans ((ite_eq_left hset).trans ?_)))
        refine (Keccak256Proofs.bind_of_eq hm _).trans
          ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq acc w hw') _).trans ?_)
        exact (Keccak256Proofs.bind_of_eq (v := acc.val[w.val]! ||| m) rfl _).trans
          ((Keccak256Proofs.bind_of_eq ha _).trans rfl)
      · rw [hav, hw1v]
        by_cases hww : w' = w.val
        · subst hww
          rw [getElem!_pos _ _ (by rw [List.length_set]; exact hal), List.getElem_set_self,
            UScalar.val_or, Nat.testBit_or, hmv, Nat.testBit_two_pow,
            hinv k w.val hk hw']
          by_cases hki : k = i.val
          · subst hki
            rw [hbv.1 hset]
            simp
          · have h1 : ¬ i.val = k := fun h ↦ hki h.symm
            simp [hki, h1]
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun h ↦ hww h.symm),
            ← List.getElem!_eq_getElem?_getD, hinv k w' hk hw'']
          congr 2
          simp only [eq_iff_iff]
          omega
    · refine ⟨w1, acc, hw1v, ?_, fun k w' hk hw'' ↦ ?_⟩
      · exact (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hidx _).trans
          ((Keccak256Proofs.bind_of_eq hb _).trans (ite_eq_right hset)))
      · have hclear : bitOf (v.val[i.val]!) w.val = false := by
          simpa using fun h ↦ hset (hbv.2 h)
        rw [hinv k w' hk hw'', hw1v]
        by_cases hkw : k = i.val ∧ w' = w.val
        · obtain ⟨rfl, rfl⟩ := hkw
          rw [hclear, Bool.and_false, Bool.and_false]
        · congr 2
          simp only [eq_iff_iff]
          omega

/-- **`transpose_s_hat` transposes the bits**: bit `k` of word `w` is coordinate `w` of slice
`k`. -/
theorem transpose_eq (v : Array F192 64#usize) :
    ∃ u, ring_switch.transpose_s_hat v = ok u ∧ Reached v u 64 0 := by
  have h192 : ring_switch.DEGREE_E = 192#usize := by unfold ring_switch.DEGREE_E; rfl
  have hzero : stable_primitives.field.gf2_64.F64.ZERO = 0#u64 := by
    unfold stable_primitives.field.gf2_64.F64.ZERO
    rfl
  obtain ⟨u0, hu0, hu0v⟩ := Keccak256Proofs.array_repeat 192#usize
    stable_primitives.field.gf2_64.F64.Insts.CoreCloneClone (fun _ ↦ rfl) (0#u64 : F64)
  unfold ring_switch.transpose_s_hat ring_switch.transpose_s_hat_loop0
  rw [hzero]
  refine (VerifierProofs.Library.bind_exists (v := (0#u64 : F64)) rfl ?_)
  refine VerifierProofs.Library.bind_exists hu0 ?_
  refine VerifierProofs.Loops.range_loop _ 64#usize (fun i acc ↦ Reached v acc i 0) _ ?_ ?_
    0#usize u0 (by scalar_tac) (fun k w' hk hw' ↦ ?_)
  · rintro i acc hi hinv
    refine ⟨acc, ?_, by rw [← show i.val = 64 from hi]; exact hinv⟩
    simp only [ring_switch.transpose_s_hat_loop0.body,
      Keccak256Proofs.range_next_ge i 64#usize hi.ge, Aeneas.Std.bind_ok]
    rfl
  · rintro i acc hi hinv
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i 64#usize hi
    obtain ⟨u', hu', hu'v⟩ := transpose_row v acc i hi hinv
    refine ⟨i', u', hi'v, ?_, by rw [hi'v]; exact hu'v⟩
    simp only [ring_switch.transpose_s_hat_loop0.body, h192]
    exact (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hu' _).trans rfl)
  · have hl : w' < (List.replicate (192#usize : Std.Usize).val (0#u64 : F64)).length := by
      rw [List.length_replicate]
      exact hw'
    rw [hu0v, getElem!_pos (List.replicate _ _) w' hl, List.getElem_replicate]
    show (0 : ℕ).testBit k = (decide (k < 0 ∨ (k = 0 ∧ w' < 0)) && _)
    rw [Nat.zero_testBit, decide_eq_false (by omega), Bool.false_and]

end PcsProofs.RingSwitch
