import PcsProofs.Basis.FinishPoints
import PcsProofs.Basis.RingSum

/-!
# `Projection::finish`, the ring claims

`finish` reduces a ring's 64 sums, transposes their bits, and writes the 192 words as the ring's
entries of the row: entry `w` is the blocks against coordinate `w` of the ring claim's weight.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The blocks `b..e` against coordinate `w` of ring claim `r`'s term. -/
def ringSum (lv : ℕ) (rg : List (List (E × E))) (Wd : ℕ → Array F64 64#usize) (b e r w : ℕ) : E :=
  ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64, ofK ((ks (Wd h).val).getD x 0) *
    (if coordE (claimTerm lv (rg.getD r []) (64 * h + x)) w then 1 else 0)

/-- A Rust element's coordinate is its statement's. -/
theorem bitOf_coordE (x : F192) (w : ℕ) : RingSwitch.bitOf x w = coordE (toE x) w := by
  unfold RingSwitch.bitOf coordE
  split_ifs <;> rfl

/-- A bit of a word of a block. -/
theorem ks_bit (W : Array F64 64#usize) (x i : ℕ) (hx : x < 64) :
    ((ks W.val).getD x 0).lane.toNat.testBit i = ((wordsU W)[x]!).val.testBit i := by
  have hl : x < W.val.length := by
    have : W.val.length = 64 := W.property
    omega
  rw [wordsU, getElem!_pos W.val x hl]
  simp only [ks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some]
  rfl

/-- **A ring's entry `w`**: the word whose bits are coordinate `w` of the ring's sums is the
blocks against coordinate `w` of the ring claim's term. -/
theorem ring_entry {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (Wd : ℕ → Array F64 64#usize) (b e r : ℕ)
    (hr : r < terms.rings.val.length) (sl : Array F192 64#usize)
    (hsl : ∀ i < 64, (es sl.val).getD i 0 = ∑ h ∈ Finset.Ico b e,
      (es terms.rings.val[r].e_hi.val).getD h 0 *
        foldR (es terms.rings.val[r].e_lo.val) (Wd h) i)
    (u : Array F64 192#usize)
    (hu : ∀ i w, i < 64 → w < 192 → ((u.val.map fun (x : F64) ↦ x.val).getD w 0).testBit i =
      (sl.val.map (RingSwitch.bitOf · w)).getD i false) (w : ℕ) (hw : w < 192) :
    ofK (toK (u.val[w]!)) = ringSum lv rg Wd b e r w := by
  have hR := hT.ring r hr
  have hrg : r < rg.length := by rw [← hT.rings]; exact hr
  have hmem : rg.getD r [] ∈ cl ++ rg := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrg, Option.getD_some]
    exact List.mem_append_right _ (List.getElem_mem hrg)
  have hul : w < u.val.length := by
    have : u.val.length = 192 := u.property
    omega
  have hsll : sl.val.length = 64 := sl.property
  refine ring_value w b e (toK (u.val[w]!)) (fun i ↦ (es sl.val).getD i 0)
    (fun h x ↦ (ks (Wd h).val).getD x 0) (fun h x ↦ claimTerm lv (rg.getD r []) (64 * h + x))
    (fun i hi ↦ ?_) fun i hi ↦ ?_
  · have h1 := hu i w hi hw
    have hil : i < sl.val.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hul,
      List.getElem?_eq_getElem hil, Option.map_some, Option.getD_some] at h1
    rw [getElem!_pos u.val w hul]
    simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil,
      Option.map_some, Option.getD_some]
    rw [← bitOf_coordE, ← h1]
    rfl
  · show (es sl.val).getD i 0 = _
    rw [hsl i hi]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [foldR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x < 64 := Finset.mem_range.1 hx
    show _ = if ((ks (Wd h).val).getD x 0).lane.toNat.testBit i then _ else _
    rw [ks_bit _ _ _ hx', claimTerm_block hT _ hmem h x hx', hR.e_lo, hR.e_hi]
    split_ifs
    · ring
    · exact mul_zero _

/-- **`finish` copies a lane's eight reduced sums.** -/
theorem ring_lane (slices : Array F192 64#usize) (k : Std.Usize) (hk : k.val < 8)
    (lane : Array F192 8#usize) :
    ∃ sl, stack_open.basis.Projection.finish_loop1_loop0_loop0
        { start := 0#usize, «end» := 8#usize } slices k lane = ok sl ∧
      ∀ i, (es sl.val).getD i 0 = if 8 * k.val ≤ i ∧ i < 8 * k.val + 8
        then (es lane.val).getD (i - 8 * k.val) 0 else (es slices.val).getD i 0 := by
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  unfold stack_open.basis.Projection.finish_loop1_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ 8#usize
    (fun j (acc : Array F192 64#usize) ↦ ∀ i, (es acc.val).getD i 0 =
      if 8 * k.val ≤ i ∧ i < 8 * k.val + j then (es lane.val).getD (i - 8 * k.val) 0
      else (es slices.val).getD i 0) _ ?_ ?_ 0#usize slices (by scalar_tac)
    (fun i ↦ by rw [ite_eq_right (by show ¬ (_ ∧ i < 8 * k.val + 0); omega)])
  · rintro j acc hj hinv
    refine ⟨acc, ?_, fun i ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop1_loop0_loop0.body
      rust_run [Keccak256Proofs.range_next_ge j 8#usize hj.ge]
    · rw [hinv i, hj, h8]
  · rintro j acc hj hinv
    rw [h8] at hj
    obtain ⟨j', hj'v, hnext⟩ := Keccak256Proofs.range_next_lt j 8#usize hj
    obtain ⟨f, hf, hfv⟩ := array_index' lane j (by rw [h8]; exact hj)
    obtain ⟨i0, hi0, hi0v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize k (by
      rw [h8]
      scalar_tac)
    rw [h8] at hi0v
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add i0 j (by scalar_tac)
    rw [hi0v] at hi1v
    have hal : acc.val.length = 64 := acc.property
    obtain ⟨a', ha', ha'v⟩ := array_update acc i1 f (by
      show i1.val < 64
      omega)
    refine ⟨j', a', hj'v, ?_, fun i ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop1_loop0_loop0.body
      rust_run [hnext, hf, hi0, hi1, ha']
    · rw [ha'v, es_set_getD _ _ _ _ (by omega), hinv i, hj'v, hi1v]
      have hfe : (es lane.val).getD j.val 0 = toE f := by
        simp [es, List.getD_eq_getElem?_getD, hfv]
      split_ifs <;> first
        | rfl
        | (exfalso; omega)
        | ((obtain rfl : i = 8 * k.val + j.val := (by omega));
            rw [show 8 * k.val + j.val - 8 * k.val = j.val by omega, hfe])

/-- **`finish` reduces a ring's sums**: 64 elements, the values the sums stand for. -/
theorem ring_slices (S : alloc.vec.Vec (Array stable_primitives.field.lanes.portable.Acc8
    8#usize)) (r : Std.Usize) (a : Array stable_primitives.field.lanes.portable.Acc8 8#usize)
    (ha : S.val[r.val]? = some a) (slices : Array F192 64#usize) :
    ∃ sl, stack_open.basis.Projection.finish_loop1_loop0
        { start := 0#usize, «end» := 8#usize } S r slices = ok sl ∧
      ∀ i < 64, (es sl.val).getD i 0 = sigAt S.val r.val i := by
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have hrl : r.val < S.val.length := (List.getElem?_eq_some_iff.mp ha).1
  unfold stack_open.basis.Projection.finish_loop1_loop0
  refine VerifierProofs.Loops.range_loop _ 8#usize
    (fun k (acc : Array F192 64#usize) ↦ ∀ i < 8 * k, (es acc.val).getD i 0 =
      sigAt S.val r.val i) _ ?_ ?_ 0#usize slices (by scalar_tac)
    (fun i hi ↦ absurd hi (by show ¬ i < 8 * 0; omega))
  · rintro k acc hk hinv
    refine ⟨acc, ?_, fun i hi ↦ hinv i (by rw [hk, h8]; exact hi)⟩
    unfold stack_open.basis.Projection.finish_loop1_loop0.body
    rust_run [Keccak256Proofs.range_next_ge k 8#usize hk.ge]
  · rintro k acc hk hinv
    rw [h8] at hk
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k 8#usize hk
    obtain ⟨a0, ha0, ha0v⟩ := VerifierProofs.Library.vec_index S r hrl
    rw [ha] at ha0v
    cases Option.some.inj ha0v
    obtain ⟨a1, ha1, ha1v⟩ := array_index' a k (by rw [h8]; exact hk)
    obtain ⟨fx, hfx, hfxv⟩ := acc_reduce_entries a1
    obtain ⟨sl, hsl, hslv⟩ := ring_lane acc k hk fx
    refine ⟨k', sl, hk'v, ?_, fun i hi ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop1_loop0.body
      rust_run [hnext, ha0, ha1, hfx,
        (rfl : stable_primitives.field.lanes.portable.F192x8.to_array fx = ok fx), hsl]
    · rw [hslv i]
      by_cases hik : 8 * k.val ≤ i
      · rw [ite_eq_left ⟨hik, by omega⟩, hfxv, sigAt, ha]
        have := sigE_getD a k.val (i - 8 * k.val) a1 ha1v (by omega)
        rw [show 8 * k.val + (i - 8 * k.val) = i by omega] at this
        exact this.symm
      · rw [ite_eq_right (by omega)]
        exact hinv i (by omega)

/-- **`finish` writes a ring's 192 words** as its entries of the row. -/
theorem ring_write (row : alloc.vec.Vec F192) (column : Array F64 192#usize) (first : Std.Usize)
    (hfit : first.val + 192 ≤ row.val.length) :
    ∃ row', stack_open.basis.Projection.finish_loop1_loop1
        { start := 0#usize, «end» := ring_switch.DEGREE_E } row column first = ok row' ∧
      row'.val.length = row.val.length ∧
      (∀ w < 192, (es row'.val).getD (first.val + w) 0 = ofK (toK (column.val[w]!))) ∧
      ∀ t, (t < first.val ∨ first.val + 192 ≤ t) → row'.val[t]? = row.val[t]? := by
  have h192 : (192#usize : Std.Usize).val = 192 := rfl
  rw [DEGREE_E_eq]
  unfold stack_open.basis.Projection.finish_loop1_loop1
  refine VerifierProofs.Loops.range_loop _ 192#usize
    (fun w (acc : alloc.vec.Vec F192) ↦ acc.val.length = row.val.length ∧
      (∀ w' < w, (es acc.val).getD (first.val + w') 0 = ofK (toK (column.val[w']!))) ∧
      ∀ t, (t < first.val ∨ first.val + w ≤ t) → acc.val[t]? = row.val[t]?) _ ?_ ?_
    0#usize row (by scalar_tac)
    ⟨rfl, fun w' hw' ↦ absurd hw' (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  · rintro w acc hw ⟨hlen, hdone, hrest⟩
    rw [h192] at hw
    refine ⟨acc, ?_, hlen, fun w' hw' ↦ hdone w' (by omega), fun t ht ↦ hrest t (by omega)⟩
    unfold stack_open.basis.Projection.finish_loop1_loop1.body
    rust_run [Keccak256Proofs.range_next_ge w 192#usize (by rw [h192]; omega)]
  · rintro w acc hw ⟨hlen, hdone, hrest⟩
    rw [h192] at hw
    obtain ⟨w1, hw1v, hnext⟩ := Keccak256Proofs.range_next_lt w 192#usize hw
    obtain ⟨f, hf, hfv⟩ := array_index' column w (by rw [h192]; exact hw)
    have hrmax : row.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_add first w (by omega)
    obtain ⟨x0, back, hidx, -, hback⟩ := VerifierProofs.Library.vec_index_mut acc i (by
      show i.val < acc.val.length
      omega)
    have hcw : column.val[w.val]! = f := by
      rw [getElem!_pos column.val w.val (List.getElem?_eq_some_iff.mp hfv).1]
      exact (List.getElem?_eq_some_iff.mp hfv).2
    refine ⟨w1, back ⟨f, 0#u64, 0#u64⟩, hw1v, ?_, ?_, fun w' hw' ↦ ?_, fun t ht ↦ ?_⟩
    · unfold stack_open.basis.Projection.finish_loop1_loop1.body
      rust_run [hnext, hf, (rfl : stable_primitives.field.gf2_64x3.F192.Insts.CoreConvertFromF64.from
        f = ok ⟨f, 0#u64, 0#u64⟩), hi, hidx]
    · rw [hback, List.length_set, hlen]
    · rw [hback, es_set_getD _ _ _ _ (by omega), hiv]
      by_cases hww : w' = w.val
      · rw [ite_eq_left (by omega), hww, hcw]
        rfl
      · rw [ite_eq_right (by omega)]
        exact hdone w' (by omega)
    · rw [hback, List.getElem?_set_ne (by omega)]
      exact hrest t (by omega)

end PcsProofs.Basis
