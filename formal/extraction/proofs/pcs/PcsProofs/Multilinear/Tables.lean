import PcsProofs.Defs
import VerifierProofs.Multilinear

/-!
# The statement's tables, entry by entry

`eqTable` and `mleA` (`formal/Statement/Prover/Mle.lean`) are folds over the point. The Rust
writes the equality table in place and evaluates a multilinear as a sum of rows against two
smaller equality tables, so this file gives the two as their entries: `eqTable` of a point with
one more coordinate (`eqTable_snoc_getD`), `eqTable` of two points joined as the products of
their tables (`eqTable_append_getD`), and `mleA` as the sum of the table against the equality
table (`mleA_eq_sum`), which a sum of rows regroups (`mleK_rows`).

An entry is read with `getD _ 0` throughout: past its end a table is zero, which is what the
equations here need there.
-/

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## `eqTable` -/

/-- `eqTable` of a point with one more coordinate, the last. -/
theorem eqTable_snoc (p : List E) (r : E) :
    eqTable (p ++ [r]) = (eqTable p).map (· * (1 + r)) ++ (eqTable p).map (· * r) := by
  simp [eqTable, List.foldl_append]

/-- `eqTable` of `n` coordinates has `2^n` entries. -/
theorem eqTable_size (p : List E) : (eqTable p).size = 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    rw [eqTable_snoc, Array.size_append, Array.size_map, Array.size_map, ih, List.length_append,
      List.length_singleton, pow_succ]
    omega

/-- An entry of `eqTable` of a point with one more coordinate: the low half is the table times
`1 + r`, the high half the table times `r`. -/
theorem eqTable_snoc_getD (p : List E) (r : E) (j : ℕ) :
    (eqTable (p ++ [r])).getD j 0 =
      if j < 2 ^ p.length then (eqTable p).getD j 0 * (1 + r)
      else (eqTable p).getD (j - 2 ^ p.length) 0 * r := by
  have hs := eqTable_size p
  rw [eqTable_snoc]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_map, hs,
    Array.getElem?_map]
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (by omega)]
    rfl
  · by_cases h : j - 2 ^ p.length < (eqTable p).size
    · rw [Array.getElem?_eq_getElem h]
      rfl
    · rw [Array.getElem?_eq_none (by omega)]
      exact (zero_mul r).symm

/-- **`eqTable` of two points joined is the product of their tables**: entry `i` is the entry
`i / 2^|lo|` of the high point's times the entry `i mod 2^|lo|` of the low point's. -/
theorem eqTable_append_getD (lo : List E) : ∀ (hi : List E) (i : ℕ),
    (eqTable (lo ++ hi)).getD i 0 =
      (eqTable hi).getD (i / 2 ^ lo.length) 0 * (eqTable lo).getD (i % 2 ^ lo.length) 0 := by
  intro hi
  induction hi using List.reverseRecOn with
  | nil =>
    intro i
    have hpos : 0 < 2 ^ lo.length := Nat.two_pow_pos _
    rw [List.append_nil]
    by_cases h : i < 2 ^ lo.length
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      exact (one_mul _).symm
    · have h1 : 1 ≤ i / 2 ^ lo.length := (Nat.one_le_div_iff hpos).2 (by omega)
      have hl : (eqTable lo).getD i 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [eqTable_size]; omega)]
        rfl
      have hr : (eqTable []).getD (i / 2 ^ lo.length) 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by
          show 1 ≤ _
          exact h1)]
        rfl
      rw [hl, hr]
      exact (zero_mul _).symm
  | append_singleton hi r ih =>
    intro i
    have hpos : 0 < 2 ^ lo.length := Nat.two_pow_pos _
    rw [← List.append_assoc, eqTable_snoc_getD, eqTable_snoc_getD, List.length_append, pow_add]
    by_cases h : i < 2 ^ lo.length * 2 ^ hi.length
    · have hq : i / 2 ^ lo.length < 2 ^ hi.length := (Nat.div_lt_iff_lt_mul hpos).2 (by
        rw [Nat.mul_comm]
        exact h)
      simp only [h, hq, ↓reduceIte, ih]
      ring
    · have hq : ¬ i / 2 ^ lo.length < 2 ^ hi.length := fun hq ↦ h (by
        rw [Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul hpos).1 hq)
      simp only [h, hq, ↓reduceIte, ih]
      rw [Nat.sub_mul_div_of_le _ _ _ (Nat.le_of_not_lt h), Nat.sub_mul_mod (Nat.le_of_not_lt h)]
      ring

/-! ## Sums over a range -/

/-- A sum over `2m` indices, by pairs. -/
theorem sum_range_pairs (m : ℕ) (f : ℕ → E) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- A sum over `R·L` indices, by rows of `L`. -/
theorem sum_range_rows (R L : ℕ) (f : ℕ → E) :
    ∑ i ∈ Finset.range (R * L), f i =
      ∑ h ∈ Finset.range R, ∑ l ∈ Finset.range L, f (h * L + l) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- A left fold that adds `f i` for `i < n` is the sum. -/
theorem foldl_range_add (n : ℕ) (f : ℕ → E) (e : E) :
    (List.range n).foldl (fun acc i ↦ acc + f i) e = e + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

/-- `sumE` of a list is the sum of its entries. -/
theorem sumE_eq_sum (l : List E) : sumE l = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hsnoc : sumE (l ++ [x]) = sumE l + x := by simp [sumE, List.foldl_append]
    rw [hsnoc, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
    · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl

/-! ## `mleA` -/

/-- An entry of `foldPairsA`. -/
theorem foldPairsA_getD (r : E) (t : Array E) (i : ℕ) (h : i < t.size / 2) :
    (foldPairsA r t).getD i 0 = t.getD (2 * i) 0 * (1 + r) + t.getD (2 * i + 1) 0 * r := by
  have h0 : 2 * i < t.size := by omega
  have h1 : 2 * i + 1 < t.size := by omega
  simp [foldPairsA, Array.getD_eq_getD_getElem?, h, h0, h1]

/-- `foldPairsA` halves a table. -/
theorem foldPairsA_size (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

/-- **`mleA` is the sum of the table against the equality table**, on a table of at least
`2^n` entries for a point of `n` coordinates. -/
theorem mleA_eq_sum (p : List E) : ∀ (t : Array E), 2 ^ p.length ≤ t.size →
    mleA t p = ∑ i ∈ Finset.range (2 ^ p.length), t.getD i 0 * (eqTable p).getD i 0 := by
  induction p with
  | nil =>
    intro t _
    rw [List.length_nil, pow_zero, Finset.sum_range_one]
    exact (mul_one _).symm
  | cons r p ih =>
    intro t ht
    rw [List.length_cons, pow_succ] at ht
    have hfold : mleA t (r :: p) = mleA (foldPairsA r t) p := rfl
    rw [hfold, ih _ (by rw [foldPairsA_size]; omega), List.length_cons, pow_succ, Nat.mul_comm,
      sum_range_pairs]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ p.length := Finset.mem_range.1 hi
    have e0 : (eqTable (r :: p)).getD (2 * i) 0 = (eqTable p).getD i 0 * (1 + r) := by
      have := eqTable_append_getD [r] p (2 * i)
      rw [List.singleton_append, List.length_singleton, pow_one,
        Nat.mul_div_cancel_left _ (by omega),
        Nat.mul_mod_right] at this
      rw [this]
      congr 1
      simp [eqTable]
    have e1 : (eqTable (r :: p)).getD (2 * i + 1) 0 = (eqTable p).getD i 0 * r := by
      have := eqTable_append_getD [r] p (2 * i + 1)
      rw [List.singleton_append, List.length_singleton, pow_one,
        show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega] at this
      rw [this]
      congr 1
      simp [eqTable]
    rw [foldPairsA_getD r t i (by omega), e0, e1]
    ring

/-- An entry of the padded table: the table's, zero past its end. -/
theorem padK_getD (n : ℕ) (l : List F64) (i : ℕ) (h : i < n) :
    ((padK n l).map ofK).getD i 0 = ofK ((ks l).getD i 0) := by
  simp [padK, tableK, Array.getD_eq_getD_getElem?, h]

/-- `ofK` of zero is zero. -/
theorem ofK_zero : ofK 0 = 0 := rfl

/-- **`mleK` of a padded table, by rows**: with the point split into a low and a high part, the
rows of `2^|lo|` words each against the low part's equality table, and the row sums against the
high part's, over any count `R` of rows that covers the table. -/
theorem mleK_rows (tab : List F64) (lo hi : List E) (R : ℕ) (hR : R ≤ 2 ^ hi.length)
    (hlen : tab.length ≤ R * 2 ^ lo.length) :
    mleK (padK (2 ^ (lo ++ hi).length) tab) (lo ++ hi) =
      ∑ h ∈ Finset.range R, (eqTable hi).getD h 0 *
        ∑ l ∈ Finset.range (2 ^ lo.length),
          (eqTable lo).getD l 0 * ofK ((ks tab).getD (h * 2 ^ lo.length + l) 0) := by
  have hpos : 0 < 2 ^ lo.length := Nat.two_pow_pos _
  rw [mleK, mleA_eq_sum _ _ (by simp [padK]), List.length_append, pow_add, Nat.mul_comm,
    sum_range_rows]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ hi.length = R + d := ⟨2 ^ hi.length - R, by omega⟩
  rw [hd]
  have hrow : ∀ h, h < R + d → ∑ l ∈ Finset.range (2 ^ lo.length),
      ((padK ((R + d) * 2 ^ lo.length) tab).map ofK).getD (h * 2 ^ lo.length + l) 0 *
        (eqTable (lo ++ hi)).getD (h * 2 ^ lo.length + l) 0 =
      (eqTable hi).getD h 0 * ∑ l ∈ Finset.range (2 ^ lo.length),
        (eqTable lo).getD l 0 * ofK ((ks tab).getD (h * 2 ^ lo.length + l) 0) := by
    intro h hh
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l < 2 ^ lo.length := Finset.mem_range.1 hl
    have hin : h * 2 ^ lo.length + l < (R + d) * 2 ^ lo.length := by
      have := Nat.mul_le_mul_right (2 ^ lo.length) (show h + 1 ≤ R + d from hh)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [padK_getD _ _ _ hin, eqTable_append_getD, Nat.mul_comm h, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hl', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hl']
    ring
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun h hh ↦ hrow h (by
    have := Finset.mem_range.1 hh
    omega)]
  rw [Finset.sum_eq_zero (s := Finset.range d) fun k hk ↦ ?_, add_zero]
  have hk' : k < d := Finset.mem_range.1 hk
  rw [hrow _ (by omega), Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
  have hout : (ks tab).getD ((R + k) * 2 ^ lo.length + l) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      have := Nat.mul_le_mul_right (2 ^ lo.length) (show R ≤ R + k by omega)
      simp only [ks, List.length_map]
      exact le_trans hlen (le_trans this (Nat.le_add_right _ _)))]
    rfl
  rw [hout, ofK_zero, mul_zero]

end PcsProofs.Multilinear
