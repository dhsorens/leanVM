import PcsProofs.Basis.Factors

/-!
# A table of factors, split at a bit

The table of a list of factors is the product of the table of its first `k` and the table of
the rest: the low `k` bits of an index pick the first, the bits above pick the second. With it,
the table of a claim's factors (`pointFactors`) is the equality table of its point on its block
of the stack, and zero elsewhere.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- An index past a table's end reads zero. -/
theorem tableL_getD_none (fs : List (E × E)) (x : ℕ) (h : 2 ^ fs.length ≤ x) :
    (tableL fs).getD x 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [tableL_length]; exact h)]
  rfl

/-- **The table of two lists of factors, one after the other**: the low bits pick an entry of
the first's, the bits above an entry of the second's. -/
theorem tableL_append_getD (fs gs : List (E × E)) (x h : ℕ) (hx : x < 2 ^ fs.length) :
    (tableL (fs ++ gs)).getD (2 ^ fs.length * h + x) 0 =
      (tableL fs).getD x 0 * (tableL gs).getD h 0 := by
  by_cases hh : h < 2 ^ gs.length
  · have hlt : 2 ^ fs.length * h + x < 2 ^ (fs ++ gs).length := by
      rw [List.length_append, pow_add]
      calc 2 ^ fs.length * h + x < 2 ^ fs.length * h + 2 ^ fs.length := by omega
        _ = 2 ^ fs.length * (h + 1) := by ring
        _ ≤ 2 ^ fs.length * 2 ^ gs.length := Nat.mul_le_mul_left _ hh
    rw [tableL_getD _ _ hlt, tableL_getD _ _ hx, tableL_getD _ _ hh, List.length_append,
      List.range_add, List.map_append, List.prod_append, List.map_map]
    refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i hi ↦ ?_))
      (congrArg List.prod (List.map_congr_left fun i _ ↦ ?_))
    · have hi' : i < fs.length := List.mem_range.1 hi
      rw [List.getD_append _ _ _ _ hi', Nat.testBit_two_pow_mul_add _ hx, ite_eq_left hi']
    · show facAt ((fs ++ gs).getD (fs.length + i) (0, 0))
        ((2 ^ fs.length * h + x).testBit (fs.length + i)) = _
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        Nat.testBit_two_pow_mul_add _ hx, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · have hge : 2 ^ gs.length ≤ h := Nat.le_of_not_lt hh
    rw [tableL_getD_none gs h hge, mul_zero]
    refine tableL_getD_none _ _ ?_
    rw [List.length_append, pow_add]
    exact le_trans (Nat.mul_le_mul_left _ hge) (Nat.le_add_right _ _)

/-- **A table split at bit `k`.** -/
theorem tableL_split (fs : List (E × E)) (k x h : ℕ) (hk : k ≤ fs.length) (hx : x < 2 ^ k) :
    (tableL fs).getD (2 ^ k * h + x) 0 =
      (tableL (fs.take k)).getD x 0 * (tableL (fs.drop k)).getD h 0 := by
  have hl : (fs.take k).length = k := by rw [List.length_take]; omega
  have := tableL_append_getD (fs.take k) (fs.drop k) x h (by rw [hl]; exact hx)
  rwa [List.take_append_drop, hl] at this

/-- The equality table is the table of the point's factors. -/
theorem eqTable_eq (p : List E) : eqTable p = (tableL (p.map fun r ↦ (1 + r, r))).toArray := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    rw [Multilinear.eqTable_snoc, ih, List.map_append, List.map_singleton, tableL_snoc]
    simp

/-- An entry of the equality table, as an entry of the table of the point's factors. -/
theorem eqTable_getD (p : List E) (x : ℕ) :
    (eqTable p).getD x 0 = (tableL (p.map fun r ↦ (1 + r, r))).getD x 0 := by
  rw [eqTable_eq]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The factor of a bit that must agree with a bit of `o`. -/
def bitFactor (o i : ℕ) : E × E := if o.testBit i then (0, 1) else (1, 0)

/-- **The table of the factors that fix `n` bits** is one at the index with those bits, and
zero at the others. -/
theorem tableL_bits (o : ℕ) : ∀ n h, h < 2 ^ n →
    (tableL ((List.range n).map (bitFactor o))).getD h 0 = if h = o % 2 ^ n then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro h hh
    obtain rfl : h = 0 := by simpa using hh
    simp [tableL, Nat.mod_one]
  | succ n ih =>
    intro h hh
    have hlen : ((List.range n).map (bitFactor o)).length = n := by simp
    rw [List.range_succ, List.map_append, List.map_singleton, tableL_snoc,
      double_getD _ _ _ n h (by rw [tableL_length, hlen]) (by rw [pow_succ] at hh; omega),
      ih _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    have hb : ∀ y : ℕ, y % 2 ^ (n + 1) = y % 2 ^ n + 2 ^ n * (y / 2 ^ n % 2) :=
      fun y ↦ Nat.mod_pow_succ
    have hhm : h % 2 ^ (n + 1) = h := Nat.mod_eq_of_lt hh
    have hbit : ∀ y : ℕ, y.testBit n = decide (y / 2 ^ n % 2 = 1) :=
      fun y ↦ Nat.testBit_eq_decide_div_mod_eq
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hlo : ∀ y : ℕ, y % 2 ^ n < 2 ^ n := fun y ↦ Nat.mod_lt _ hpos
    have h2 : ∀ y : ℕ, y / 2 ^ n % 2 = 0 ∨ y / 2 ^ n % 2 = 1 := fun y ↦ by omega
    have hh' : h = h % 2 ^ n + 2 ^ n * (h / 2 ^ n % 2) := ((hb h).symm.trans hhm).symm
    have key : (h = o % 2 ^ (n + 1)) ↔
        (h % 2 ^ n = o % 2 ^ n ∧ h / 2 ^ n % 2 = o / 2 ^ n % 2) := by
      constructor
      · intro heq
        rw [hb o, hh'] at heq
        have h1 := hlo h
        have h3 := hlo o
        rcases h2 h with ha | ha <;> rcases h2 o with hc | hc <;> rw [ha, hc] at heq ⊢ <;>
          simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at heq <;>
          constructor <;> omega
      · rintro ⟨ha, hc⟩
        rw [hh', hb o, ha, hc]
    simp only [bitFactor, facAt, hbit h, hbit o]
    rcases h2 h with ha | ha <;> rcases h2 o with hc | hc <;>
      by_cases hm : h % 2 ^ n = o % 2 ^ n <;> simp [key, ha, hc, hm]

/-- A claim's factors: its point's, then the bits of its offset above the point. -/
theorem pointFactors_eq (point : List E) (offset bits : ℕ) (hv : point.length ≤ bits) :
    pointFactors point offset bits = (point.map fun r ↦ (1 + r, r)) ++
      (List.range (bits - point.length)).map (bitFactor (offset / 2 ^ point.length)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [pointFactors, List.range_add, List.map_append, Nat.add_sub_cancel_left, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ (List.map_congr_left fun i _ ↦ ?_)
  · refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi : i < point.length := by simpa using h2
    simp [pointFactor, hi]
  · show pointFactor point offset (point.length + i) = _
    rw [pointFactor, ite_eq_right (by omega), bitFactor, Nat.testBit_div_two_pow, Nat.add_comm]

/-- **The table of a claim's factors is the equality table of its point on its block of the
stack**, the `2^v` positions from `q·2^v`, and zero elsewhere. -/
theorem pointTable_getD (point : List E) (μ q y : ℕ) (hv : point.length ≤ μ)
    (hq : q < 2 ^ (μ - point.length)) (hy : y < 2 ^ μ) :
    (tableL (pointFactors point (q * 2 ^ point.length) μ)).getD y 0 =
      if q * 2 ^ point.length ≤ y ∧ y < q * 2 ^ point.length + 2 ^ point.length then
        (eqTable point).getD (y - q * 2 ^ point.length) 0 else 0 := by
  have hpos : 0 < 2 ^ point.length := Nat.two_pow_pos _
  have hlen : (point.map fun r ↦ ((1 : E) + r, r)).length = point.length := by simp
  have hdm := Nat.div_add_mod y (2 ^ point.length)
  have hmod := Nat.mod_lt y hpos
  have hh : y / 2 ^ point.length < 2 ^ (μ - point.length) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hv]
    exact hy
  have hsplit := tableL_append_getD (point.map fun r ↦ ((1 : E) + r, r))
    ((List.range (μ - point.length)).map (bitFactor q)) (y % 2 ^ point.length)
    (y / 2 ^ point.length) (by rw [hlen]; exact hmod)
  rw [hlen, hdm] at hsplit
  rw [pointFactors_eq _ _ _ hv, Nat.mul_div_cancel _ hpos, hsplit, tableL_bits _ _ _ hh,
    Nat.mod_eq_of_lt hq, ← eqTable_getD]
  by_cases hblock : y / 2 ^ point.length = q
  · have hy' : y = q * 2 ^ point.length + y % 2 ^ point.length := by
      rw [← hblock, Nat.mul_comm]
      exact hdm.symm
    rw [ite_eq_left hblock, mul_one, ite_eq_left ⟨by omega, by omega⟩]
    congr 1
    omega
  · rw [ite_eq_right hblock, mul_zero]
    refine (ite_eq_right ?_).symm
    rintro ⟨h1, h2⟩
    refine hblock (Nat.div_eq_of_lt_le ?_ ?_)
    · exact h1
    · rw [Nat.add_mul, Nat.one_mul]
      exact h2

end PcsProofs.Basis
