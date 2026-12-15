import VerifierProofs.Defs
import Statement.Verifier.Keccak

/-!
# Lists and sums the transpose's proof goes through

The statement's `keccakLinearTranspose` entry by entry: an array filled by a double loop of
writes, a `flatMap` of `map`s as one `map`, and a column's sum taken position by position.
-/

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

namespace VerifierProofs.KeccakGkr.Transpose

/-- Rows of `m` items, one after the other, are one list indexed by `m * row + item`. -/
theorem flatMap_range_map {α : Type} (f : ℕ → ℕ → α) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    ((List.range n).flatMap fun a ↦ (List.range m).map (f a)) =
      (List.range (n * m)).map fun j ↦ f (j / m) (j % m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
      List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb ↦ ?_
    have hb' : b < m := by simpa using hb
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb', Nat.zero_add]

/-- A run of writes from position `b`: the positions before it keep their entries and the
run's hold what was written. -/
theorem fold_set_run {α : Type} (b : ℕ) (f : ℕ → α) (k : ℕ) (a : Array α) (h : b + k ≤ a.size) :
    ((List.range k).foldl (fun g z ↦ g.setIfInBounds (b + z) (f z)) a).size = a.size ∧
      (∀ i < b, ((List.range k).foldl (fun g z ↦ g.setIfInBounds (b + z) (f z)) a)[i]? = a[i]?) ∧
      ∀ z < k, ((List.range k).foldl (fun g z ↦ g.setIfInBounds (b + z) (f z)) a)[b + z]? =
        some (f z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hsize, hlow, hrun⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simpa using hsize, fun i hi ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Array.getElem?_setIfInBounds_ne (by omega)]
      exact hlow i hi
    · by_cases hzk : z = k
      · subst hzk
        rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]
        exact hrun z (by omega)

/-- Rows of `m` writes, one row after the other: entry `m * row + item` holds what was written. -/
theorem fold_set_rows {α : Type} (m : ℕ) (f : ℕ → ℕ → α) (n : ℕ) (a : Array α)
    (h : m * n ≤ a.size) :
    ((List.range n).foldl (fun g l ↦ (List.range m).foldl
        (fun g z ↦ g.setIfInBounds (m * l + z) (f l z)) g) a).size = a.size ∧
      ∀ l < n, ∀ z < m, ((List.range n).foldl (fun g l ↦ (List.range m).foldl
        (fun g z ↦ g.setIfInBounds (m * l + z) (f l z)) g) a)[m * l + z]? = some (f l z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hsize, hrows⟩ := ih (by rw [Nat.mul_succ] at h; omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsize', hlow, hrun⟩ := fold_set_run (m * n) (f n) m _
      (by rw [hsize]; rw [Nat.mul_succ] at h; exact h)
    refine ⟨hsize'.trans hsize, fun l hl z hz ↦ ?_⟩
    by_cases hln : l = n
    · subst hln
      exact hrun z hz
    · have : m * l + z < m * n := by
        have := Nat.mul_le_mul_left m (show l + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this
        omega
      rw [hlow _ this]
      exact hrows l (by omega) z hz

/-! ## A column's sum -/

/-- What the positions below `j` in column `c` (a pair of a sheet and a slice) add up to, taken
in order. -/
def colSum (G : ℕ → E) (c : ℕ) : ℕ → E
  | 0 => 0
  | j + 1 => if 64 * (j / 64 % 5) + j % 64 = c then colSum G c j + G j else colSum G c j

theorem colSum_skip (G : ℕ → E) (c a b : ℕ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → 64 * (i / 64 % 5) + i % 64 ≠ c) : colSum G c b = colSum G c a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [colSum, ite_eq_right (h b hb (by omega))]
    exact ih fun i hi hlt ↦ h i hi (by omega)

/-- A stretch of positions with one in the column adds that position's value. -/
theorem colSum_hit (G : ℕ → E) (c a b p : ℕ) (hap : a ≤ p) (hpb : p < b)
    (hp : 64 * (p / 64 % 5) + p % 64 = c)
    (h : ∀ i, a ≤ i → i < b → i ≠ p → 64 * (i / 64 % 5) + i % 64 ≠ c) :
    colSum G c b = colSum G c a + G p := by
  rw [colSum_skip G c (p + 1) b (by omega) fun i hi hlt ↦ h i (by omega) hlt (by omega), colSum,
    ite_eq_left hp, colSum_skip G c a p hap fun i hi hlt ↦ h i hi (by omega) (by omega)]

theorem colSum_congr (G G' : ℕ → E) (c n : ℕ) (h : ∀ i < n, G i = G' i) :
    colSum G c n = colSum G' c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [colSum, colSum, ih fun i hi ↦ h i (by omega), h n (by omega)]

/-- A column's sum over the whole state: its five rows, as the statement adds them. -/
theorem colSum_total (G : ℕ → E) (c : ℕ) (hc : c < 320) :
    colSum G c 1600 = sumE ((List.range 5).map fun y ↦ G (64 * (c / 64 + 5 * y) + c % 64)) := by
  have hrow : ∀ y a b, a = 320 * y → b = 320 * (y + 1) →
      colSum G c b = colSum G c a + G (64 * (c / 64 + 5 * y) + c % 64) := by
    rintro y a b rfl rfl
    exact colSum_hit G c _ _ _ (by omega) (by omega) (by omega) (by omega)
  have h5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [h5]
  simp only [sumE, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [hrow 4 1280 1600 rfl rfl, hrow 3 960 1280 rfl rfl, hrow 2 640 960 rfl rfl,
    hrow 1 320 640 rfl rfl, hrow 0 0 320 rfl rfl]
  rfl

/-! ## The statement, entry by entry -/

/-- Where position `i` of theta's output reads the weights: rho and pi, undone. -/
def src (i : ℕ) : ℕ := 64 * keccakPi (i / 64) + (i % 64 + keccakRho.getD (i / 64) 0) % 64

theorem src_lt (i : ℕ) (hi : i < 1600) : src i < 1600 := by
  unfold src keccakPi
  omega

/-- The statement's result from its `g`, given entry by entry: position `j` holds its own
weight and the sums of the two columns theta reads. -/
theorem transpose_of_entries (g : Array E) (G : ℕ → E) (hg : ∀ i < 1600, g.getD i 0 = G i) :
    ((List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
      g.getD (64 * lane + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 1) % 5) + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0) =
      (List.range 1600).map fun j ↦ G j + colSum G (64 * ((j / 64 % 5 + 1) % 5) + j % 64) 1600 +
        colSum G (64 * ((j / 64 % 5 + 4) % 5) + (j % 64 + 1) % 64) 1600 := by
  have hcol : ∀ c < 320, ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
      sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray.getD c 0 =
      colSum G c 1600 := by
    intro c hc
    rw [flatMap_range_map _ 64 (by omega) 5, colSum_total G c hc]
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range (show c < 5 * 64 by omega), Option.map_some, Option.getD_some]
    congr 1
    refine List.map_congr_left fun y hy ↦ hg _ ?_
    have : y < 5 := by simpa using hy
    omega
  rw [flatMap_range_map _ 64 (by omega) 25]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < 1600 := by simpa using hj
  rw [show 64 * (j / 64) + j % 64 = j by omega, hg j hj', hcol _ (by omega), hcol _ (by omega)]

/-- The statement's `keccakLinearTranspose`, position by position. -/
theorem keccakLinearTranspose_eq (w : List E) :
    keccakLinearTranspose w = (List.range 1600).map fun j ↦
      w.getD (src j) 0 + colSum (fun i ↦ w.getD (src i) 0)
          (64 * ((j / 64 % 5 + 1) % 5) + j % 64) 1600 +
        colSum (fun i ↦ w.getD (src i) 0) (64 * ((j / 64 % 5 + 4) % 5) + (j % 64 + 1) % 64) 1600 := by
  unfold keccakLinearTranspose
  refine transpose_of_entries _ (fun i ↦ w.getD (src i) 0) fun i hi ↦ ?_
  obtain ⟨-, hrows⟩ := fold_set_rows 64
    (fun lane z ↦ w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0) 25
    (Array.replicate keccakBits 0) (by simp [keccakBits])
  have := hrows (i / 64) (by omega) (i % 64) (by omega)
  rw [show 64 * (i / 64) + i % 64 = i by omega] at this
  rw [Array.getD_eq_getD_getElem?, this]
  simp [src]

end VerifierProofs.KeccakGkr.Transpose
