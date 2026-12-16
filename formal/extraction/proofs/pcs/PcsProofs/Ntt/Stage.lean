import PcsProofs.Reps

/-!
# The statement's transform, position by position

The statement's `ntt` maps whole arrays, a stage at a time. The Rust runs a stage on part of a
buffer (a block, after the layers the pool's tasks share), so its proofs read a stage as a map on
functions of the position: `stagePt i f p` is what stage `i` leaves at `p`, from `f` at the two
positions of `p`'s pair. A stage reads only inside `p`'s block of `2^(i+1)` positions, which is
why a block can run its stages alone.

* `stagesDown top g` is the stages `top - 1, …, top - g` in that order, and `ntt_getD` reads the
  statement's transform as `stagesDown κ κ` of the repeated message.
* `twSum c n k` is the partial sum of `hatAt c n` over the bits below `k`, the form in which
  `twiddle`'s loop computes it.
* `vanRow_succ_getD`, `hatRow_getD` read the rows of the subspace polynomials entry by entry, for
  `standard`.
-/

open LeanVM LeanVM.Parameters LeanVM.Prover

namespace PcsProofs.Ntt

/-! ## Arrays read by index -/

theorem getD_ofFn {n : ℕ} (g : Fin n → K) (k : ℕ) (hk : k < n) :
    (Array.ofFn g).getD k 0 = g ⟨k, hk⟩ := by
  simp [Array.getD, hk]

theorem getD_map {α : Type} (g : α → K) (a : Array α) (d : α) (k : ℕ) (hk : k < a.size) :
    (a.map g).getD k 0 = g (a.getD k d) := by
  simp [Array.getD, hk]

/-! ## A stage -/

/-- What stage `i` leaves at the position `p`, from the values `f` before it: in `p`'s block of
`2^(i+1)` positions the pair `(u, v)` at `lo` and `lo + 2^i` becomes `(u + t·v, u + t·v + v)`,
`t` the block's twiddle. -/
def stagePt (i : ℕ) (f : ℕ → K) (p : ℕ) : K :=
  let lo := p / 2 ^ (i + 1) * 2 ^ (i + 1) + p % 2 ^ (i + 1) % 2 ^ i
  let u := f lo + hatAt i (p / 2 ^ (i + 1) * 2 ^ (i + 1)) * f (lo + 2 ^ i)
  if p % 2 ^ (i + 1) < 2 ^ i then u else u + f (lo + 2 ^ i)

/-- A stage at the lower position of a pair. -/
theorem stagePt_lo (i : ℕ) (f : ℕ → K) (B j : ℕ) (hj : j < 2 ^ i) :
    stagePt i f (B * 2 ^ (i + 1) + j) =
      f (B * 2 ^ (i + 1) + j) + hatAt i (B * 2 ^ (i + 1)) * f (B * 2 ^ (i + 1) + j + 2 ^ i) := by
  have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
  have hj' : j < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  have hdiv : (B * 2 ^ (i + 1) + j) / 2 ^ (i + 1) = B := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj', Nat.add_zero]
  have hmod : (B * 2 ^ (i + 1) + j) % 2 ^ (i + 1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  simp only [stagePt, hdiv, hmod, Nat.mod_eq_of_lt hj, hj, ↓reduceIte]

/-- A stage at the upper position of a pair. -/
theorem stagePt_hi (i : ℕ) (f : ℕ → K) (B j : ℕ) (hj : j < 2 ^ i) :
    stagePt i f (B * 2 ^ (i + 1) + 2 ^ i + j) =
      f (B * 2 ^ (i + 1) + j) + hatAt i (B * 2 ^ (i + 1)) * f (B * 2 ^ (i + 1) + 2 ^ i + j) +
        f (B * 2 ^ (i + 1) + 2 ^ i + j) := by
  have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
  have hj' : 2 ^ i + j < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  have hdiv : (B * 2 ^ (i + 1) + 2 ^ i + j) / 2 ^ (i + 1) = B := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj', Nat.add_zero]
  have hmod : (B * 2 ^ (i + 1) + 2 ^ i + j) % 2 ^ (i + 1) = 2 ^ i + j := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  have hmod2 : (2 ^ i + j) % 2 ^ i = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  simp only [stagePt, hdiv, hmod, hmod2, show ¬ 2 ^ i + j < 2 ^ i by omega, ↓reduceIte]
  rw [show B * 2 ^ (i + 1) + j + 2 ^ i = B * 2 ^ (i + 1) + 2 ^ i + j by omega]

/-- The stages `top - 1, …, top - g`, in that order. -/
def stagesDown (top : ℕ) : ℕ → (ℕ → K) → ℕ → K
  | 0, f => f
  | g + 1, f => stagePt (top - g - 1) (stagesDown top g f)

theorem stagesDown_succ_left (top g : ℕ) (f : ℕ → K) :
    stagesDown (top + 1) (g + 1) f = stagesDown top g (stagePt top f) := by
  induction g with
  | zero => simp [stagesDown]
  | succ g ih =>
    rw [stagesDown, ih, stagesDown]
    congr 1
    omega

theorem stagesDown_add (top g₁ g₂ : ℕ) (f : ℕ → K) :
    stagesDown top (g₁ + g₂) f = stagesDown (top - g₁) g₂ (stagesDown top g₁ f) := by
  induction g₂ with
  | zero => rfl
  | succ g ih =>
    rw [← Nat.add_assoc, stagesDown, ih, stagesDown]
    congr 1
    omega

/-- The positions a stage reads, in a buffer of `B` blocks of `2·P` positions. -/
theorem pair_facts (P B p : ℕ) (hP : 0 < P) (hp : p < B * (2 * P)) :
    p / (2 * P) < B ∧ p / (2 * P) * (2 * P) + p % (2 * P) % P < B * (2 * P) ∧
      p / (2 * P) * (2 * P) + p % (2 * P) % P + P < B * (2 * P) ∧
      p / (2 * P) * P + p % (2 * P) % P < B * P ∧
      (p / (2 * P) * P + p % (2 * P) % P) / P = p / (2 * P) ∧
      (p / (2 * P) * P + p % (2 * P) % P) % P = p % (2 * P) % P := by
  have hb : p / (2 * P) < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj : p % (2 * P) % P < P := Nat.mod_lt _ hP
  have h1 : (p / (2 * P) + 1) * (2 * P) ≤ B * (2 * P) := Nat.mul_le_mul_right _ hb
  have h2 : (p / (2 * P) + 1) * P ≤ B * P := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul] at h1 h2
  refine ⟨hb, by omega, by omega, by omega, ?_, ?_⟩
  · rw [Nat.mul_comm _ P, Nat.mul_add_div hP, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- The statement's stage on an array is `stagePt` on its entries. -/
theorem nttStage_ofFn (N i : ℕ) (hi : i < N) (f : ℕ → K) :
    nttStage N i (stageTwiddles N i) (Array.ofFn (n := 2 ^ N) fun p ↦ f p.val) =
      Array.ofFn (n := 2 ^ N) fun p ↦ stagePt i f p.val := by
  have hN : 2 ^ N = 2 ^ (N - (i + 1)) * (2 * 2 ^ i) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hN1 : 2 ^ (N - 1) = 2 ^ (N - (i + 1)) * 2 ^ i := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  unfold nttStage nttStage.nttStageAt
  refine congrArg Array.ofFn (funext fun p ↦ ?_)
  obtain ⟨p, hp⟩ := p
  obtain ⟨hb, hlo, hhi, h2, h3, h4⟩ := pair_facts (2 ^ i) (2 ^ (N - (i + 1))) p hpos (hN ▸ hp)
  rw [← hN] at hlo hhi
  have hhi' : p / (2 * 2 ^ i) * (2 * 2 ^ i) + 2 ^ i + p % (2 * 2 ^ i) % 2 ^ i < 2 ^ N := by
    omega
  have hq : p / (2 * 2 ^ i) * 2 ^ i + p % (2 * 2 ^ i) % 2 ^ i < 2 ^ (N - 1) := hN1 ▸ h2
  simp only [stagePt, Nat.pow_succ']
  rw [getD_ofFn _ _ hlo, getD_ofFn _ _ hhi, getD_ofFn _ _ hq]
  simp only [h3, h4]
  rw [getD_ofFn _ _ hhi', stageTwiddles, getD_ofFn _ _ hb]
  simp only [Nat.pow_succ']
  rw [show p / (2 * 2 ^ i) * (2 * 2 ^ i) + 2 ^ i + p % (2 * 2 ^ i) % 2 ^ i =
    p / (2 * 2 ^ i) * (2 * 2 ^ i) + p % (2 * 2 ^ i) % 2 ^ i + 2 ^ i by omega]

/-- The statement's stages `i - 1, …, 0` on an array are `stagesDown` on its entries. -/
theorem go_ofFn (κ R : ℕ) : ∀ (i : ℕ) (_ : i ≤ κ) (f : ℕ → K),
    ntt.go (nttTwiddles (κ + R) κ) κ R i (Array.ofFn (n := 2 ^ (κ + R)) fun p ↦ f p.val) =
      Array.ofFn (n := 2 ^ (κ + R)) fun p ↦ stagesDown i i f p.val
  | 0, _, f => rfl
  | i + 1, hi, f => by
    have htw : (nttTwiddles (κ + R) κ).getD i #[] = stageTwiddles (κ + R) i := by
      simp [nttTwiddles, Array.getD, show i < κ by omega]
    rw [ntt.go, htw, nttStage_ofFn _ _ (by omega), go_ofFn κ R i (by omega),
      stagesDown_succ_left]

/-- **The statement's transform, entry by entry**: the stages `κ - 1, …, 0` of the message
repeated. -/
theorem ntt_getD (κ R : ℕ) (msg : Array K) (p : ℕ) (hp : p < 2 ^ (κ + R)) :
    (ntt (nttTwiddles (κ + R) κ) κ R msg).getD p 0 =
      stagesDown κ κ (fun q ↦ msg.getD (q % 2 ^ κ) 0) p := by
  rw [ntt, go_ofFn κ R κ (Nat.le_refl _) fun q ↦ msg.getD (q % 2 ^ κ) 0, getD_ofFn _ _ hp]

/-! ## A twiddle, bit by bit -/

/-- The sum `hatAt c n` runs, over the bits of `n` below `k`. -/
def twSum (c n k : ℕ) : K :=
  (List.range k).foldl (fun acc m ↦ if n.testBit m then acc + (hatRow c).getD m 0 else acc) 0

theorem hatAt_eq (c n : ℕ) (hc : c < 64) : hatAt c n = twSum c n 64 := by
  simp [hatAt, twSum, hatTable, Array.getD, hc]

theorem twSum_succ (c n k : ℕ) :
    twSum c n (k + 1) = if n.testBit k then twSum c n k + (hatRow c).getD k 0 else twSum c n k := by
  simp [twSum, List.range_succ]

/-- No bit below `s` is set in a multiple of `2^s`. -/
theorem twSum_low (c b s : ℕ) : ∀ k, k ≤ s → twSum c (b * 2 ^ s) k = 0
  | 0, _ => rfl
  | k + 1, h => by
    rw [twSum_succ, twSum_low c b s k (by omega), Nat.testBit_mul_two_pow]
    simp [show ¬ s ≤ k by omega]

/-- Past the bits of `b`, the sum has all its terms. -/
theorem twSum_high (c b s l : ℕ) (hb : b < 2 ^ l) :
    ∀ k, s + l ≤ k → twSum c (b * 2 ^ s) k = twSum c (b * 2 ^ s) (s + l) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [twSum_succ, ih, Nat.testBit_mul_two_pow,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
        (show l ≤ k - s by omega)))]
    simp

/-- One more bit of `b`: the term of the row's entry `s + j`. -/
theorem twSum_step (c b s j : ℕ) :
    twSum c (b * 2 ^ s) (s + (j + 1)) =
      if b.testBit j then twSum c (b * 2 ^ s) (s + j) + (hatRow c).getD (s + j) 0
      else twSum c (b * 2 ^ s) (s + j) := by
  rw [← Nat.add_assoc, twSum_succ, Nat.testBit_mul_two_pow]
  simp

/-! ## The rows of the subspace polynomials -/

theorem vanRow_size : ∀ c, (vanRow c).size = 64
  | 0 => by simp [vanRow]
  | c + 1 => by simp [vanRow, vanRow_size c]

theorem vanRow_zero_getD (m : ℕ) (hm : m < 64) : (vanRow 0).getD m 0 = K.ofBits (2 ^ m) := by
  rw [vanRow, getD_ofFn _ _ hm]

theorem vanRow_succ_getD (c m : ℕ) (hm : m < 64) :
    (vanRow (c + 1)).getD m 0 =
      (vanRow c).getD m 0 * (vanRow c).getD m 0 + (vanRow c).getD c 0 * (vanRow c).getD m 0 := by
  rw [vanRow, getD_map _ _ 0 _ (by rw [vanRow_size]; exact hm)]

theorem hatRow_getD (c m : ℕ) (hm : m < 64) :
    (hatRow c).getD m 0 = (vanRow c).getD m 0 * ((vanRow c).getD c 0)⁻¹ := by
  rw [hatRow, getD_map _ _ 0 _ (by rw [vanRow_size]; exact hm)]

end PcsProofs.Ntt
