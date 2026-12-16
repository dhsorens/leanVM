import PcsProofs.Basis.Phi

/-!
# A ring claim's entries of a projection, as sums

Coordinate `w` of an element of `E`, as 0 or 1, is additive. So a word whose bit `i` is
coordinate `w` of a sum, over positions, of the elements at the positions whose word has bit `i`
set, is the sum of the words at the positions whose element has coordinate `w`.
-/

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Coordinate `w` of an element, as 0 or 1. -/
def chi (w : ℕ) (a : E) : E := if coordE a w then 1 else 0

/-- A coordinate of a sum is the exclusive or of the coordinates. -/
theorem coordE_add (a b : E) (w : ℕ) : coordE (a + b) w = (coordE a w ^^ coordE b w) := by
  have h : ∀ x y : K, (x + y).lane.toNat.testBit (w % 64) =
      (x.lane.toNat.testBit (w % 64) ^^ y.lane.toNat.testBit (w % 64)) := fun x y ↦ by
    show (x.lane ^^^ y.lane).toNat.testBit _ = _
    rw [UInt64.toNat_xor, Nat.testBit_xor]
  unfold coordE
  split_ifs
  · exact h a.c0 b.c0
  · exact h a.c1 b.c1
  · exact h a.c2 b.c2

theorem chi_zero (w : ℕ) : chi w 0 = 0 := by
  have : coordE 0 w = false := by
    unfold coordE
    split_ifs <;> exact Nat.zero_testBit _
  rw [chi, this]
  rfl

theorem chi_add (w : ℕ) (a b : E) : chi w (a + b) = chi w a + chi w b := by
  unfold chi
  rw [coordE_add]
  cases coordE a w <;> cases coordE b w
  · simp
  · simp
  · simp
  · exact (VerifierProofs.Multilinear.E.add_self 1).symm

/-- The coordinate, as an additive map. -/
def chiHom (w : ℕ) : E →+ E := ⟨⟨chi w, chi_zero w⟩, chi_add w⟩

/-- A word is the sum of the words of its set bits. -/
theorem k_bits (k : K) :
    ∑ i ∈ Finset.range 64, (if k.lane.toNat.testBit i then limbE 0 (K.ofBits (2 ^ i)) else 0) =
      ofK k := by
  rw [limb_bits, ofBits_lane]
  rfl

/-- **A word whose bits are coordinate `w` of the bit rows' sums is the sum of the words at the
positions whose element has coordinate `w`.** -/
theorem ring_value (w b e : ℕ) (c : K) (s : ℕ → E) (W : ℕ → ℕ → K) (T : ℕ → ℕ → E)
    (hbit : ∀ i < 64, c.lane.toNat.testBit i = coordE (s i) w)
    (hs : ∀ i < 64, s i = ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64,
      if (W h x).lane.toNat.testBit i then T h x else 0) :
    ofK c = ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64,
      ofK (W h x) * (if coordE (T h x) w then 1 else 0) := by
  have hchi : ∀ i < 64, chi w (s i) = ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64,
      if (W h x).lane.toNat.testBit i then chi w (T h x) else 0 := by
    intro i hi
    rw [hs i hi]
    show chiHom w _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    show chi w _ = _
    split_ifs
    · rfl
    · exact chi_zero w
  calc ofK c
      = ∑ i ∈ Finset.range 64, ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64,
          (if (W h x).lane.toNat.testBit i then limbE 0 (K.ofBits (2 ^ i)) else 0) *
            chi w (T h x) := by
        rw [← k_bits c]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < 64 := Finset.mem_range.1 hi
        have h1 : (if c.lane.toNat.testBit i then limbE 0 (K.ofBits (2 ^ i)) else 0) =
            limbE 0 (K.ofBits (2 ^ i)) * chi w (s i) := by
          rw [hbit i hi', chi]
          split_ifs <;> simp
        rw [h1, hchi i hi', Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ h ∈ Finset.Ico b e, ∑ x ∈ Finset.range 64, ∑ i ∈ Finset.range 64,
          (if (W h x).lane.toNat.testBit i then limbE 0 (K.ofBits (2 ^ i)) else 0) *
            chi w (T h x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_mul, k_bits]
        rfl

end PcsProofs.Basis
