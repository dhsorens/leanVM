import PcsProofs.Basis.Terms

/-!
# Level 0's rounds: the invariant

What a `LaneRounds` holds after `j` of its six rounds (`LaneInv`), against the statement's two
tables `st`, the weight and the stack, each folded `j` times. A table's entry
`x·2^(6-j) + l` is position `x` of lane `l`, of the `2^(6-j)` lanes left.

* `a` is the table `A`, a row of `nTerms` per lane left, and the weight table is `A` against
  the terms (`weight`).
* `p` holds the projections of the lanes left onto the terms, a row per lane that carries data
  (`proj`): an entry past its end reads as zero, which is the projection of a lane without
  data.
* The stack is the one the rounds started from, and the stack's table is its lanes weighed by
  the equality table of the challenges so far (`poly`), which is what `finish` computes.

The rounds' sums follow from one identity (`LaneInv.cross`): over a lane block, the product of
lane `a` of the weight and lane `b` of the stack's table is row `a` of `A` against row `b` of
the projections.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **A `LaneRounds` after `j` rounds stands for the tables `st`**, the weight and the stack's,
each folded `j` times, for the terms of `cl` and `rg` over lane blocks of `2^lv` positions. -/
structure LaneInv (lv : ℕ) (cl rg : List (List (E × E))) (j : ℕ) (l : whir_lanes.LaneRounds)
    (st : Array E × Array E) : Prop where
  /-- The terms. -/
  terms : TermsIs l.terms lv cl rg
  /-- At most six rounds. -/
  round : j ≤ 6
  /-- There is a term. -/
  pos : 0 < nTerms cl rg
  /-- The table `A` of every lane fits a `usize`. -/
  fits : 64 * nTerms cl rg ≤ Usize.max
  /-- A row of `A` per lane left. -/
  a_len : l.a.val.length = 2 ^ (6 - j) * nTerms cl rg
  /-- The weight table's size. -/
  w_size : st.1.size = 2 ^ lv * 2 ^ (6 - j)
  /-- The stack table's size. -/
  p_size : st.2.size = 2 ^ lv * 2 ^ (6 - j)
  /-- The weight table is `A` against the terms. -/
  weight : ∀ i x, i < 2 ^ (6 - j) → x < 2 ^ lv →
    st.1.getD (x * 2 ^ (6 - j) + i) 0 = ∑ t ∈ Finset.range (nTerms cl rg),
      (tableE l.a.val).getD (i * nTerms cl rg + t) 0 * termAt lv cl rg t x
  /-- Whole rows of projections, of lanes left. -/
  p_len : ∃ np, np ≤ 2 ^ (6 - j) ∧ l.p.val.length = np * nTerms cl rg
  /-- The projections of the stack table's lanes. -/
  proj : ∀ i t, i < 2 ^ (6 - j) → t < nTerms cl rg →
    (tableE l.p.val).getD (i * nTerms cl rg + t) 0 = ∑ x ∈ Finset.range (2 ^ lv),
      st.2.getD (x * 2 ^ (6 - j) + i) 0 * termAt lv cl rg t x
  /-- A challenge per round. -/
  alphas : l.alphas.val.length = j
  /-- The stack is whole lanes. -/
  stack : ∃ lanes, 1 ≤ lanes ∧ lanes ≤ 64 ∧ l.stack.val.length = lanes * 2 ^ lv
  /-- The stack table is the stack's lanes at the challenges. -/
  poly : ∀ i x, i < 2 ^ (6 - j) → x < 2 ^ lv →
    st.2.getD (x * 2 ^ (6 - j) + i) 0 = ∑ k ∈ Finset.range (2 ^ j),
      (eqTable (es l.alphas.val)).getD k 0 *
        ofK ((tableK l.stack.val).getD ((i * 2 ^ j + k) * 2 ^ lv + x) 0)

/-- Row `i` of a table of rows of `nt` against row `k` of another. -/
def rowDot (a p : List F192) (nt i k : ℕ) : E :=
  ∑ t ∈ Finset.range nt, (tableE a).getD (i * nt + t) 0 * (tableE p).getD (k * nt + t) 0

variable {lv : ℕ} {cl rg : List (List (E × E))} {j : ℕ} {l : whir_lanes.LaneRounds}
  {st : Array E × Array E}

/-- **Lane `a` of the weight against lane `b` of the stack's table is row `a` of `A` against
row `b` of the projections.** -/
theorem LaneInv.cross (h : LaneInv lv cl rg j l st) (a b : ℕ) (ha : a < 2 ^ (6 - j))
    (hb : b < 2 ^ (6 - j)) :
    ∑ x ∈ Finset.range (2 ^ lv),
        st.1.getD (x * 2 ^ (6 - j) + a) 0 * st.2.getD (x * 2 ^ (6 - j) + b) 0 =
      rowDot l.a.val l.p.val (nTerms cl rg) a b := by
  have h1 : ∀ x ∈ Finset.range (2 ^ lv),
      st.1.getD (x * 2 ^ (6 - j) + a) 0 * st.2.getD (x * 2 ^ (6 - j) + b) 0 =
        ∑ t ∈ Finset.range (nTerms cl rg), (tableE l.a.val).getD (a * nTerms cl rg + t) 0 *
          (st.2.getD (x * 2 ^ (6 - j) + b) 0 * termAt lv cl rg t x) := by
    intro x hx
    rw [h.weight a x ha (Finset.mem_range.1 hx), Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [h.proj b t hb (Finset.mem_range.1 ht), Finset.mul_sum]

/-- The pairs of a table of lanes, by lane block and pair of lanes. -/
theorem sum_pairs_lanes (lv k : ℕ) (f : ℕ → E) :
    ∑ u ∈ Finset.range (2 ^ lv * 2 ^ k), f u =
      ∑ m ∈ Finset.range (2 ^ k), ∑ x ∈ Finset.range (2 ^ lv), f (x * 2 ^ k + m) := by
  rw [Multilinear.sum_range_rows, Finset.sum_comm]

/-- **The round polynomial's constant coefficient**: the even rows of `A` against the even
rows of the projections. -/
theorem LaneInv.round_zero (h : LaneInv lv cl rg j l st) (hj : j < 6) :
    (prodRound st).getD 0 0 = ∑ m ∈ Finset.range (2 ^ (5 - j)),
      rowDot l.a.val l.p.val (nTerms cl rg) (2 * m) (2 * m) := by
  have h6 : 2 ^ (6 - j) = 2 * 2 ^ (5 - j) := by
    rw [show 6 - j = (5 - j) + 1 by omega, pow_succ']
  have hsz : st.1.size / 2 = 2 ^ lv * 2 ^ (5 - j) := by
    rw [h.w_size, h6, ← Nat.mul_assoc, Nat.mul_comm (2 ^ lv) 2, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num)]
  unfold prodRound
  rw [Multilinear.sumCoeffs_three, hsz]
  show ∑ u ∈ Finset.range (2 ^ lv * 2 ^ (5 - j)), st.1.getD (2 * u) 0 * st.2.getD (2 * u) 0 = _
  rw [sum_pairs_lanes]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : 2 * m < 2 ^ (6 - j) := by
    have := Finset.mem_range.1 hm
    omega
  rw [← h.cross (2 * m) (2 * m) hm' hm']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show 2 * (x * 2 ^ (5 - j) + m) = x * 2 ^ (6 - j) + 2 * m by rw [h6]; ring]

/-- **The round polynomial's leading coefficient**: over the pairs of lanes, the four products
of a row of `A` and a row of the projections. -/
theorem LaneInv.round_two (h : LaneInv lv cl rg j l st) (hj : j < 6) :
    (prodRound st).getD 2 0 = ∑ m ∈ Finset.range (2 ^ (5 - j)),
      (rowDot l.a.val l.p.val (nTerms cl rg) (2 * m) (2 * m) +
        rowDot l.a.val l.p.val (nTerms cl rg) (2 * m) (2 * m + 1) +
        rowDot l.a.val l.p.val (nTerms cl rg) (2 * m + 1) (2 * m) +
        rowDot l.a.val l.p.val (nTerms cl rg) (2 * m + 1) (2 * m + 1)) := by
  have h6 : 2 ^ (6 - j) = 2 * 2 ^ (5 - j) := by
    rw [show 6 - j = (5 - j) + 1 by omega, pow_succ']
  have hsz : st.1.size / 2 = 2 ^ lv * 2 ^ (5 - j) := by
    rw [h.w_size, h6, ← Nat.mul_assoc, Nat.mul_comm (2 ^ lv) 2, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num)]
  unfold prodRound
  rw [Multilinear.sumCoeffs_three, hsz]
  show ∑ u ∈ Finset.range (2 ^ lv * 2 ^ (5 - j)),
    (st.1.getD (2 * u) 0 + st.1.getD (2 * u + 1) 0) *
      (st.2.getD (2 * u) 0 + st.2.getD (2 * u + 1) 0) = _
  rw [sum_pairs_lanes]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : 2 * m < 2 ^ (6 - j) := by
    have := Finset.mem_range.1 hm
    omega
  have hm1 : 2 * m + 1 < 2 ^ (6 - j) := by
    have := Finset.mem_range.1 hm
    omega
  rw [← h.cross _ _ hm0 hm0, ← h.cross _ _ hm0 hm1, ← h.cross _ _ hm1 hm0,
    ← h.cross _ _ hm1 hm1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show 2 * (x * 2 ^ (5 - j) + m) = x * 2 ^ (6 - j) + 2 * m by rw [h6]; ring,
    show x * 2 ^ (6 - j) + 2 * m + 1 = x * 2 ^ (6 - j) + (2 * m + 1) by ring]
  ring

/-- **A fold keeps the invariant**: with `A`'s rows and the projections' folded at the
challenge, pair by pair, and the challenge kept, the rounds stand for the tables folded there. -/
theorem LaneInv.fold (h : LaneInv lv cl rg j l st) (hj : j < 6) (l' : whir_lanes.LaneRounds)
    (r : F192) (hterms : l'.terms = l.terms) (hstack : l'.stack = l.stack)
    (halphas : l'.alphas.val = l.alphas.val ++ [r])
    (ha_len : l'.a.val.length = 2 ^ (5 - j) * nTerms cl rg)
    (ha : ∀ i t, i < 2 ^ (5 - j) → t < nTerms cl rg →
      (tableE l'.a.val).getD (i * nTerms cl rg + t) 0 =
        (tableE l.a.val).getD (2 * i * nTerms cl rg + t) 0 * (1 + toE r) +
          (tableE l.a.val).getD ((2 * i + 1) * nTerms cl rg + t) 0 * toE r)
    (hp_len : ∃ np, np ≤ 2 ^ (5 - j) ∧ l'.p.val.length = np * nTerms cl rg)
    (hp : ∀ i t, i < 2 ^ (5 - j) → t < nTerms cl rg →
      (tableE l'.p.val).getD (i * nTerms cl rg + t) 0 =
        (tableE l.p.val).getD (2 * i * nTerms cl rg + t) 0 * (1 + toE r) +
          (tableE l.p.val).getD ((2 * i + 1) * nTerms cl rg + t) 0 * toE r) :
    LaneInv lv cl rg (j + 1) l' (prodFold st (toE r)) := by
  have h65 : 6 - (j + 1) = 5 - j := by omega
  have h6 : 2 ^ (6 - j) = 2 * 2 ^ (5 - j) := by
    rw [show 6 - j = (5 - j) + 1 by omega, pow_succ']
  have hhalf : 2 ^ lv * 2 ^ (6 - j) / 2 = 2 ^ lv * 2 ^ (5 - j) := by
    rw [h6, ← Nat.mul_assoc, Nat.mul_comm (2 ^ lv) 2, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hidx : ∀ i x, i < 2 ^ (5 - j) → x < 2 ^ lv → x * 2 ^ (5 - j) + i < 2 ^ lv * 2 ^ (5 - j) := by
    intro i x hi hx
    calc x * 2 ^ (5 - j) + i < x * 2 ^ (5 - j) + 2 ^ (5 - j) := by omega
      _ = (x + 1) * 2 ^ (5 - j) := by ring
      _ ≤ 2 ^ lv * 2 ^ (5 - j) := Nat.mul_le_mul_right _ hx
  have hfold : ∀ (T : Array E), T.size = 2 ^ lv * 2 ^ (6 - j) → ∀ i x, i < 2 ^ (5 - j) →
      x < 2 ^ lv → (foldPairsA (toE r) T).getD (x * 2 ^ (5 - j) + i) 0 =
        T.getD (x * 2 ^ (6 - j) + 2 * i) 0 * (1 + toE r) +
          T.getD (x * 2 ^ (6 - j) + (2 * i + 1)) 0 * toE r := by
    intro T hT i x hi hx
    rw [Multilinear.foldPairsA_getD _ _ _ (by rw [hT, hhalf]; exact hidx i x hi hx),
      show 2 * (x * 2 ^ (5 - j) + i) = x * 2 ^ (6 - j) + 2 * i by rw [h6]; ring,
      show x * 2 ^ (6 - j) + 2 * i + 1 = x * 2 ^ (6 - j) + (2 * i + 1) by ring]
  have hi0 : ∀ i, i < 2 ^ (5 - j) → 2 * i < 2 ^ (6 - j) := fun i hi ↦ by omega
  have hi1 : ∀ i, i < 2 ^ (5 - j) → 2 * i + 1 < 2 ^ (6 - j) := fun i hi ↦ by omega
  refine
    { terms := hterms ▸ h.terms
      round := hj
      pos := h.pos
      fits := h.fits
      a_len := by rw [h65]; exact ha_len
      w_size := by
        show (foldPairsA _ _).size = _
        rw [Multilinear.foldPairsA_size, h.w_size, hhalf, h65]
      p_size := by
        show (foldPairsA _ _).size = _
        rw [Multilinear.foldPairsA_size, h.p_size, hhalf, h65]
      weight := ?_
      p_len := by rw [h65]; exact hp_len
      proj := ?_
      alphas := by rw [halphas, List.length_append, h.alphas]; rfl
      stack := hstack ▸ h.stack
      poly := ?_ }
  · intro i x hi hx
    rw [h65] at hi ⊢
    show (foldPairsA _ _).getD _ 0 = _
    rw [hfold _ h.w_size i x hi hx, h.weight _ x (hi0 i hi) hx, h.weight _ x (hi1 i hi) hx,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [ha i t hi (Finset.mem_range.1 ht)]
    ring
  · intro i t hi ht
    rw [h65] at hi ⊢
    rw [hp i t hi ht, h.proj _ t (hi0 i hi) ht, h.proj _ t (hi1 i hi) ht, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    show _ = (foldPairsA _ _).getD _ 0 * _
    rw [hfold _ h.p_size i x hi (Finset.mem_range.1 hx)]
    ring
  · intro i x hi hx
    rw [h65] at hi ⊢
    show (foldPairsA _ _).getD _ 0 = _
    have hal : (es l.alphas.val).length = j := by simp [es, h.alphas]
    have hes : es l'.alphas.val = es l.alphas.val ++ [toE r] := by
      rw [halphas]
      simp [es]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, Nat.mul_two]
    rw [hfold _ h.p_size i x hi hx, h.poly _ x (hi0 i hi) hx, h.poly _ x (hi1 i hi) hx, hstack,
      hes, hpow, Finset.sum_range_add, Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · have hk' : k < 2 ^ j := Finset.mem_range.1 hk
      rw [Multilinear.eqTable_snoc_getD, hal, ite_eq_left hk',
        show i * (2 ^ j + 2 ^ j) + k = 2 * i * 2 ^ j + k by ring]
      ring
    · rw [Multilinear.eqTable_snoc_getD, hal, ite_eq_right (by omega), Nat.add_sub_cancel_left,
        show i * (2 ^ j + 2 ^ j) + (2 ^ j + k) = (2 * i + 1) * 2 ^ j + k by ring]
      ring

end PcsProofs.Basis
