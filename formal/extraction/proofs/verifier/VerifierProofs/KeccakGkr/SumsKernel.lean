import VerifierProofs.Bus.Balance

/-!
# The equality table of a point in two parts

The equality table of a point is the tensor of the tables of its two parts, the first part in the
low bits of the index (`eqKernel_append_getD`); so a chunk of it is the first part's table scaled
(`eqKernel_chunk`). With them, what `dot` does on a table in chunks, and the lane a position
moves to along its row (`alongLane`).
-/

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

namespace VerifierProofs.KeccakGkr

/-! ## The table of `p ++ q` -/

/-- Entry `i + 2^|p| j` of the table of `p ++ q` is the product of entry `i` of `p`'s and entry
`j` of `q`'s. -/
theorem eqKernel_append_getElem? (p : List E) : ∀ (q : List E) (i j : ℕ) (a b : E),
    (eqKernel p)[i]? = some a → (eqKernel q)[j]? = some b →
    (eqKernel (p ++ q))[i + 2 ^ p.length * j]? = some (a * b) := by
  let := Multilinear.E.commRing
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro i j a b ha hb
    have hj : j = 0 := by
      have := (List.getElem?_eq_some_iff.1 hb).1
      simpa [eqKernel] using this
    subst hj
    have hb1 : b = 1 := by simpa [eqKernel] using hb.symm
    subst hb1
    simpa using ha
  | append_singleton q r ih =>
    intro i j a b ha hb
    have hi : i < 2 ^ p.length := by
      have := (List.getElem?_eq_some_iff.1 ha).1
      rwa [Bus.eqKernel_length] at this
    have hK : (eqKernel (p ++ q)).length = 2 ^ p.length * 2 ^ q.length := by
      rw [Bus.eqKernel_length, List.length_append, pow_add]
    have hQ := Bus.eqKernel_length q
    rw [← List.append_assoc, Multilinear.eqKernel_snoc]
    rw [Multilinear.eqKernel_snoc] at hb
    by_cases hj : j < 2 ^ q.length
    · rw [List.getElem?_append_left (by rw [List.length_map, hQ]; exact hj),
        List.getElem?_map] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
      have hidx : i + 2 ^ p.length * j < 2 ^ p.length * 2 ^ q.length := by
        have := Nat.mul_le_mul_left (2 ^ p.length) (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at this
        omega
      rw [List.getElem?_append_left (by rw [List.length_map, hK]; exact hidx), List.getElem?_map,
        ih i j a b0 ha hb0, Option.map_some]
      exact congrArg some (by ring)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
      rw [List.getElem?_append_right (by rw [List.length_map, hQ]; omega), List.length_map, hQ,
        Nat.add_sub_cancel_left, List.getElem?_map] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
      have hsplit : i + 2 ^ p.length * (2 ^ q.length + d) - 2 ^ p.length * 2 ^ q.length =
          i + 2 ^ p.length * d := by
        rw [Nat.mul_add]
        omega
      rw [List.getElem?_append_right (by rw [List.length_map, hK, Nat.mul_add]; omega),
        List.length_map, hK, hsplit, List.getElem?_map, ih i d a b0 ha hb0, Option.map_some]
      exact congrArg some (by ring)

/-- The same, by entries with a default. -/
theorem eqKernel_append_getD (p q : List E) (i j : ℕ) (hi : i < 2 ^ p.length)
    (hj : j < 2 ^ q.length) :
    (eqKernel (p ++ q)).getD (i + 2 ^ p.length * j) 0 =
      (eqKernel p).getD i 0 * (eqKernel q).getD j 0 := by
  have ha : (eqKernel p)[i]? = some ((eqKernel p).getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Bus.eqKernel_length]; exact hi)]
    rfl
  have hb : (eqKernel q)[j]? = some ((eqKernel q).getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Bus.eqKernel_length]; exact hj)]
    rfl
  rw [List.getD_eq_getElem?_getD, eqKernel_append_getElem? p q i j _ _ ha hb, Option.getD_some]

/-- Chunk `j` of the table of `p ++ q`: the table of `p`, scaled by entry `j` of `q`'s. -/
theorem eqKernel_chunk (p q : List E) (j : ℕ) (c : E) (hc : (eqKernel q)[j]? = some c) :
    ((eqKernel (p ++ q)).drop (2 ^ p.length * j)).take (2 ^ p.length) =
      (eqKernel p).map (· * c) := by
  refine List.ext_getElem? fun i ↦ ?_
  rw [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split_ifs with hi
  · have ha : (eqKernel p)[i]? = some ((eqKernel p)[i]'(by rw [Bus.eqKernel_length]; exact hi)) :=
      List.getElem?_eq_getElem _
    rw [Nat.add_comm, eqKernel_append_getElem? p q i j _ _ ha hc, ha, Option.map_some]
  · rw [List.getElem?_eq_none (by rw [Bus.eqKernel_length]; omega), Option.map_none]

/-! ## `dot` in chunks -/

/-- `dot` of two lists with a first entry each. -/
theorem dot_cons (a b : E) (l r : List E) : dot (a :: l) (b :: r) = a * b + dot l r :=
  Bus.sumE_cons _ _

/-- `dot` of two lists in two parts of the same lengths. -/
theorem dot_append (a a' b b' : List E) (h : a.length = b.length) :
    dot (a ++ a') (b ++ b') = dot a b + dot a' b' := by
  show sumE _ = sumE _ + sumE _
  rw [List.zipWith_append h, Bus.sumE_append]

/-- `dot` with a scaled left side. -/
theorem dot_map_mul (c : E) (l r : List E) : dot (l.map (· * c)) r = c * dot l r := by
  let := Multilinear.E.commRing
  induction l generalizing r with
  | nil => simp [dot]
  | cons a l ih =>
    cases r with
    | nil => simp [dot]
    | cons b r =>
      rw [List.map_cons, dot_cons, dot_cons, ih]
      ring

/-! ## A position along its row -/

/-- The lane `k` columns along from lane `l`, in the same row. -/
def alongLane (l k : ℕ) : ℕ := (l % 5 + k) % 5 + 5 * (l / 5)

/-- It stays among the `25` lanes. -/
theorem alongLane_lt (l k : ℕ) (h : l < 25) : alongLane l k < 25 := by
  unfold alongLane
  omega

/-- The statement's `keccakAlong` keeps the bit and moves the lane. -/
theorem keccakAlong_eq (j k : ℕ) : keccakAlong j k = j % 64 + 64 * alongLane (j / 64) k := by
  simp only [keccakAlong, alongLane]
  omega

/-- From the first bit of lane `l`, the lane it reaches. -/
theorem keccakAlong_div (l k : ℕ) : keccakAlong (64 * l) k / 64 = alongLane l k := by
  rw [keccakAlong_eq, Nat.mul_div_cancel_left l (by omega)]
  omega

end VerifierProofs.KeccakGkr
