import VerifierProofs.Transcript.Defs

/-!
# The statement's opening, in the shape the Rust computes it

Facts about the statement's `takeWords`, `pairUp`, `climbLevels` and `siblingIn`
(`formal/Statement/Verifier/Transcript.lean`) that `Transcript::merkle`'s proof
(`VerifierProofs/Transcript/Opening.lean`) steps through. The Rust keeps a level as a flat list,
each parent's left child then its right one (`flatOf`), where the statement keeps the pairs.
-/

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

namespace VerifierProofs.Transcript.Opening

/-! ## Words from bytes -/

theorem lane_take (bs : Bytes) :
    littleEndianLane (bs.take 8) 0 = littleEndianLane bs 0 := by
  rw [Keccak256Proofs.Hasher.lane_slice bs 0]
  simp

theorem lane_drop (bs : Bytes) (i : Nat) :
    littleEndianLane (bs.drop 8) i = littleEndianLane bs (i + 1) := by
  rw [Keccak256Proofs.Hasher.lane_slice bs (i + 1), Keccak256Proofs.Hasher.lane_slice (bs.drop 8) i,
    List.drop_drop]
  congr 3
  omega

/-- The statement's `takeWords` on enough bytes: word `i` is lane `i`. -/
theorem takeWords_eq (n : Nat) (bs : Bytes) (h : 8 * n ≤ bs.length) :
    takeWords n bs =
      some ((List.range n).map fun i ↦ K.ofLane (littleEndianLane bs i), bs.drop (8 * n)) := by
  induction n generalizing bs with
  | zero => simp [takeWords]
  | succ n ih =>
    have h8 : 8 ≤ bs.length := by omega
    have hw : takeWord bs = some (K.ofLane (littleEndianLane bs 0), bs.drop 8) := by
      simp [takeWord, takeBytes, h8, lane_take bs]
    have ih' := ih (bs.drop 8) (by simp; omega)
    simp only [takeWords, hw, ih', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      List.drop_drop, lane_drop]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 3
    omega

/-- The statement's `takeRowBack`: the last `8 n` bytes as words, and the bytes before them. -/
theorem takeRowBack_eq (n : Nat) (bs : Bytes) :
    takeRowBack n bs = (takeBytesBack (8 * n) bs).map fun p ↦
      ((List.range n).map fun i ↦ K.ofLane (littleEndianLane p.1 i), p.2) := by
  unfold takeRowBack takeBytesBack
  by_cases h : 8 * n ≤ bs.length
  · simp only [h, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rw [takeWords_eq n _ (by simp; omega)]
    rfl
  · simp [h]

/-! ## A level, flat -/

/-- A level's pairs as the Rust keeps them: each parent's left child, then its right one. -/
def flatOf (pairs : List (Nat × Digest256 × Digest256)) : List (Nat × Digest256) :=
  pairs.flatMap fun p ↦ [(2 * p.1, p.2.1), (2 * p.1 + 1, p.2.2)]

@[simp] theorem flatOf_nil : flatOf [] = [] := rfl

@[simp] theorem flatOf_cons (p : Nat × Digest256 × Digest256)
    (pairs : List (Nat × Digest256 × Digest256)) :
    flatOf (p :: pairs) = (2 * p.1, p.2.1) :: (2 * p.1 + 1, p.2.2) :: flatOf pairs := rfl

@[simp] theorem flatOf_append (a b : List (Nat × Digest256 × Digest256)) :
    flatOf (a ++ b) = flatOf a ++ flatOf b := by
  simp [flatOf]

@[simp] theorem flatOf_length (pairs : List (Nat × Digest256 × Digest256)) :
    (flatOf pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp [ih]; omega

/-- The entries of a flat level, by index. -/
theorem flatOf_getElem? (pairs : List (Nat × Digest256 × Digest256)) (k : Nat) :
    (flatOf pairs)[2 * k]? = pairs[k]?.map (fun p ↦ (2 * p.1, p.2.1)) ∧
    (flatOf pairs)[2 * k + 1]? = pairs[k]?.map (fun p ↦ (2 * p.1 + 1, p.2.2)) := by
  induction pairs generalizing k with
  | nil => simp
  | cons p ps ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k
      simp only [flatOf_cons, Nat.mul_add, Nat.mul_one, List.getElem?_cons_succ]
      exact this

/-- `beside`, flat: the node at its index and the sibling at the index with its low bit flipped,
the left one first. -/
theorem flatOf_beside (i : Nat) (node sibling : Digest256) :
    flatOf [beside i node sibling] =
      if i % 2 = 0 then [(i, node), (i + 1, sibling)] else [(i - 1, sibling), (i, node)] := by
  by_cases h : i % 2 = 0
  · simp only [beside, h, ↓reduceIte, flatOf_cons, flatOf_nil]
    rw [show 2 * (i / 2) = i by omega]
  · simp only [beside, h, ↓reduceIte, flatOf_cons, flatOf_nil]
    rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega]

/-- The first entry of a flat level at an index: in the first pair of that index's parent. -/
theorem flatOf_find? (pairs : List (Nat × Digest256 × Digest256)) (y : Nat) :
    (flatOf pairs).find? (·.1 = y) =
      (pairs.find? (·.1 = y / 2)).map fun p ↦ if y % 2 = 0 then (y, p.2.1) else (y, p.2.2) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, l, r⟩ := p
    simp only [flatOf_cons, List.find?_cons]
    by_cases hp : a = y / 2
    · subst hp
      by_cases hy : y % 2 = 0
      · have h1 : 2 * (y / 2) = y := by omega
        simp [hy, h1]
      · have h1 : ¬ 2 * (y / 2) = y := by omega
        have h2 : 2 * (y / 2) + 1 = y := by omega
        simp [hy, h1, h2]
    · have h1 : ¬ 2 * a = y := by omega
      have h2 : ¬ 2 * a + 1 = y := by omega
      simp [hp, h1, h2, ih]

/-- A position with its low bit flipped. -/
theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  have hd : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have hm := @Nat.xor_mod_two_eq_one x 1
  split <;> omega

/-- **The statement's `siblingIn`** is the first entry of the flat level at the position with its
low bit flipped, where the level has the position's parent. -/
theorem siblingIn_eq (pairs : List (Nat × Digest256 × Digest256)) (x : Nat)
    (h : ∃ p ∈ pairs, p.1 = x / 2) :
    ∃ e, (flatOf pairs).find? (·.1 = x ^^^ 1) = some e ∧ siblingIn pairs x = e.2 := by
  obtain ⟨p, hp, hpx⟩ := h
  have hsome : (pairs.find? (·.1 = x / 2)).isSome := by
    rw [List.find?_isSome]
    exact ⟨p, hp, by simpa using hpx⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  have hx := xor_one x
  have hdiv : (x ^^^ 1) / 2 = x / 2 := by split at hx <;> omega
  rw [flatOf_find?, hdiv, hq]
  refine ⟨_, rfl, ?_⟩
  unfold siblingIn
  rw [hq]
  by_cases h0 : x % 2 = 0
  · have h1 : ¬ (x + 1) % 2 = 0 := by omega
    simp [h0, h1]
  · have h1 : (x + 1) % 2 = 0 := by omega
    simp [h0, h1]

/-! ## `pairUp` -/

/-- The nodes' positions ascend strictly. -/
def Ascending (nodes : List (Nat × Digest256)) : Prop := nodes.Pairwise (·.1 < ·.1)

theorem pairUp_length {nodes : List (Nat × Digest256)} {bs rest : Bytes}
    {pairs : List (Nat × Digest256 × Digest256)} (h : pairUp nodes bs = some (pairs, rest)) :
    pairs.length ≤ nodes.length := by
  fun_induction pairUp nodes bs generalizing pairs rest with
  | case1 => simp_all
  | case2 i node bs =>
    obtain ⟨⟨s, r⟩, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    simp [← h.1]
  | case3 i node j next rest' bs hc ih =>
    obtain ⟨⟨ps, r⟩, hps, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    have := ih hps
    simp [← h.1]
    omega
  | case4 i node j next rest' bs hc ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s, b1⟩, -, ⟨ps, b2⟩, hps, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    have := ih _ hps
    simp [← h.1] at this ⊢
    omega

/-- Every node's parent is among the pairs, and every pair is a node's parent. -/
theorem pairUp_parents {nodes : List (Nat × Digest256)} {bs rest : Bytes}
    {pairs : List (Nat × Digest256 × Digest256)} (h : pairUp nodes bs = some (pairs, rest)) :
    (∀ n ∈ nodes, ∃ p ∈ pairs, p.1 = n.1 / 2) ∧ (∀ p ∈ pairs, ∃ n ∈ nodes, p.1 = n.1 / 2) := by
  fun_induction pairUp nodes bs generalizing pairs rest with
  | case1 => simp_all
  | case2 i node bs =>
    obtain ⟨⟨s, r⟩, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    have hb : (beside i node s).1 = i / 2 := by unfold beside; split <;> rfl
    simp [← h.1, hb]
  | case3 i node j next rest' bs hc ih =>
    obtain ⟨⟨ps, r⟩, hps, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ih1, ih2⟩ := ih hps
    have hj : j / 2 = i / 2 := by omega
    obtain ⟨rfl, -⟩ := h
    refine ⟨fun n hn ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [List.mem_cons] at hn
      rcases hn with rfl | rfl | hn
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_self, hj.symm⟩
      · obtain ⟨p, hp, hpn⟩ := ih1 n hn
        exact ⟨p, List.mem_cons_of_mem _ hp, hpn⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨n, hn, hpn⟩ := ih2 p hp
        exact ⟨n, by simp [hn], hpn⟩
  | case4 i node j next rest' bs hc ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s, b1⟩, -, ⟨ps, b2⟩, hps, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ih1, ih2⟩ := ih _ hps
    have hb : (beside i node s).1 = i / 2 := by unfold beside; split <;> rfl
    obtain ⟨rfl, -⟩ := h
    refine ⟨fun n hn ↦ ?_, fun p hp ↦ ?_⟩
    · rw [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact ⟨_, List.mem_cons_self, hb⟩
      · obtain ⟨p, hp, hpn⟩ := ih1 n hn
        exact ⟨p, List.mem_cons_of_mem _ hp, hpn⟩
    · rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, hb⟩
      · obtain ⟨n, hn, hpn⟩ := ih2 p hp
        exact ⟨n, List.mem_cons_of_mem _ hn, hpn⟩

/-- The parents of ascending nodes ascend. -/
theorem pairUp_ascending {nodes : List (Nat × Digest256)} {bs rest : Bytes}
    {pairs : List (Nat × Digest256 × Digest256)} (h : pairUp nodes bs = some (pairs, rest))
    (hasc : Ascending nodes) : pairs.Pairwise (·.1 < ·.1) := by
  fun_induction pairUp nodes bs generalizing pairs rest with
  | case1 => simp_all
  | case2 i node bs =>
    obtain ⟨⟨s, r⟩, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    simp [← h.1]
  | case3 i node j next rest' bs hc ih =>
    obtain ⟨⟨ps, r⟩, hps, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    unfold Ascending at hasc
    rw [List.pairwise_cons, List.pairwise_cons] at hasc
    obtain ⟨rfl, -⟩ := h
    rw [List.pairwise_cons]
    refine ⟨fun p hp ↦ ?_, ih hps hasc.2.2⟩
    obtain ⟨n, hn, hpn⟩ := (pairUp_parents hps).2 p hp
    have := hasc.2.1 n hn
    simp only at this ⊢
    omega
  | case4 i node j next rest' bs hc ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s, b1⟩, -, ⟨ps, b2⟩, hps, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    unfold Ascending at hasc
    rw [List.pairwise_cons] at hasc
    have hb : (beside i node s).1 = i / 2 := by unfold beside; split <;> rfl
    obtain ⟨rfl, -⟩ := h
    rw [List.pairwise_cons]
    refine ⟨fun p hp ↦ ?_, ih _ hps hasc.2⟩
    obtain ⟨n, hn, hpn⟩ := (pairUp_parents hps).2 p hp
    have hin : i < n.1 := hasc.1 n hn
    have hij : i < j := hasc.1 _ List.mem_cons_self
    have hjn : j ≤ n.1 := by
      rw [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact Nat.le_refl _
      · have := (List.pairwise_cons.mp hasc.2).1 n hn
        simp only at this
        omega
    rw [hb, hpn]
    omega

/-- `pairUp` at a node whose sibling is the next node. -/
theorem pairUp_pair (i : Nat) (a b : Digest256) (rest : List (Nat × Digest256)) (bs : Bytes)
    (h : i % 2 = 0) :
    pairUp ((i, a) :: (i + 1, b) :: rest) bs =
      (pairUp rest bs).map fun p ↦ (beside i a b :: p.1, p.2) := by
  rw [pairUp]
  simp only [h, and_self, ↓reduceIte, beside]

/-- `pairUp` at a node whose sibling is not the next node: it is read from the back. -/
theorem pairUp_read (i : Nat) (a : Digest256) (rest : List (Nat × Digest256)) (bs : Bytes)
    (h : ∀ y, rest.head? = some y → ¬(i % 2 = 0 ∧ y.1 = i + 1)) :
    pairUp ((i, a) :: rest) bs =
      (takeDigestBack bs).bind fun p ↦
        (pairUp rest p.2).map fun q ↦ (beside i a p.1 :: q.1, q.2) := by
  match rest with
  | [] =>
    rw [pairUp]
    cases takeDigestBack bs <;> simp [pairUp]
  | (j, next) :: rest =>
    rw [pairUp]
    simp only [h _ rfl, ↓reduceIte]
    cases takeDigestBack bs with
    | none => rfl
    | some p =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases pairUp ((j, next) :: rest) p.2 <;> rfl

end VerifierProofs.Transcript.Opening
