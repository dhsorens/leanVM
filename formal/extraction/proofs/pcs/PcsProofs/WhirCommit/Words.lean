import PcsProofs.Ntt

/-!
# The committed words, row by row

The statement's committed words (`formal/Statement/Prover/Ntt.lean`) against a codeword the Rust
holds row-major, as `ntt::lane_major_codeword` and `ntt::rows_codeword` return it.

* `stack_word`: a row of the stack's level-0 word is the Rust row behind the zeros of the lanes
  the Rust does not hold. The statement lists the 64 lanes in reverse, the Rust the lanes it
  holds in reverse, and an absent lane is the zero message, whose codeword is zero (`ntt_zero`).
* `level_word`: a row of a deeper level's word is the Rust row, the lanes' limbs side by side.
* `leafDigests_eq`: the statement's leaf digests, as the list `LeafHasher::hash` gives.
-/

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open VerifierProofs (perm)

namespace PcsProofs.WhirCommit

/-! ## Lists and tables read by index -/

theorem getD_tableK (l : List F64) (k : ℕ) (h : k < l.length) :
    (tableK l).getD k 0 = toK l[k] := by
  simp [tableK, ks, Array.getD, h]

theorem getD_tableK_ge (l : List F64) (k : ℕ) (h : l.length ≤ k) : (tableK l).getD k 0 = 0 :=
  Ntt.kAt_ge l k h

theorem getD_tableE (l : List F192) (k : ℕ) (h : k < l.length) :
    (tableE l).getD k 0 = toE l[k] := by
  simp [tableE, es, Array.getD, h]

/-- The positions of a row inside a buffer of `n` rows. -/
theorem row_le (n p w : ℕ) (hp : p < n) : p * w + w ≤ n * w := by
  have := Nat.mul_le_mul_right w (show p + 1 ≤ n from hp)
  rwa [Nat.add_mul, Nat.one_mul] at this

/-- Triples side by side are the list of their entries. -/
theorem flatMap_three {α : Type} (f : ℕ → α) : ∀ n,
    ((List.range n).flatMap fun j ↦ [f (3 * j), f (3 * j + 1), f (3 * j + 2)]) =
      (List.range (3 * n)).map f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_three f n,
      show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
    simp [List.range_succ]

/-- Limb `r` of the entry `j`, in the list of the limbs. -/
theorem limbs_getElem? : ∀ (msg : List F192) (j r : ℕ), r < 3 →
    (msg.flatMap fun x ↦ [x.c0, x.c1, x.c2])[3 * j + r]? =
      msg[j]?.bind fun x ↦ [x.c0, x.c1, x.c2][r]?
  | [], j, r, _ => by simp
  | x :: xs, 0, r, hr => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hr)]
    simp
  | x :: xs, j + 1, r, hr => by
    rw [List.flatMap_cons, show 3 * (j + 1) + r = 3 * j + r + 3 by omega,
      List.getElem?_append_right (by simp), List.getElem?_cons_succ]
    exact limbs_getElem? xs j r hr

theorem limbs_length : ∀ msg : List F192,
    (msg.flatMap fun x ↦ [x.c0, x.c1, x.c2]).length = 3 * msg.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, limbs_length xs, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- A limb of what a Rust `F192` stands for. -/
theorem limb_toE (x : F192) (r : ℕ) (hr : r < 3) :
    (toE x).limb ⟨r, hr⟩ = (([x.c0, x.c1, x.c2][r]?).map toK).getD 0 := by
  interval_cases r <;> rfl

/-! ## The codeword of the zero message -/

theorem stagesDown_zero (top : ℕ) : ∀ g, Ntt.stagesDown top g (fun _ ↦ (0 : K)) = fun _ ↦ 0
  | 0 => rfl
  | g + 1 => by
    rw [Ntt.stagesDown, stagesDown_zero top g]
    funext p
    simp only [Ntt.stagePt, VerifierProofs.Field.K.mul_zero, VerifierProofs.Field.K.zero_add,
      ite_self]

/-- The transform of the zero message is zero. -/
theorem ntt_zero (κ R p : ℕ) (hp : p < 2 ^ (κ + R)) (msg : Array K)
    (h : ∀ v, msg.getD v 0 = 0) : (ntt (nttTwiddles (κ + R) κ) κ R msg).getD p 0 = 0 := by
  rw [Ntt.ntt_getD κ R msg p hp,
    show (fun q ↦ msg.getD (q % 2 ^ κ) 0) = fun _ ↦ 0 from funext fun q ↦ h _, stagesDown_zero]

/-! ## The words -/

/-- **A row of the stack's level-0 word is the Rust row behind the absent lanes' zeros**, for a
codeword whose lane `t` of row `p` is entry `p` of the transform of the stack's block
`lanes - 1 - t` (`lane_major_codeword_spec`). -/
theorem stack_word (μ R lanes : ℕ) (msg cw : List F64) (hμ : 6 ≤ μ) (hl : lanes ≤ 64)
    (hmsg : msg.length = lanes * 2 ^ (μ - 6)) (hcw : cw.length = 2 ^ (μ - 6 + R) * lanes)
    (hrow : ∀ p t, p < 2 ^ (μ - 6 + R) → t < lanes →
      (tableK cw).getD (p * lanes + t) 0 =
        (ntt (nttTwiddles (μ - 6 + R) (μ - 6)) (μ - 6) R
          (Array.ofFn (n := 2 ^ (μ - 6)) fun v ↦
            (tableK msg).getD (v.val + 2 ^ (μ - 6) * (lanes - 1 - t)) 0)).getD p 0)
    (p : ℕ) (hp : p < 2 ^ (μ - 6 + R)) :
    stackWordFast μ R (stackOf μ msg) p =
      List.replicate (64 - lanes) 0 ++ ks ((cw.drop (p * lanes)).take lanes) := by
  have hrl := row_le _ p lanes hp
  have hμ' : 2 ^ μ = 2 ^ (μ - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
  have hcode : ∀ u, u < 64 → (stackCodes μ R (stackOf μ msg)).getD u #[] =
      ntt (nttTwiddles (μ - 6 + R) (μ - 6)) (μ - 6) R
        (Array.ofFn (n := 2 ^ (μ - 6)) fun v ↦ (tableK msg).getD (v.val + 2 ^ (μ - 6) * u) 0) := by
    intro u hu
    simp only [stackCodes, Array.getD, Array.size_ofFn, hu, ↓reduceDIte,
      Array.getInternal_eq_getElem, Array.getElem_ofFn]
    refine congrArg _ (congrArg Array.ofFn (funext fun v ↦ ?_))
    have hv : v.val + 2 ^ (μ - 6) * u < 2 ^ μ := by
      have := Nat.mul_le_mul_left (2 ^ (μ - 6)) (show u + 1 ≤ 64 from hu)
      have := v.isLt
      rw [hμ']; rw [Nat.mul_add, Nat.mul_one] at *; omega
    exact Ntt.getD_ofFn (n := 2 ^ μ) _ _ hv
  show stackWordFast.stackWordOf (stackCodes μ R (stackOf μ msg)) p = _
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp only [stackWordFast.stackWordOf, List.length_reverse, List.length_map, List.length_range,
      List.length_append, List.length_replicate, ks, List.length_take, List.length_drop]
    omega
  · have hi : i < 64 := by
      simpa [stackWordFast.stackWordOf] using h1
    simp only [stackWordFast.stackWordOf, List.getElem_reverse, List.getElem_map,
      List.getElem_range, List.length_map, List.length_range]
    rw [hcode _ (by omega), List.getElem_append]
    split_ifs with hlt
    · rw [List.length_replicate] at hlt
      rw [List.getElem_replicate]
      refine ntt_zero _ _ _ hp _ fun v ↦ ?_
      by_cases hv : v < 2 ^ (μ - 6)
      · rw [Ntt.getD_ofFn _ _ hv]
        refine getD_tableK_ge _ _ ?_
        have := Nat.mul_le_mul_left (2 ^ (μ - 6)) (show lanes ≤ 64 - 1 - i by omega)
        rw [hmsg, Nat.mul_comm lanes]
        omega
      · simp [Array.getD, hv]
    · rw [List.length_replicate] at hlt
      have ht : i - (64 - lanes) < lanes := by omega
      have h := hrow p (i - (64 - lanes)) hp ht
      rw [getD_tableK _ _ (by omega),
        show lanes - 1 - (i - (64 - lanes)) = 64 - 1 - i by omega] at h
      simp only [ks, List.getElem_map, List.getElem_take, List.getElem_drop, List.length_replicate]
      exact h.symm

/-- **A row of a deeper level's word is the Rust row**, for a codeword whose lane `l` of row `p`
is entry `p` of the transform of lane `l` of the message's limbs (`rows_codeword_spec`). -/
theorem level_word (κ k R : ℕ) (msg : List F192) (cw : List F64)
    (hmsg : msg.length = 2 ^ (κ + k)) (hcw : cw.length = 2 ^ (κ + R) * (3 * 2 ^ k))
    (hrow : ∀ p l, p < 2 ^ (κ + R) → l < 3 * 2 ^ k →
      (tableK cw).getD (p * (3 * 2 ^ k) + l) 0 =
        (ntt (nttTwiddles (κ + R) κ) κ R (Array.ofFn (n := 2 ^ κ) fun v ↦
          (tableK (msg.flatMap fun x ↦ [x.c0, x.c1, x.c2])).getD
            (v.val * (3 * 2 ^ k) + l) 0)).getD p 0)
    (p : ℕ) (hp : p < 2 ^ (κ + R)) :
    levelWordFast κ k R (tableE msg) p = ks ((cw.drop (p * (3 * 2 ^ k))).take (3 * 2 ^ k)) := by
  have hrl := row_le _ p (3 * 2 ^ k) hp
  show levelWordFast.levelWordOf k (levelCodes κ k R (tableE msg)) p = _
  rw [levelWordFast.levelWordOf,
    flatMap_three (fun l ↦ ((levelCodes κ k R (tableE msg)).getD l #[]).getD p 0)]
  refine List.ext_getElem ?_ fun l h1 h2 ↦ ?_
  · simp only [List.length_map, List.length_range, ks, List.length_take, List.length_drop]
    omega
  · have hl : l < 3 * 2 ^ k := by simpa using h1
    have h := hrow p l hp hl
    rw [getD_tableK _ _ (by omega)] at h
    have hcode : (levelCodes κ k R (tableE msg)).getD l #[] =
        ntt (nttTwiddles (κ + R) κ) κ R (Array.ofFn (n := 2 ^ κ) fun v ↦
          ((tableE msg).getD (l / 3 + 2 ^ k * v.val) 0).limb
            ⟨l % 3, Nat.mod_lt _ (by decide)⟩) := by
      simp only [levelCodes, Array.getD, Array.size_ofFn, hl, ↓reduceDIte,
        Array.getInternal_eq_getElem, Array.getElem_ofFn]
    simp only [ks, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [h, hcode]
    refine congrArg (fun m ↦ (ntt (nttTwiddles (κ + R) κ) κ R m).getD p 0)
      (congrArg Array.ofFn (funext fun v ↦ ?_))
    have hj : l / 3 + 2 ^ k * v.val < msg.length := by
      have := Nat.mul_le_mul_left (2 ^ k) (show v.val + 1 ≤ 2 ^ κ from v.isLt)
      have hl3 : l / 3 < 2 ^ k := by omega
      rw [hmsg, Nat.pow_add, Nat.mul_comm (2 ^ κ)]
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hidx : v.val * (3 * 2 ^ k) + l = 3 * (l / 3 + 2 ^ k * v.val) + l % 3 := by
      rw [show v.val * (3 * 2 ^ k) = 3 * (2 ^ k * v.val) by ring]
      omega
    have hlimb := limbs_getElem? msg (l / 3 + 2 ^ k * v.val) (l % 3) (Nat.mod_lt _ (by decide))
    rw [List.getElem?_eq_getElem hj, Option.bind_some] at hlimb
    rw [getD_tableE _ _ hj, limb_toE, ← hlimb, ← hidx]
    exact (Ntt.kAt_def _ _).symm

/-! ## The leaves -/

/-- The statement's leaf digests of a matrix, as a list. -/
theorem leafDigests_eq (height : ℕ) (word : Word) :
    Id.run (leafDigestsM perm height word) =
      ((List.range (2 ^ height)).map fun q ↦
        Id.run (keccak256With perm ((word q).flatMap K.toBytes))).toArray := by
  rw [leafDigestsM, Array.mapM_eq_mapM_toList]
  simp only [Id.run_map, Array.toList_range]
  rw [VerifierProofs.Transcript.Opening.mapM_id]

end PcsProofs.WhirCommit
