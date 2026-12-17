import PcsProofs.Basis.Split
import PcsProofs.Basis.Phi

/-!
# The statement's weight on the cube, entry by entry

`basisNat` adds each claim's weight, scaled, on the stack's positions. For the claims the
opening receives, a claim's weight at a position is an entry of the table of its factors
(`pointFactors` at its block's first position), under `Φ` for the ring-switched claim.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## `addSlice` -/

theorem addSlice_size (off : ℕ) (vals : Array E) (s : E) : ∀ n acc,
    (addSlice off vals s n acc).size = acc.size := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih => intro acc; rw [addSlice, ih, Array.size_modify]

/-- **An entry after `addSlice`**: the scaled value added on the slice's positions. -/
theorem addSlice_getD (off : ℕ) (vals : Array E) (s : E) : ∀ n acc y, y < acc.size →
    (addSlice off vals s n acc).getD y 0 =
      acc.getD y 0 + if off ≤ y ∧ y < off + n then s * vals.getD (y - off) 0 else 0 := by
  intro n
  induction n with
  | zero =>
    intro acc y _
    rw [addSlice, ite_eq_right (by omega), add_zero]
  | succ n ih =>
    intro acc y hy
    rw [addSlice, ih _ _ (by rw [Array.size_modify]; exact hy)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hy]
    by_cases h1 : off + n = y
    · subst h1
      simp
    · have h2 : (off ≤ y ∧ y < off + (n + 1)) ↔ (off ≤ y ∧ y < off + n) := by omega
      simp [h1, h2]

/-- A table's values on its block of positions, zero elsewhere. -/
def blockW (off : ℕ) (vals : Array E) (y : ℕ) : E :=
  if off ≤ y ∧ y < off + vals.size then vals.getD (y - off) 0 else 0

theorem addSlice_block (off : ℕ) (vals : Array E) (s : E) (acc : Array E) (y : ℕ)
    (hy : y < acc.size) :
    (addSlice off vals s vals.size acc).getD y 0 = acc.getD y 0 + s * blockW off vals y := by
  rw [addSlice_getD _ _ _ _ _ _ hy, blockW]
  split_ifs <;> simp

/-! ## A claim's weight -/

/-- A block of the stack starts at a multiple of its size, and lies inside the stack. -/
theorem blockOff_lt (μ v index : ℕ) : index / 2 ^ v % 2 ^ (μ - v) < 2 ^ (μ - v) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem blockOff_end (μ v index : ℕ) (hv : v ≤ μ) : blockOff μ v index + 2 ^ v ≤ 2 ^ μ := by
  have h := blockOff_lt μ v index
  calc blockOff μ v index + 2 ^ v = (index / 2 ^ v % 2 ^ (μ - v) + 1) * 2 ^ v := by
        rw [blockOff, Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ (μ - v) * 2 ^ v := Nat.mul_le_mul_right _ h
    _ = 2 ^ μ := by rw [← pow_add, Nat.sub_add_cancel hv]

/-- **The equality table of a point on its block is the table of the claim's factors.** -/
theorem block_eq (point : List E) (μ index y : ℕ) (hv : point.length ≤ μ) (hy : y < 2 ^ μ) :
    blockW (blockOff μ point.length index) (eqTable point) y =
      (tableL (pointFactors point (blockOff μ point.length index) μ)).getD y 0 := by
  rw [blockW, Multilinear.eqTable_size, blockOff,
    pointTable_getD point μ _ y hv (blockOff_lt μ _ index) hy]

/-- What it is for `addClaim` of a claim to add the weight `w`, scaled. -/
def Adds (μ : ℕ) (d : ClaimDesc) (w : ℕ → E) : Prop :=
  ∀ (acc : Array E) (s : E), acc.size = 2 ^ μ →
    (addClaim μ acc s d).size = 2 ^ μ ∧
      ∀ y, y < 2 ^ μ → (addClaim μ acc s d).getD y 0 = acc.getD y 0 + s * w y

/-- **A column claim adds the table of its factors.** -/
theorem adds_column (layout : Layout) (c : stack_open.StackClaim) (d : ColumnClaim)
    (h : ColumnIs layout c d) :
    Adds layout.stackLog (.column layout d) fun y ↦
      (tableL (pointFactors (es c.low_point.val) c.offset.val layout.stackLog)).getD y 0 := by
  intro acc s hacc
  have hv := h.inside
  rw [← h.arity] at hv
  simp only [addClaim]
  rw [ite_eq_left ⟨h.arity, h.inside, trivial⟩]
  refine ⟨by rw [addSlice_size, hacc], fun y hy ↦ ?_⟩
  rw [addSlice_block _ _ _ _ _ (by rw [hacc]; exact hy), h.point, h.offset, ← h.arity,
    block_eq _ _ _ _ hv hy]

/-- **The out-of-domain claim adds the table of its factors.** -/
theorem adds_ood (μ : ℕ) (z : List E) (value : E) (hz : z.length = μ) :
    Adds μ (.ood z value) fun y ↦ (tableL (pointFactors z 0 μ)).getD y 0 := by
  intro acc s hacc
  simp only [addClaim]
  rw [ite_eq_left hz]
  refine ⟨by rw [addSlice_size, hacc], fun y hy ↦ ?_⟩
  have hb := block_eq z μ 0 y (le_of_eq hz) hy
  have h0 : blockOff μ z.length 0 = 0 := by simp [blockOff]
  rw [h0] at hb
  rw [addSlice_block _ _ _ _ _ (by rw [hacc]; exact hy), hb]

/-- **The ring-switched claim adds `Φ` of the table of its factors.** -/
theorem adds_ring (layout : Layout) (target : E) (point f g : List E)
    (hpoint : point.length = (layout.placement qkeccak).variableCount)
    (hinside : (layout.placement qkeccak).variableCount ≤ layout.stackLog)
    (hf : f.length = ringMapWidth) (hg : g.length = ringMapWidth) :
    Adds layout.stackLog (.ring layout target point f g) fun y ↦
      ringPhi f g ((tableL (pointFactors point
        (blockOff layout.stackLog (layout.placement qkeccak).variableCount
          (layout.placement qkeccak).index) layout.stackLog)).getD y 0) := by
  intro acc s hacc
  have hv := hinside
  rw [← hpoint] at hv
  simp only [addClaim]
  rw [ite_eq_left ⟨hpoint, hinside, hf, hg⟩]
  refine ⟨by rw [addSlice_size, hacc], fun y hy ↦ ?_⟩
  rw [addSlice_block _ _ _ _ _ (by rw [hacc]; exact hy), ← hpoint, ← block_eq _ _ _ _ hv hy]
  congr 2
  simp only [blockW, Array.size_map]
  split_ifs with hb
  · have hlt : y - blockOff layout.stackLog point.length (layout.placement qkeccak).index <
        (eqTable point).size := by omega
    simp [Array.getD_eq_getD_getElem?, hlt]
  · exact (ringPhi_zero f g).symm

/-! ## `basisNat` -/

/-- **An entry of the fold of `addClaim`**: what the table held, plus the claims' weights,
scaled. -/
theorem fold_adds (μ : ℕ) (ds : List ClaimDesc) (ws : List (ℕ → E))
    (h : List.Forall₂ (Adds μ) ds ws) : ∀ (ss : List E) (acc : Array E), ss.length = ds.length →
    acc.size = 2 ^ μ → ∀ y, y < 2 ^ μ →
      ((List.zip ss ds).foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2) acc).getD y 0 =
        acc.getD y 0 +
          ∑ c ∈ Finset.range ws.length, ss.getD c 0 * (ws.getD c fun _ ↦ 0) y := by
  induction h with
  | nil =>
    intro ss acc hss _ y _
    obtain rfl : ss = [] := List.length_eq_zero_iff.1 hss
    simp
  | cons hd _ ih =>
    intro ss acc hss hacc y hy
    obtain ⟨s, ss, rfl⟩ := List.exists_cons_of_length_eq_add_one hss
    obtain ⟨hsz, hval⟩ := hd acc s hacc
    rw [List.zip_cons_cons, List.foldl_cons, ih ss _ (by simpa using hss) hsz y hy, hval y hy,
      List.length_cons, Finset.sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    rfl

end PcsProofs.Basis
