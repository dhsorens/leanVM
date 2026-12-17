import PcsProofs.RingSwitch.Defs

/-!
# The ring map is additive, and an element of `E` is the sum of its coordinates

The statement's `Φ` (`ringPhi`) is a sum of products of the challenges with Frobenius powers of
its argument, so in characteristic two it is additive. An element of `E` is the sum of the
coordinate basis elements at its set coordinates (`coord_sum`), so a scalar times `Φ` of an
element is the sum of the scalar times `Φ` at those basis elements (`ringPhi_coords`): what
`RingWeight::apply` adds up.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.RingSwitch

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## `Φ` is additive -/

/-- Squaring is additive in characteristic two. -/
theorem sq_add (a b : E) : (a + b) * (a + b) = a * a + b * b := by
  have h := VerifierProofs.Multilinear.E.add_self (a * b)
  linear_combination h

/-- Repeated squaring is additive. -/
theorem repeat_sq_add (n : ℕ) (a b : E) :
    Nat.repeat (fun v : E ↦ v * v) n (a + b) =
      Nat.repeat (fun v : E ↦ v * v) n a + Nat.repeat (fun v : E ↦ v * v) n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.repeat (fun v : E ↦ v * v) n (a + b) * Nat.repeat (fun v : E ↦ v * v) n (a + b) = _
    rw [ih, sq_add]
    rfl

/-- A fold whose step is additive in the pair it carries is additive in its start. -/
theorem foldl_pair_add (step : E × E → E → E × E)
    (hstep : ∀ a1 a2 b1 b2 x, step (a1 + b1, a2 + b2) x =
      ((step (a1, a2) x).1 + (step (b1, b2) x).1, (step (a1, a2) x).2 + (step (b1, b2) x).2)) :
    ∀ (l : List E) (a1 a2 b1 b2 : E), l.foldl step (a1 + b1, a2 + b2) =
      ((l.foldl step (a1, a2)).1 + (l.foldl step (b1, b2)).1,
        (l.foldl step (a1, a2)).2 + (l.foldl step (b1, b2)).2) := by
  intro l
  induction l with
  | nil => intro a1 a2 b1 b2; rfl
  | cons x l ih =>
    intro a1 a2 b1 b2
    rw [List.foldl_cons, hstep, ih]
    rfl

/-- **`Ψ` is additive.** -/
theorem ringPsi_add (a b : E) (g : List E) : ringPsi (a + b) g = ringPsi a g + ringPsi b g := by
  unfold ringPsi
  have h := foldl_pair_add (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2))
    (fun a1 a2 b1 b2 x ↦ Prod.ext (by show _ = _; ring) (sq_add a2 b2)) g 0 a 0 b
  rw [add_zero] at h
  rw [h]

/-- **`Φ` is additive.** -/
theorem ringPhi_add (f g : List E) (a b : E) :
    ringPhi f g (a + b) = ringPhi f g a + ringPhi f g b := by
  unfold ringPhi
  have h := foldl_pair_add
    (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2))
    (fun a1 a2 b1 b2 x ↦ Prod.ext (by show _ = _; ring) (repeat_sq_add _ a2 b2)) f 0
    (ringPsi a g) 0 (ringPsi b g)
  rw [add_zero] at h
  rw [ringPsi_add, h]

/-- `Φ` of zero is zero. -/
theorem ringPhi_zero (f g : List E) : ringPhi f g 0 = 0 := by
  have h := ringPhi_add f g 0 0
  rw [add_zero] at h
  have h2 := VerifierProofs.Multilinear.E.add_self (ringPhi f g 0)
  rw [← h] at h2
  exact h2

/-- The statement's sum of a list is the ring's. -/
theorem sumE_eq (l : List E) : sumE l = l.sum := by
  rw [sumE, List.sum_eq_foldl]

/-- **A scalar times `Φ` of a sum is the sum of the scalar times `Φ` of the terms.** -/
theorem ringPhi_list (f g : List E) (lam : E) (a : ℕ → E) (l : List ℕ) :
    (l.map fun w ↦ lam * ringPhi f g (a w)).sum = lam * ringPhi f g (l.map a).sum := by
  induction l with
  | nil => simp [ringPhi_zero]
  | cons w l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, ringPhi_add,
      mul_add]

/-! ## The coordinates of an element -/

/-- A word of `K` placed at limb `l` of `E`. -/
def limbE (l : ℕ) (k : K) : E :=
  E.ofLimbs (if l = 0 then k else 0) (if l = 1 then k else 0) (if l = 2 then k else 0)

theorem limbE_add (l : ℕ) (a b : K) : limbE l (a + b) = limbE l a + limbE l b := by
  have h0 : (0 : K) + 0 = 0 := VerifierProofs.Field.K.add_zero 0
  simp only [limbE, VerifierProofs.Multilinear.E.add_def]
  split_ifs <;> simp only [h0]

theorem limbE_zero (l : ℕ) : limbE l 0 = 0 := by
  simp only [limbE, ite_self]
  rfl

/-- The chosen terms below `n + 1`: those below `n`, then the term at `n` if it is chosen. -/
theorem pick_succ (c : ℕ → Bool) (a : ℕ → E) (n : ℕ) :
    (((List.range (n + 1)).filter c).map a).sum =
      (((List.range n).filter c).map a).sum + if c n then a n else 0 := by
  rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
  cases h : c n <;> simp [h]

/-- **A word is the sum of its set bits**, the low `n` of them. -/
theorem limb_bits (l m : ℕ) : ∀ n,
    (((List.range n).filter m.testBit).map fun b ↦ limbE l (K.ofBits (2 ^ b))).sum =
      limbE l (K.ofBits (m % 2 ^ n)) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    exact (limbE_zero l).symm
  | succ n ih =>
    have hsplit : m % 2 ^ (n + 1) = 2 ^ n * (m / 2 ^ n % 2) + m % 2 ^ n := by
      rw [Nat.mod_pow_succ, Nat.add_comm]
    rw [pick_succ, ih, hsplit,
      VerifierProofs.Field.ofBits_split _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos n)), limbE_add,
      Nat.testBit_eq_decide_div_mod_eq, add_comm]
    have h2 : m / 2 ^ n % 2 = 0 ∨ m / 2 ^ n % 2 = 1 := by omega
    rcases h2 with h | h
    · rw [h]
      simp only [Nat.mul_zero, show ¬ (0 = 1) by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [show K.ofBits 0 = 0 from rfl, limbE_zero]
    · rw [h]
      simp only [Nat.mul_one, decide_true, ↓reduceIte]

/-- Limb `l` of a Rust `F192`. -/
def limbOf (x : F192) (l : ℕ) : Std.U64 := if l = 0 then x.c0 else if l = 1 then x.c1 else x.c2

/-- A Rust word is the word of its bits. -/
theorem ofBits_val (k : Std.U64) : K.ofBits (k.val % 2 ^ 64) = toK k := by
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  exact VerifierProofs.Field.ofBits_toNat k.bv

/-- **The coordinates of limb `l`** sum to the limb. -/
theorem limb_sum (x : F192) (l : ℕ) :
    ((((List.range 64).map (64 * l + ·)).filter (bitOf x)).map unitE).sum =
      limbE l (toK (limbOf x l)) := by
  rw [← ofBits_val, ← limb_bits, List.filter_map, List.map_map]
  have hf : (List.range 64).filter (bitOf x ∘ (64 * l + ·)) =
      (List.range 64).filter (limbOf x l).val.testBit := by
    refine List.filter_congr fun b hb ↦ ?_
    have hb' : b < 64 := List.mem_range.1 hb
    have hd : (64 * l + b) / 64 = l := by omega
    have hm : (64 * l + b) % 64 = b := by omega
    simp only [Function.comp, bitOf, limbOf, hd, hm]
    split_ifs <;> rfl
  rw [hf]
  refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
  have hb' : b < 64 := List.mem_range.1 (List.mem_filter.1 hb).1
  have hd : (64 * l + b) / 64 = l := by omega
  have hm : (64 * l + b) % 64 = b := by omega
  simp only [Function.comp, unitE, hd, hm]
  rfl

/-- **An element of `E` is the sum of the coordinate basis elements at its set coordinates.** -/
theorem coord_sum (x : F192) :
    (((List.range 192).filter (bitOf x)).map unitE).sum = toE x := by
  have hr : List.range 192 = (List.range 64).map (64 * 0 + ·) ++
      ((List.range 64).map (64 * 1 + ·) ++ (List.range 64).map (64 * 2 + ·)) := by
    rw [show (192 : ℕ) = 64 + (64 + 64) from rfl, List.range_add, List.range_add, List.map_append,
      List.map_map]
    simp
  rw [hr, List.filter_append, List.filter_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append, limb_sum, limb_sum, limb_sum, Field.toE_limbs]
  have h0 : (0 : K) + 0 = 0 := VerifierProofs.Field.K.add_zero 0
  simp only [limbE, limbOf, VerifierProofs.Multilinear.E.add_def]
  simp [h0, VerifierProofs.Field.K.add_zero, VerifierProofs.Field.K.zero_add]

/-- **A scalar times `Φ` of an element is the sum, over the element's set coordinates, of the
scalar times `Φ` at the coordinate basis element.** -/
theorem ringPhi_coords (f g : List E) (lam : E) (x : F192) :
    sumE (((List.range 192).filter (bitOf x)).map fun w ↦ lam * ringPhi f g (unitE w)) =
      lam * ringPhi f g (toE x) := by
  rw [sumE_eq, ringPhi_list, coord_sum]

end PcsProofs.RingSwitch
