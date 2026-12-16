import PcsProofs.Multilinear

/-!
# What the basis's proofs share

`rust_run`, which runs a body's steps to its result, and a `usize`'s shift and low bit.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.Basis

/-- `rust_run [h₁, …, hₙ]`: closes a goal `(do let x₁ ← m₁; …; let xₙ ← mₙ; k) = r`, with
`hᵢ : mᵢ = ok vᵢ`, when `k` at the values `vᵢ` is `r` by definition, or when the last step is the
body's result. -/
syntax "rust_run" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rust_run []) => `(tactic| rfl)
  | `(tactic| rust_run [$h]) =>
    `(tactic| first | exact $h | (refine (Keccak256Proofs.bind_of_eq $h _).trans ?_; rfl))
  | `(tactic| rust_run [$h, $hs,*]) =>
    `(tactic| (refine (Keccak256Proofs.bind_of_eq $h _).trans ?_; rust_run [$hs,*]))

/-- A 64-bit `usize` holds `2^64 - 1`. -/
theorem usize_max (h64 : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  scalar_tac

/-- `assert!` of what holds. -/
theorem massert_true (p : Prop) [Decidable p] (h : p) : massert p = ok () := by
  simp [massert, h]

/-- `x >> s`, for a shift below the width. -/
theorem usize_shr (x s : Std.Usize) (hs : s.val < System.Platform.numBits) :
    ∃ z : Std.Usize, x >>> s = ok z ∧ z.val = x.val >>> s.val := by
  have : x >>> s ⦃ z => z.val = x.val >>> s.val ⦄ := by step*
  exact WP.spec_imp_exists this

/-- `x & 1` is the low bit. -/
theorem usize_and_one (x : Std.Usize) : (x &&& 1#usize).val = x.val % 2 := by
  simp [Nat.and_one_is_mod]

/-- `a.div_ceil(2)`: the least count of pairs that covers `a`. -/
theorem div_ceil_two (a : Std.Usize) (h : a.val < Usize.max) :
    ∃ z, core.num.Usize.div_ceil a 2#usize = ok z ∧ a.val ≤ 2 * z.val ∧ 2 * z.val < a.val + 2 := by
  obtain ⟨d, hd, hdv⟩ := VerifierProofs.KeccakGkr.usize_div a 2#usize (by scalar_tac)
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_mod a 2#usize (by scalar_tac)
  have hdv' : d.val = a.val / 2 := hdv
  have hrv' : r.val = a.val % 2 := hrv
  unfold core.num.Usize.div_ceil
  by_cases h0 : r > 0#usize
  · have h0' : 0 < r.val := by scalar_tac
    obtain ⟨z, hz, hzv⟩ := VerifierProofs.Multilinear.usize_add d 1#usize (by scalar_tac)
    have hzv' : z.val = d.val + 1 := hzv
    refine ⟨z, ?_, by omega, by omega⟩
    refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
    rw [ite_eq_left h0]
    exact hz
  · have h0' : r.val = 0 := by scalar_tac
    refine ⟨d, ?_, by omega, by omega⟩
    refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
    rw [ite_eq_right h0]

end PcsProofs.Basis
