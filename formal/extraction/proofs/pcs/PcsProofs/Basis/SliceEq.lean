import PcsProofs.Basis.RingsLoop
import VerifierProofs.Hash.Digest

/-!
# `==` on slices of factors

`initial_basis` groups the point claims by their six low factors, compared with `==`: two
slices it finds equal are the same list. Stated for any element whose `eq` returns `true` only
on equal values, then for an element of `E` and for a factor.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

/-- `eq` on arrays returns `true` only on equal arrays, when the elements' does. -/
theorem array_eq_imp {T : Type} [Inhabited T] {N : Std.Usize} (inst : core.cmp.PartialEq T T)
    (heq : ∀ x y, ∃ r, inst.eq x y = ok r ∧ (r = true → x = y)) (a b : Array T N) :
    ∃ r, core.Array.Insts.CoreCmpPartialEqArray.eq inst a b = ok r ∧ (r = true → a = b) := by
  have hN := N.hBounds
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  refine Keccak256Proofs.Permutation.loop_induct _
    (fun i : Std.Usize ↦ i.val ≤ N.val ∧ ∀ k < i.val, a.val[k]! = b.val[k]!)
    (fun r ↦ r = true → a = b) (fun i ↦ N.val - i.val) ?_ 0#usize ⟨by simp, by simp⟩
  rintro i ⟨hi, hinv⟩
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
  by_cases hlt : i.val < N.val
  · have hlt' : i < N := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := heq a.val[i.val]! b.val[i.val]!
    rw [ite_eq_left hlt', VerifierProofs.Hash.Digest.array_index a i hlt, Aeneas.Std.bind_ok,
      VerifierProofs.Hash.Digest.array_index b i hlt, Aeneas.Std.bind_ok, hr, Aeneas.Std.bind_ok]
    cases r with
    | false => exact ⟨.done false, rfl, by simp⟩
    | true =>
      obtain ⟨i', hi', hi'v⟩ := VerifierProofs.Multilinear.usize_add i 1#usize (by scalar_tac)
      have hi'v' : i'.val = i.val + 1 := hi'v
      refine ⟨.cont i', by rw [ite_eq_left rfl, hi', Aeneas.Std.bind_ok],
        ⟨by omega, fun k hk ↦ ?_⟩, by omega⟩
      by_cases hki : k = i.val
      · rw [hki]
        exact hrv rfl
      · exact hinv k (by omega)
  · have hlt' : ¬ i < N := by scalar_tac
    refine ⟨.done true, by rw [ite_eq_right hlt'], fun _ ↦ ?_⟩
    have hla : a.val.length = N.val := a.property
    have hlb : b.val.length = N.val := b.property
    refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (hla.trans hlb.symm) fun k h1 h2 ↦ ?_)
    have := hinv k (by omega)
    rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at this

/-- `eq` on slices returns `true` only on equal lists, when the elements' does. -/
theorem slice_eq_imp {T : Type} (inst : core.cmp.PartialEq T T)
    (heq : ∀ x y, ∃ r, inst.eq x y = ok r ∧ (r = true → x = y)) (s t : Slice T) :
    ∃ r, core.Slice.Insts.CoreCmpPartialEqSlice.eq inst s t = ok r ∧
      (r = true → s.val = t.val) := by
  unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq
  rust_steps [VerifierProofs.Library.slice_len s, VerifierProofs.Library.slice_len t]
  by_cases hlen : Slice.len s = Slice.len t
  · have hlen' : s.val.length = t.val.length := by
      have := congrArg UScalar.val hlen
      simpa using this
    have hne : (Slice.len s != Slice.len t) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop
    refine VerifierProofs.Loops.range_loop _ (Slice.len s)
      (fun i (res : Bool) ↦ res = true → ∀ k < i, s.val[k]? = t.val[k]?)
      (fun r ↦ r = true → s.val = t.val) ?_ ?_ 0#usize true (by scalar_tac) (by simp)
    · rintro i res hi hinv
      have hi' : i.val = s.val.length := hi
      refine ⟨res, ?_, fun hres ↦ List.ext_getElem? fun k ↦ ?_⟩
      · unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body
        rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
      · by_cases hk : k < i.val
        · exact hinv hres k hk
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rintro i res hi hinv
      obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
      have hi2 : i.val < s.val.length := hi
      cases res with
      | false =>
        refine ⟨i', false, hi', ?_, by simp⟩
        unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        obtain ⟨x, hx, hxv⟩ := VerifierProofs.Library.slice_index s i hi2
        obtain ⟨y, hy, hyv⟩ := VerifierProofs.Library.slice_index t i (by
          show i.val < t.val.length
          omega)
        obtain ⟨r, hr, hrv⟩ := heq x y
        refine ⟨i', r, hi', ?_, fun hres k hk ↦ ?_⟩
        · unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          simp only [↓reduceIte]
          refine (Keccak256Proofs.bind_of_eq hx _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hy _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hr _).trans ?_
          cases r <;> rfl
        · by_cases hki : k = i.val
          · rw [hki, hxv, hyv, hrv hres]
          · exact hinv rfl k (by omega)
  · have hne : (Slice.len s != Slice.len t) = true := by simp [hlen]
    rw [hne]
    exact ⟨false, by simp, by simp⟩

/-- `==` on two elements of `E` returns `true` only on the same element. -/
theorem f192_eq_imp (x y : F192) :
    ∃ r, stable_primitives.field.gf2_64x3.F192.Insts.CoreCmpPartialEqF192.eq x y = ok r ∧
      (r = true → x = y) := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  unfold stable_primitives.field.gf2_64x3.F192.Insts.CoreCmpPartialEqF192.eq
  by_cases h0 : x0 = y0 <;> by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;>
    simp [h0, h1, h2]

/-- **`==` on two slices of factors** returns `true` only on the same factors. -/
theorem factors_eq_imp (s t : Slice (Array F192 2#usize)) :
    ∃ r, core.Slice.Insts.CoreCmpPartialEqSlice.eq
        (core.Array.Insts.CoreCmpPartialEqArray 2#usize
          stable_primitives.field.gf2_64x3.F192.Insts.CoreCmpPartialEqF192) s t = ok r ∧
      (r = true → s.val = t.val) :=
  slice_eq_imp _ (fun a b ↦ array_eq_imp _ f192_eq_imp a b) s t

end PcsProofs.Basis
