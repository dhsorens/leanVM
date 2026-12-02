import LeanSphincsProofs.Common
import Keccak256Proofs.PathFold

/-!
# `fors_recover` with a visitor that only returns is `fors_root`

`fors::fors_recover` folds every FORS tree's leaf and path into its root, showing every pair of
children to a visitor, and compresses the roots into the FORS public key; `fors::fors_root`, which
a patch adds for `verify`, is the same with no visitor. They are equal, as computations, whenever
the visitor's calls return (`Keccak256Proofs.path_fold_mut_bind_eq_of_inv`, once a tree).

This is about `fors_recover` as extracted, which is not the source's: a patch gives it a loop over
the trees where the source has `array::from_fn`, and `keccak256::path_fold_mut` on the visitor
where the source passes `&mut visit` to `keccak256::path_fold`. That rewrite is tested, not proved.

The two differ in nothing else: the same leaves and openings read, the same `fors_leaf`, node
closures that capture the same triple and have the same `call`, the same roots written and the
same `fors_key`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Keccak256Proofs

namespace LeanSphincsProofs

universe u w

/-- One tree of `fors_recover`'s loop against one of `fors_root`'s, each followed by anything
that agrees on what the two iterations hand on. -/
theorem fors_recover_body_eq {T0 : Type u} {δ : Type w}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (inv : T0 → Prop) (hv : VisitorReturns vinst inv) (pk_seed : Array Std.U8 16#usize)
    (idx : Std.U64) (leaves : Array Std.Usize 24#usize)
    (opening : Array lean_sphincs.fors.ForsTreeOpening 24#usize) (i en : Std.Usize) (visit : T0)
    (roots : Array (Array Std.U8 16#usize) 24#usize) (hinv : inv visit)
    (k₁ : ControlFlow (core.ops.range.Range Std.Usize × T0 × Array (Array Std.U8 16#usize) 24#usize)
      (Array (Array Std.U8 16#usize) 24#usize) → RustM δ)
    (k₂ : ControlFlow (core.ops.range.Range Std.Usize × Array (Array Std.U8 16#usize) 24#usize)
      (Array (Array Std.U8 16#usize) 24#usize) → RustM δ)
    (hdone : ∀ r, k₁ (.done r) = k₂ (.done r))
    (hcont : ∀ (s : Std.Usize) (v' : T0) (r : Array (Array Std.U8 16#usize) 24#usize),
      s.val = i.val + 1 → i.val < en.val → inv v' →
      k₁ (.cont ({ start := s, «end» := en }, v', r)) = k₂ (.cont ({ start := s, «end» := en }, r))) :
    Std.bind
        (lean_sphincs.fors.fors_recover_loop.body vinst pk_seed idx leaves opening
          { start := i, «end» := en } visit roots) k₁ =
      Std.bind
        (lean_sphincs.fors.fors_root_loop.body pk_seed idx leaves opening { start := i, «end» := en }
          roots) k₂ := by
  unfold lean_sphincs.fors.fors_recover_loop.body lean_sphincs.fors.fors_root_loop.body
  obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists (range_next_spec i en)
  rw [hr]
  rcases hcase with ⟨hlt, s, hs, rfl⟩ | ⟨_, rfl⟩
  · simp only [Aeneas.Std.bind_ok]
    refine bind_bind_congr _ _ _ _ _ fun s0 => ?_
    refine bind_bind_congr _ _ _ _ _ fun tree => ?_
    refine bind_bind_congr _ _ _ _ _ fun leaf => ?_
    refine bind_bind_congr _ _ _ _ _ fun s1 => ?_
    rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
    refine (path_fold_mut_bind_eq_of_inv vinst
      (lean_sphincs.fors.fors_recover.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared3ArrayArrayU8162ArrayU816
        vinst) inv hv leaf s0 s1 visit (pk_seed, idx, i) hinv _ _ ?_).trans rfl
    intro a v' hinv'
    refine bind_bind_congr _ _ _ _ _ fun a1 => ?_
    simp only [Aeneas.Std.bind_ok]
    exact hcont s v' a1 hs hlt hinv'
  · simp only [Aeneas.Std.bind_ok]
    change Std.bind (ok (.done roots)) k₁ = Std.bind (ok (.done roots)) k₂
    rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact hdone roots

/-- `fors_recover`'s loop is `fors_root`'s, from any tree, when the visitor's calls return. -/
theorem fors_recover_loop_eq {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (inv : T0 → Prop) (hv : VisitorReturns vinst inv) (pk_seed : Array Std.U8 16#usize)
    (idx : Std.U64) (leaves : Array Std.Usize 24#usize)
    (opening : Array lean_sphincs.fors.ForsTreeOpening 24#usize) (en : Std.Usize) :
    ∀ (n : ℕ) (i : Std.Usize) (visit : T0) (roots : Array (Array Std.U8 16#usize) 24#usize),
      en.val - i.val = n → inv visit →
      lean_sphincs.fors.fors_recover_loop vinst { start := i, «end» := en } pk_seed idx leaves opening
          visit roots =
        lean_sphincs.fors.fors_root_loop { start := i, «end» := en } pk_seed idx leaves opening
          roots := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i visit roots hn hinv
    unfold lean_sphincs.fors.fors_recover_loop lean_sphincs.fors.fors_root_loop
    rw [loop.eq_def]
    conv_rhs => rw [loop.eq_def]
    refine fors_recover_body_eq vinst inv hv pk_seed idx leaves opening i en visit roots hinv _ _ ?_
      ?_
    · intro r
      rfl
    intro s v' r hs hlt hinv'
    have h := ih (en.val - s.val) (by omega) s v' r rfl hinv'
    unfold lean_sphincs.fors.fors_recover_loop lean_sphincs.fors.fors_root_loop at h
    exact h

/-- **`fors_recover` with a visitor whose calls return is `fors_root`**, as computations: the
same FORS public key, or the same failure. `inv` is any property of the visitor's states that
holds of the one passed and that every call keeps while returning. -/
theorem fors_recover_eq_fors_root_of_inv {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (inv : T0 → Prop) (hv : VisitorReturns vinst inv) (pk_seed : Array Std.U8 16#usize)
    (idx : Std.U64) (leaves : Array Std.Usize 24#usize)
    (opening : Array lean_sphincs.fors.ForsTreeOpening 24#usize) (visit : T0) (hinv : inv visit) :
    lean_sphincs.fors.fors_recover vinst pk_seed idx leaves opening visit =
      lean_sphincs.fors.fors_root pk_seed idx leaves opening := by
  unfold lean_sphincs.fors.fors_recover lean_sphincs.fors.fors_root
  refine congrArg _ (funext fun a => ?_)
  refine congrArg _ (funext fun roots => ?_)
  rw [fors_recover_loop_eq vinst inv hv pk_seed idx leaves opening _ _ 0#usize visit roots rfl hinv]

/-- The same with no invariant: every call of the visitor returns, from every state. -/
theorem fors_recover_eq_fors_root {T0 : Type u}
    (vinst : core.ops.function.FnMut T0 (Array (Array Std.U8 16#usize) 2#usize) Unit)
    (hv : ∀ (s : T0) (ch : Array (Array Std.U8 16#usize) 2#usize),
      ∃ s', vinst.call_mut s ch = ok ((), s'))
    (pk_seed : Array Std.U8 16#usize) (idx : Std.U64) (leaves : Array Std.Usize 24#usize)
    (opening : Array lean_sphincs.fors.ForsTreeOpening 24#usize) (visit : T0) :
    lean_sphincs.fors.fors_recover vinst pk_seed idx leaves opening visit =
      lean_sphincs.fors.fors_root pk_seed idx leaves opening :=
  fors_recover_eq_fors_root_of_inv vinst (fun _ => True)
    (fun s ch _ => (hv s ch).imp fun _ h => ⟨h, trivial⟩) pk_seed idx leaves opening visit trivial

/-- **`fors_recover` with the visitor that does nothing is `fors_root`**: at
`Keccak256Proofs.NoVisit`, the model of the closure `|_| ()` that the source's `verify` passes. -/
theorem fors_recover_noVisit (pk_seed : Array Std.U8 16#usize) (idx : Std.U64)
    (leaves : Array Std.Usize 24#usize)
    (opening : Array lean_sphincs.fors.ForsTreeOpening 24#usize) :
    lean_sphincs.fors.fors_recover (NoVisit.fnMut _) pk_seed idx leaves opening (() : NoVisit) =
      lean_sphincs.fors.fors_root pk_seed idx leaves opening :=
  fors_recover_eq_fors_root_of_inv _ _ (NoVisit.returns _) pk_seed idx leaves opening () trivial

end LeanSphincsProofs
