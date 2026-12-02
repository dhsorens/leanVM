import Keccak256Proofs.Path

/-!
# The Merkle fold with a visitor that only returns

`keccak256::path_fold` shows every pair of children to a visitor; `keccak256::path_root`, which a
patch adds for the two `verify`s, is the same fold with no visitor. Here: whenever every call of
the visitor returns, `path_fold` is `path_root`, as computations, so in what they return and in
how they fail (`path_fold_eq_path_root_of_inv`, `path_fold_eq_path_root`).

`path_fold` takes its visitor by value and returns the root alone, so the visitor's last state is
not part of its result and the theorems say nothing of it.

The visitor the two `verify`s pass is the Rust closure `|_| {}` (leanSPHINCS writes `|_| ()`),
which the extraction does not contain: Aeneas mistranslates it, which is why the patch exists.
`NoVisit` is a model of it written here by hand, and `path_fold_noVisit` is the theorem at it.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do

namespace Keccak256Proofs

universe u v w x

/-- Two computations that start with the same step agree when what follows that step does. -/
theorem bind_bind_congr {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} (m : RustM α) (f : α → RustM β)
    (g : α → RustM γ) (k₁ : β → RustM δ) (k₂ : γ → RustM δ)
    (h : ∀ a, Std.bind (f a) k₁ = Std.bind (g a) k₂) :
    Std.bind (Std.bind m f) k₁ = Std.bind (Std.bind m g) k₂ := by
  rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  exact congrArg _ (funext h)

/-- Every call of the visitor from a state `inv` holds of returns, with a state `inv` holds of.
The visitor's result has type `Unit`, so it is `()`; the state it returns is free to differ from
the one it was called on. -/
def VisitorReturns {T : Type u} {A : Type v} (inst : core.ops.function.FnMut T A Unit)
    (inv : T → Prop) : Prop :=
  ∀ (s : T) (a : A), inv s → ∃ s', inst.call_mut s a = ok ((), s') ∧ inv s'

/-- One iteration of `path_fold`'s loop against one of `path_root`'s, each followed by anything
that agrees on what the two iterations hand on. -/
theorem path_fold_body_eq {T1 : Type u} {T2 : Type v} {N : Std.Usize} {δ : Type w}
    (vinst : core.ops.function.FnMut T1 (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : T1 → Prop) (hv : VisitorReturns vinst inv) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (node : T2) (i en : Std.Usize) (visit : T1)
    (cur : Array Std.U8 N) (hinv : inv visit)
    (k₁ : ControlFlow (core.ops.range.Range Std.Usize × T1 × Array Std.U8 N) (Array Std.U8 N) →
      RustM δ)
    (k₂ : ControlFlow (core.ops.range.Range Std.Usize × Array Std.U8 N) (Array Std.U8 N) →
      RustM δ)
    (hdone : ∀ c, k₁ (.done c) = k₂ (.done c))
    (hcont : ∀ (s : Std.Usize) (v' : T1) (c : Array Std.U8 N), s.val = i.val + 1 →
      i.val < en.val → inv v' →
      k₁ (.cont ({ start := s, «end» := en }, v', c)) = k₂ (.cont ({ start := s, «end» := en }, c))) :
    Std.bind (keccak256.path_fold_loop.body vinst ninst e path node { start := i, «end» := en } visit cur)
        k₁ =
      Std.bind (keccak256.path_root_loop.body ninst e path node { start := i, «end» := en } cur) k₂ := by
  unfold keccak256.path_fold_loop.body keccak256.path_root_loop.body
  obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists (range_next_spec i en)
  rw [hr]
  rcases hcase with ⟨hlt, s, hs, rfl⟩ | ⟨_, rfl⟩
  · simp only [Aeneas.Std.bind_ok]
    refine bind_bind_congr _ _ _ _ _ fun sibling => ?_
    refine bind_bind_congr _ _ _ _ _ fun i0 => ?_
    refine bind_bind_congr _ _ _ _ _ fun i1 => ?_
    refine bind_bind_congr _ _ _ _ _ fun children => ?_
    obtain ⟨v', hv', hinv'⟩ := hv visit children hinv
    rw [hv']
    simp only [Aeneas.Std.bind_ok]
    refine bind_bind_congr _ _ _ _ _ fun i2 => ?_
    refine bind_bind_congr _ _ _ _ _ fun i3 => ?_
    refine bind_bind_congr _ _ _ _ _ fun current1 => ?_
    simp only [Aeneas.Std.bind_ok]
    exact hcont s v' current1 hs hlt hinv'
  · simp only [Aeneas.Std.bind_ok]
    change Std.bind (ok (.done cur)) k₁ = Std.bind (ok (.done cur)) k₂
    rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact hdone cur

/-- `path_fold`'s loop is `path_root`'s, from any position, when the visitor's calls return. -/
theorem path_fold_loop_eq {T1 : Type u} {T2 : Type v} {N : Std.Usize}
    (vinst : core.ops.function.FnMut T1 (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : T1 → Prop) (hv : VisitorReturns vinst inv) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (node : T2) (en : Std.Usize) :
    ∀ (n : ℕ) (i : Std.Usize) (visit : T1) (cur : Array Std.U8 N), en.val - i.val = n → inv visit →
      keccak256.path_fold_loop vinst ninst { start := i, «end» := en } e path visit node cur =
        keccak256.path_root_loop ninst { start := i, «end» := en } e path node cur := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i visit cur hn hinv
    unfold keccak256.path_fold_loop keccak256.path_root_loop
    rw [loop.eq_def]
    conv_rhs => rw [loop.eq_def]
    refine path_fold_body_eq vinst ninst inv hv e path node i en visit cur hinv _ _ ?_ ?_
    · intro c
      rfl
    intro s v' c hs hlt hinv'
    have h := ih (en.val - s.val) (by omega) s v' c rfl hinv'
    unfold keccak256.path_fold_loop keccak256.path_root_loop at h
    exact h

/-- **`path_fold` with a visitor whose calls return is `path_root`.** For any visitor, any state
of it and any property `inv` of its states that holds of that state and that every call keeps
while returning, and for any `node`, leaf, index and path: `keccak256::path_fold` is
`keccak256::path_root`, as computations. So they return the same root, or fail the same way (an
index out of the path, a shift past the word, or whatever `node` does). -/
theorem path_fold_eq_path_root_of_inv {T1 : Type u} {T2 : Type v} {N : Std.Usize}
    (vinst : core.ops.function.FnMut T1 (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : T1 → Prop) (hv : VisitorReturns vinst inv) (leaf : Array Std.U8 N) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (visit : T1) (node : T2) (hinv : inv visit) :
    keccak256.path_fold vinst ninst leaf e path visit node =
      keccak256.path_root ninst leaf e path node := by
  unfold keccak256.path_fold keccak256.path_root
  exact congrArg _ (funext fun len =>
    path_fold_loop_eq vinst ninst inv hv e path node len _ 0#usize visit leaf rfl hinv)

/-- The same with no invariant: every call of the visitor returns, from every state. -/
theorem path_fold_eq_path_root {T1 : Type u} {T2 : Type v} {N : Std.Usize}
    (vinst : core.ops.function.FnMut T1 (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (hv : ∀ (s : T1) (ch : Array (Array Std.U8 N) 2#usize), ∃ s', vinst.call_mut s ch = ok ((), s'))
    (leaf : Array Std.U8 N) (e : Std.Usize) (path : Slice (Array Std.U8 N)) (visit : T1)
    (node : T2) :
    keccak256.path_fold vinst ninst leaf e path visit node =
      keccak256.path_root ninst leaf e path node :=
  path_fold_eq_path_root_of_inv vinst ninst (fun _ => True)
    (fun s ch _ => (hv s ch).imp fun _ h => ⟨h, trivial⟩) leaf e path visit node trivial

/-! ## The visitor that does nothing -/

/-- A model, written by hand, of the Rust closure `|_| {}`: it captures nothing, so its state is
`Unit`, as Aeneas makes the type of a closure with no captures. It is not extracted: the callers
that write it (`verify` in leanXMSS and in leanSPHINCS) are the ones Aeneas mistranslates. -/
def NoVisit : Type := Unit

/-- `FnOnce` for `NoVisit`: the call returns `()`. -/
def NoVisit.fnOnce (A : Type v) : core.ops.function.FnOnce NoVisit A Unit where
  call_once _ _ := ok ()

/-- `FnMut` for `NoVisit`: the call returns `()` and the state it was given, the shape Aeneas
gives the `call_mut` of a closure that is also `Fn`. -/
def NoVisit.fnMut (A : Type v) : core.ops.function.FnMut NoVisit A Unit where
  FnOnceInst := NoVisit.fnOnce A
  call_mut s _ := ok ((), s)

theorem NoVisit.returns (A : Type v) : VisitorReturns (NoVisit.fnMut A) fun _ => True :=
  fun s _ _ => ⟨s, rfl, trivial⟩

/-- **`path_fold` with the visitor that does nothing is `path_root`.** -/
theorem path_fold_noVisit {T2 : Type v} {N : Std.Usize}
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (leaf : Array Std.U8 N) (e : Std.Usize) (path : Slice (Array Std.U8 N)) (node : T2) :
    keccak256.path_fold (NoVisit.fnMut _) ninst leaf e path (() : NoVisit) node =
      keccak256.path_root ninst leaf e path node :=
  path_fold_eq_path_root_of_inv _ ninst _ (NoVisit.returns _) leaf e path () node trivial

/-! ## The fold with its visitor borrowed

`keccak256::path_fold_mut`, which a patch adds for leanSPHINCS's `fors_recover`, is `path_fold`
with the visitor taken by `&mut`: it returns the root and the visitor's last state. The state
depends on the visitor, so the theorems are about the root, and about anything that follows the
fold and does not tell the visitor's states apart. -/

/-- One iteration of `path_fold_mut`'s loop against one of `path_root`'s, each followed by
anything that agrees on what the two iterations hand on. -/
theorem path_fold_mut_body_eq {V : Type u} {T2 : Type v} {N : Std.Usize} {δ : Type w}
    (vinst : core.ops.function.FnMut V (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : V → Prop) (hv : VisitorReturns vinst inv) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (node : T2) (i en : Std.Usize) (visit : V)
    (cur : Array Std.U8 N) (hinv : inv visit)
    (k₁ : ControlFlow (core.ops.range.Range Std.Usize × V × Array Std.U8 N) (Array Std.U8 N × V) →
      RustM δ)
    (k₂ : ControlFlow (core.ops.range.Range Std.Usize × Array Std.U8 N) (Array Std.U8 N) →
      RustM δ)
    (hdone : ∀ c, k₁ (.done (c, visit)) = k₂ (.done c))
    (hcont : ∀ (s : Std.Usize) (v' : V) (c : Array Std.U8 N), s.val = i.val + 1 →
      i.val < en.val → inv v' →
      k₁ (.cont ({ start := s, «end» := en }, v', c)) = k₂ (.cont ({ start := s, «end» := en }, c))) :
    Std.bind
        (keccak256.path_fold_mut_loop.body vinst ninst e path node { start := i, «end» := en } visit cur)
        k₁ =
      Std.bind (keccak256.path_root_loop.body ninst e path node { start := i, «end» := en } cur) k₂ := by
  unfold keccak256.path_fold_mut_loop.body keccak256.path_root_loop.body
  obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists (range_next_spec i en)
  rw [hr]
  rcases hcase with ⟨hlt, s, hs, rfl⟩ | ⟨_, rfl⟩
  · simp only [Aeneas.Std.bind_ok]
    refine bind_bind_congr _ _ _ _ _ fun sibling => ?_
    refine bind_bind_congr _ _ _ _ _ fun i0 => ?_
    refine bind_bind_congr _ _ _ _ _ fun i1 => ?_
    refine bind_bind_congr _ _ _ _ _ fun children => ?_
    obtain ⟨v', hv', hinv'⟩ := hv visit children hinv
    rw [hv']
    simp only [Aeneas.Std.bind_ok]
    refine bind_bind_congr _ _ _ _ _ fun i2 => ?_
    refine bind_bind_congr _ _ _ _ _ fun i3 => ?_
    refine bind_bind_congr _ _ _ _ _ fun current1 => ?_
    simp only [Aeneas.Std.bind_ok]
    exact hcont s v' current1 hs hlt hinv'
  · simp only [Aeneas.Std.bind_ok]
    change Std.bind (ok (.done (cur, visit))) k₁ = Std.bind (ok (.done cur)) k₂
    rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact hdone cur

/-- `path_fold_mut`'s loop against `path_root`'s, from any position, each followed by anything
that agrees on the root whatever state the visitor is left in. -/
theorem path_fold_mut_loop_bind_eq {V : Type u} {T2 : Type v} {N : Std.Usize} {δ : Type w}
    (vinst : core.ops.function.FnMut V (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : V → Prop) (hv : VisitorReturns vinst inv) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (node : T2) (en : Std.Usize)
    (k₁ : Array Std.U8 N × V → RustM δ) (k₂ : Array Std.U8 N → RustM δ)
    (hk : ∀ (r : Array Std.U8 N) (v' : V), inv v' → k₁ (r, v') = k₂ r) :
    ∀ (n : ℕ) (i : Std.Usize) (visit : V) (cur : Array Std.U8 N), en.val - i.val = n → inv visit →
      Std.bind
          (keccak256.path_fold_mut_loop vinst ninst { start := i, «end» := en } e path visit node cur)
          k₁ =
        Std.bind (keccak256.path_root_loop ninst { start := i, «end» := en } e path node cur) k₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i visit cur hn hinv
    unfold keccak256.path_fold_mut_loop keccak256.path_root_loop
    rw [loop.eq_def]
    conv_rhs => rw [loop.eq_def]
    rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
    refine path_fold_mut_body_eq vinst ninst inv hv e path node i en visit cur hinv _ _ ?_ ?_
    · intro c
      change Std.bind (ok (c, visit)) k₁ = Std.bind (ok c) k₂
      rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
      exact hk c visit hinv
    intro s v' c hs hlt hinv'
    have h := ih (en.val - s.val) (by omega) s v' c rfl hinv'
    unfold keccak256.path_fold_mut_loop keccak256.path_root_loop at h
    exact h

/-- **`path_fold_mut` with a visitor whose calls return, followed by anything that does not tell
the visitor's states apart, is `path_root` followed by the same.** `k₁` is what follows
`path_fold_mut`, given the root and the visitor's last state, and `k₂` what follows `path_root`,
given the root: they agree at every root and every state `inv` holds of. The equation is between
computations, so the two sides return the same or fail the same way. -/
theorem path_fold_mut_bind_eq_of_inv {V : Type u} {T2 : Type v} {N : Std.Usize} {δ : Type w}
    (vinst : core.ops.function.FnMut V (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : V → Prop) (hv : VisitorReturns vinst inv) (leaf : Array Std.U8 N) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (visit : V) (node : T2) (hinv : inv visit)
    (k₁ : Array Std.U8 N × V → RustM δ) (k₂ : Array Std.U8 N → RustM δ)
    (hk : ∀ (r : Array Std.U8 N) (v' : V), inv v' → k₁ (r, v') = k₂ r) :
    Std.bind (keccak256.path_fold_mut vinst ninst leaf e path visit node) k₁ =
      Std.bind (keccak256.path_root ninst leaf e path node) k₂ := by
  unfold keccak256.path_fold_mut keccak256.path_root
  rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  exact congrArg _ (funext fun len =>
    path_fold_mut_loop_bind_eq vinst ninst inv hv e path node len k₁ k₂ hk _ 0#usize visit leaf rfl
      hinv)

/-- **The root `path_fold_mut` returns, with a visitor whose calls return, is `path_root`'s**, as
computations: the visitor's last state dropped, the same root or the same failure. -/
theorem path_fold_mut_root_eq_path_root_of_inv {V : Type u} {T2 : Type v} {N : Std.Usize}
    (vinst : core.ops.function.FnMut V (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (inv : V → Prop) (hv : VisitorReturns vinst inv) (leaf : Array Std.U8 N) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (visit : V) (node : T2) (hinv : inv visit) :
    Std.bind (keccak256.path_fold_mut vinst ninst leaf e path visit node) (fun r => ok r.1) =
      keccak256.path_root ninst leaf e path node :=
  (path_fold_mut_bind_eq_of_inv vinst ninst inv hv leaf e path visit node hinv _ ok
    fun _ _ _ => rfl).trans (Aeneas.Std.bind_pure _)

/-- **`path_fold_mut` with the visitor that does nothing is `path_root`**, handing the visitor
back. -/
theorem path_fold_mut_noVisit {T2 : Type v} {N : Std.Usize}
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize)
      (Array Std.U8 N))
    (leaf : Array Std.U8 N) (e : Std.Usize) (path : Slice (Array Std.U8 N)) (node : T2) :
    keccak256.path_fold_mut (NoVisit.fnMut _) ninst leaf e path (() : NoVisit) node =
      Std.bind (keccak256.path_root ninst leaf e path node) fun r => ok (r, (() : NoVisit)) :=
  (Aeneas.Std.bind_pure _).symm.trans
    (path_fold_mut_bind_eq_of_inv _ ninst _ (NoVisit.returns _) leaf e path () node trivial ok _
      fun _ _ _ => rfl)

end Keccak256Proofs
