import Verifier
import Keccak256Proofs.Common

/-!
# Loops whose result is not their state

Aeneas extracts a Rust loop as `loop body state`, where `body` returns the next state or the
loop's result. `Keccak256Proofs.range_loop` covers a loop that returns its whole state; these
cover a loop that returns part of it (`for i in 0..n { … }` followed by one of the variables),
over a range (`range_loop`) or over the items an iterator still holds (`list_loop`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace VerifierProofs.Loops

/-- A loop over `s..e` whose body, below the end, steps to the next index keeping `inv`, and at
the end returns a result satisfying `post`. -/
theorem range_loop {β γ : Type}
    (body : core.ops.range.Range Std.Usize × β →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × β) γ))
    (e : Std.Usize) (inv : ℕ → β → Prop) (post : γ → Prop)
    (hdone : ∀ (i : Std.Usize) acc, i.val = e.val → inv i.val acc →
      ∃ r, body ({ start := i, «end» := e }, acc) = ok (.done r) ∧ post r)
    (hstep : ∀ (i : Std.Usize) acc, i.val < e.val → inv i.val acc →
      ∃ (i' : Std.Usize) (acc' : β), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, acc) = ok (.cont ({ start := i', «end» := e }, acc')) ∧
        inv i'.val acc')
    (s : Std.Usize) (init : β) (hs : s.val ≤ e.val) (hinit : inv s.val init) :
    ∃ r, loop body ({ start := s, «end» := e }, init) = ok r ∧ post r := by
  suffices gen : ∀ (n : ℕ) (i : Std.Usize) acc, e.val - i.val = n → i.val ≤ e.val →
      inv i.val acc → ∃ r, loop body ({ start := i, «end» := e }, acc) = ok r ∧ post r from
    gen _ s init rfl hs hinit
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hinv
    obtain ⟨r, hbody, hr⟩ := hdone i acc (by omega) hinv
    refine ⟨r, ?_, hr⟩
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
  | succ n ih =>
    intro i acc hn hle hinv
    obtain ⟨i', acc', hi', hbody, hinv'⟩ := hstep i acc (by omega) hinv
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
    exact ih i' acc' (by omega) (by omega) hinv'

/-- A loop over the items `l` its iterator holds (`rep it l`): the body, with an item left, takes
it and keeps `inv`, and with none left returns a result satisfying `post`. -/
theorem list_loop {I T β γ : Type} (body : I × β → RustM (ControlFlow (I × β) γ))
    (rep : I → List T → Prop) (inv : List T → β → Prop) (post : γ → Prop)
    (hdone : ∀ it acc, rep it [] → inv [] acc → ∃ r, body (it, acc) = ok (.done r) ∧ post r)
    (hstep : ∀ it x xs acc, rep it (x :: xs) → inv (x :: xs) acc →
      ∃ it' acc', body (it, acc) = ok (.cont (it', acc')) ∧ rep it' xs ∧ inv xs acc') :
    ∀ (l : List T) (it : I) (acc : β), rep it l → inv l acc →
      ∃ r, loop body (it, acc) = ok r ∧ post r := by
  intro l
  induction l with
  | nil =>
    intro it acc hrep hinv
    obtain ⟨r, hbody, hr⟩ := hdone it acc hrep hinv
    refine ⟨r, ?_, hr⟩
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
  | cons x xs ih =>
    intro it acc hrep hinv
    obtain ⟨it', acc', hbody, hrep', hinv'⟩ := hstep it x xs acc hrep hinv
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
    exact ih it' acc' hrep' hinv'

/-- `Vec::push` on a vector with room: the vector with the item at its end. -/
theorem vec_push {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hl : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine ⟨Slice.from (v.val ++ [x]) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  have h' : v.val.length < Usize.max := h
  simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, h']

/-- `Vec::new`: the empty vector. -/
theorem vec_new (T : Type) : ∃ v, alloc.vec.Vec.new T = ok v ∧ v.val = [] :=
  ⟨Slice.new T, by simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty], rfl⟩

end VerifierProofs.Loops
