import PcsProofs.Basis.Lib
import VerifierProofs.Transcript.Sponge

/-!
# `fill`

`s.fill(v)` writes `v` to every entry, for a value its `clone` returns.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.Basis

/-- A step of `fill`'s loop writes the value at the index. -/
theorem fill_body_step {T : Type} (inst : core.clone.Clone T) (s : Slice T) (v : T)
    (hc : inst.clone v = ok v) (i e : Std.Usize) (hi : i.val < e.val) (he : e.val ≤ s.length) :
    ∃ (i' : Std.Usize) (s' : Slice T), i'.val = i.val + 1 ∧
      core.slice.Slice.fill_loop.body inst v { start := i, «end» := e } s =
        ok (.cont ({ start := i', «end» := e }, s')) ∧ s'.val = s.val.set i.val v := by
  obtain ⟨i', hi', -⟩ := Keccak256Proofs.range_next_lt i e hi
  have : core.slice.Slice.fill_loop.body inst v { start := i, «end» := e } s
      ⦃ r => ∃ s', r = .cont ({ start := i', «end» := e }, s') ∧ s'.val = s.val.set i.val v ⦄ := by
    unfold core.slice.Slice.fill_loop.body
    rw [Keccak256Proofs.Permutation.range_step i e i' hi hi']
    simp only [Aeneas.Std.bind_ok]
    rw [hc]
    simp only [Aeneas.Std.bind_ok]
    step*
    · subst index_mut_back_post
      simpa using t1_post
    · subst index_mut_back_post s2_post1
      exact ⟨_, rfl, by simp⟩
  obtain ⟨r, hr, s', rfl, hs⟩ := Keccak256Proofs.Permutation.exists_of_spec this
  exact ⟨i', s', hi', hr, hs⟩

/-- `fill`'s loop ends at the end of its range. -/
theorem fill_body_done {T : Type} (inst : core.clone.Clone T) (s : Slice T) (v : T)
    (i e : Std.Usize) (hi : e.val ≤ i.val) :
    core.slice.Slice.fill_loop.body inst v { start := i, «end» := e } s = ok (.done s) := by
  unfold core.slice.Slice.fill_loop.body
  rw [Keccak256Proofs.Permutation.range_stop i e hi]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- **`s.fill(v)`**: every entry `v`. -/
theorem slice_fill {T : Type} (inst : core.clone.Clone T) (s : Slice T) (v : T)
    (hc : inst.clone v = ok v) :
    ∃ r, core.slice.Slice.fill inst s v = ok r ∧ r.val = List.replicate s.length v := by
  have key : core.slice.Slice.fill inst s v ⦃ r => r.val = List.replicate s.length v ⦄ := by
    have hlen : core.slice.Slice.len s = ok s.len := rfl
    unfold core.slice.Slice.fill
    rw [hlen]
    simp only [Aeneas.Std.bind_ok]
    split
    · rename_i hpos
      have hfill : ∀ last : Std.Usize, last.val < s.length →
          core.slice.Slice.fill_loop inst { start := 0#usize, «end» := last } s v
          ⦃ r => r.val = List.replicate last.val v ++ s.val.drop last.val ⦄ := by
        intro last hl
        unfold core.slice.Slice.fill_loop
        refine Keccak256Proofs.spec_of_exists ?_
        exact Keccak256Proofs.range_loop
          (fun (iter2, s1) ↦ core.slice.Slice.fill_loop.body inst v iter2 s1) last
          (fun i acc ↦ acc.val = List.replicate i v ++ s.val.drop i)
          (fun i acc hi ↦ fill_body_done inst acc v i last hi)
          (fun i acc hi hinv ↦ by
            have hal : acc.length = s.length := by
              show acc.val.length = s.val.length
              have : last.val < s.val.length := hl
              rw [hinv]; simp; omega
            obtain ⟨i', s', hi', hb, hs'⟩ := fill_body_step inst acc v hc i last hi (by omega)
            refine ⟨i', s', hi', hb, ?_⟩
            rw [hs', hi']
            exact Keccak256Proofs.fill_step _ _ _ _ hinv
              (by have : last.val < s.val.length := hl; omega))
          0#usize s (by simp) (by simp)
      have hsl : s.len.val = s.val.length := by simp
      step*
      · subst index_mut_back_post
        simpa using t_post
      · have hk : last.val + 1 = s.val.length := by omega
        subst index_mut_back_post r_post1
        simp only [Slice.set_val_eq, List.set_set]
        rw [Keccak256Proofs.fill_step _ s.val v last.val s1_post (by omega), hk, List.drop_length,
          List.append_nil]
    · rename_i hpos
      have h0 : s.val.length = 0 := by scalar_tac
      have : s.length = 0 := h0
      rw [WP.spec_ok, this, List.replicate_zero]
      exact List.eq_nil_of_length_eq_zero h0
  exact Keccak256Proofs.Permutation.exists_of_spec key

end PcsProofs.Basis
