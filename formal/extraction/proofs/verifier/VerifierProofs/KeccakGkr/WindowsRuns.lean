import VerifierProofs.KeccakGkr.Consts
import VerifierProofs.Hash.Permutation

/-!
# Runs of bytes as windows

`keccak.rs`'s `window`, `byte_windows`, `value_windows` and `window_word`: a run of state bytes over
at most two lanes as the windows it is (`byteRun`), the value's windows at an offset as the
statement's `valueWindows`, and the output word of a value window as the statement's `windowWord`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open Keccak256Proofs.Permutation (exists_of_spec loop_induct loop_cont loop_done)
open verifier

namespace VerifierProofs.KeccakGkr

/-- The windows an array of at most two holds, in order, as the statement's. -/
def someWindows (a : Array (core.option.Option keccak.Window) 2#usize) : List Window :=
  (a.val.filterMap id).map toWindow

/-- The windows of state bytes `[from, to)`, a run over at most two lanes, placed from byte `at` of
a word: the part in the first byte's lane, then the rest. -/
def byteRun («from» «to» «at» : ℕ) : List Window :=
  if «from» < «to» then
    let e := min ((«from» / 8 + 1) * 8) «to»
    ⟨«from» / 8, 8 * («from» % 8), 8 * (e - «from»), 8 * «at»⟩ ::
      (if e < «to» then [⟨«from» / 8 + 1, 0, 8 * («to» - e), 8 * («at» + e - «from»)⟩] else [])
  else []

/-- **`window`**: the window of its four fields. -/
theorem window_spec (slot «from» len «to» : Std.Usize) :
    keccak.window slot «from» len «to» = ok ⟨slot, «from», len, «to»⟩ := rfl

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (ok a : RustM α) else ok b) = ok (if c then a else b) := by
  split <;> rfl

theorem byte_windows_body («from» «to» «at» : Std.Usize)
    (out : Array (core.option.Option keccak.Window) 2#usize) (k b : Std.Usize)
    (hb : b.val < «to».val) (hk : k.val < 2) (hfb : «from».val ≤ b.val)
    (hto : «to».val ≤ 2 ^ 16) (hat : «at».val ≤ 2 ^ 16) :
    keccak.byte_windows_loop.body «from» «to» «at» out k b ⦃ r =>
      ∃ (k' e : Std.Usize) (w : keccak.Window)
        (out' : Array (core.option.Option keccak.Window) 2#usize),
        r = .cont (out', k', e) ∧ k'.val = k.val + 1 ∧
        e.val = min ((b.val / 8 + 1) * 8) «to».val ∧
        toWindow w = ⟨b.val / 8, 8 * (b.val % 8), 8 * (e.val - b.val),
          8 * («at».val + b.val - «from».val)⟩ ∧
        out'.val = out.val.set k.val (some w) ⦄ := by
  unfold keccak.byte_windows_loop.body
  simp only [window_spec, ite_ok]
  rw [ite_eq_left (by scalar_tac : b < «to»)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨lane_end, hle⟩
  obtain ⟨e, he, hev⟩ : ∃ e : Std.Usize, (if lane_end < «to» then lane_end else «to») = e ∧
      e.val = min ((b.val / 8 + 1) * 8) «to».val :=
    ⟨_, rfl, by split <;> scalar_tac⟩
  rw [he]
  step*
  exact ⟨k1, e, ⟨i, i3, i5, i8⟩, a, rfl, k1_post, hev,
    by simp only [toWindow, hi, i3_post, i2_post, i5_post, i4_post, i8_post, i7_post, i6_post],
    by rw [a_post, Array.set_val_eq]⟩

/-- `Option<Window>::clone` returns the option. -/
theorem option_window_clone (x : core.option.Option keccak.Window) :
    (core.option.Option.Insts.CoreCloneClone keccak.Window.Insts.CoreCloneClone).clone x =
      ok x := by
  cases x with
  | none => rfl
  | some v =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone]
    exact (bind_of_eq (v := v) rfl _).trans rfl

theorem byte_windows_done («from» «to» «at» : Std.Usize)
    (out : Array (core.option.Option keccak.Window) 2#usize) (k b : Std.Usize)
    (hb : «to».val ≤ b.val) :
    keccak.byte_windows_loop «from» «to» «at» out k b = ok out := by
  have h : keccak.byte_windows_loop.body «from» «to» «at» out k b = ok (.done out) := by
    unfold keccak.byte_windows_loop.body
    rw [ite_eq_right (by scalar_tac)]
  exact loop_done _ (out, k, b) out h

/-- **`byte_windows`**: the windows of state bytes `[from, to)` placed from byte `at`, `byteRun`.
`hrun` says the run is over at most two lanes (a third window would be written past the array);
`hto` and `hat` bound the bytes, for the arithmetic (the callers' are below `144`). -/
theorem byte_windows_spec («from» «to» «at» : Std.Usize)
    (hrun : «to».val ≤ («from».val / 8 + 2) * 8) (hto : «to».val ≤ 2 ^ 16)
    (hat : «at».val ≤ 2 ^ 16) :
    ∃ a, keccak.byte_windows «from» «to» «at» = ok a ∧
      someWindows a = byteRun «from».val «to».val «at».val := by
  obtain ⟨z, hz, hzv⟩ := Keccak256Proofs.array_repeat 2#usize
    (core.option.Option.Insts.CoreCloneClone keccak.Window.Insts.CoreCloneClone)
    option_window_clone core.option.Option.None
  unfold keccak.byte_windows
  rw [hz]
  erw [Aeneas.Std.bind_ok]
  by_cases h1 : «from».val < «to».val
  · obtain ⟨r, hr, k1, e1, w1, o1, rfl, hk1, he1, hw1, ho1⟩ :=
      exists_of_spec
        (byte_windows_body «from» «to» «at» z 0#usize «from» h1 (by simp) le_rfl hto hat)
    have hstep1 : keccak.byte_windows_loop «from» «to» «at» z 0#usize «from» =
        keccak.byte_windows_loop «from» «to» «at» o1 k1 e1 := by
      unfold keccak.byte_windows_loop
      exact loop_cont _ (z, 0#usize, «from») (o1, k1, e1) hr
    rw [hstep1]
    by_cases h2 : e1.val < «to».val
    · obtain ⟨r, hr, k2, e2, w2, o2, rfl, hk2, he2, hw2, ho2⟩ :=
        exists_of_spec (byte_windows_body «from» «to» «at» o1 k1 e1 h2 (by scalar_tac)
          (by scalar_tac) hto hat)
      have hstep2 : keccak.byte_windows_loop «from» «to» «at» o1 k1 e1 =
          keccak.byte_windows_loop «from» «to» «at» o2 k2 e2 := by
        unfold keccak.byte_windows_loop
        exact loop_cont _ (o1, k1, e1) (o2, k2, e2) hr
      refine ⟨o2, hstep2.trans (byte_windows_done _ _ _ _ _ _ (by scalar_tac)), ?_⟩
      have he1' : e1.val = («from».val / 8 + 1) * 8 := by omega
      have he2' : e2.val = «to».val := by omega
      have ho : o2.val = [some w1, some w2] := by rw [ho2, ho1, hzv, hk1]; rfl
      have hlane : e1.val / 8 = «from».val / 8 + 1 := by omega
      have hbit : e1.val % 8 = 0 := by omega
      rw [he2', hlane, hbit] at hw2
      simp [someWindows, ho, byteRun, h1, hw1, hw2, ← he1, h2]
    · refine ⟨o1, byte_windows_done _ _ _ _ _ _ (by scalar_tac), ?_⟩
      have ho : o1.val = [some w1, none] := by rw [ho1, hzv]; rfl
      simp [someWindows, ho, byteRun, h1, hw1, ← he1, h2]
  · refine ⟨z, byte_windows_done _ _ _ _ _ _ (by scalar_tac), ?_⟩
    simp [someWindows, byteRun, hzv, h1]

/-- A small `isize` that is not negative, as a `usize`. -/
theorem isize_as_usize (x : Std.Isize) (h0 : 0 ≤ x.val) (h : x.val ≤ 2 ^ 16) :
    (IScalar.hcast .Usize x : Std.Usize).val = x.val.toNat := by
  have := (WP.spec_ok _).1 (IScalar.hcast_inBounds_spec .Usize x ⟨h0, by scalar_tac⟩)
  omega

/-- **`value_windows`**, as a run of bytes: the value's bytes `[s, s + 8)` that there are, of its
`18`, placed where they are in the eight. `hlo` keeps the run's end from being negative (the Rust
casts it to `usize`), `hhi` is for the arithmetic. -/
theorem value_windows_run (s : Std.Isize) (hlo : -8 < s.val) (hhi : s.val ≤ 2 ^ 16) :
    ∃ a, keccak.value_windows s = ok a ∧
      someWindows a = byteRun (max s.val 0).toNat (min (s.val + 8) 18).toNat
        (max s.val 0 - s.val).toNat := by
  obtain ⟨f, hf, hfv⟩ : ∃ f : Std.Isize, (if s > 0#isize then s else 0#isize) = f ∧
      f.val = max s.val 0 := ⟨_, rfl, by split <;> scalar_tac⟩
  have h18 : (UScalar.hcast .Isize keccak.VALUE_BYTES : Std.Isize).val = 18 :=
    ((WP.spec_ok _).1 (UScalar.hcast_inBounds_spec .Isize keccak.VALUE_BYTES (by
      unfold keccak.VALUE_BYTES; scalar_tac))).trans (by unfold keccak.VALUE_BYTES; rfl)
  have hfs : 0 ≤ f.val - s.val ∧ f.val - s.val ≤ 8 := by omega
  have h : keccak.value_windows s ⦃ a => someWindows a =
      byteRun (max s.val 0).toNat (min (s.val + 8) 18).toNat (max s.val 0 - s.val).toNat ⦄ := by
    unfold keccak.value_windows
    simp only [ite_ok, hf]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    obtain ⟨t, ht, htv⟩ : ∃ t : Std.Isize,
        (if i < i1 then i else UScalar.hcast .Isize keccak.VALUE_BYTES) = t ∧
        t.val = min (s.val + 8) 18 := ⟨_, rfl, by split <;> scalar_tac⟩
    rw [ht]
    step*
    obtain ⟨a, ha, hav⟩ := byte_windows_spec i2 i3 i5
      (by rw [i2_post, i3_post, isize_as_usize f (by omega) (by omega),
        isize_as_usize t (by omega) (by omega)]; omega)
      (by rw [i3_post, isize_as_usize t (by omega) (by omega)]; omega)
      (by rw [i5_post, isize_as_usize i4 (by omega) (by omega)]; omega)
    rw [ha]
    refine (WP.spec_ok _).2 ?_
    rw [hav, i2_post, i3_post, i5_post, isize_as_usize f (by omega) (by omega),
      isize_as_usize t (by omega) (by omega), isize_as_usize i4 (by omega) (by omega), i4_post,
      hfv, htv]
  exact exists_of_spec h

theorem value_windows_offsets : ∀ s ∈ windowOffsets, -8 < s ∧ s ≤ 2 ^ 16 ∧
    byteRun (max s 0).toNat (min (s + 8) 18).toNat (max s 0 - s).toNat = valueWindows s := by
  decide

/-- **`value_windows`**: the statement's `valueWindows`, at each offset of `WINDOW_OFFSETS`, the
offsets `OUTPUT_WINDOWS` calls it at. -/
theorem value_windows_spec (s : Std.Isize) (hs : s.val ∈ windowOffsets) :
    ∃ a, keccak.value_windows s = ok a ∧ someWindows a = valueWindows s.val := by
  obtain ⟨hlo, hhi, hrun⟩ := value_windows_offsets s.val hs
  obtain ⟨a, ha, hav⟩ := value_windows_run s hlo hhi
  exact ⟨a, ha, hav.trans hrun⟩

/-- `WINDOW_OFFSETS` holds the statement's `windowOffsets`. -/
theorem window_offsets_vals : keccak.WINDOW_OFFSETS.val.map (·.val) = windowOffsets := by
  unfold keccak.WINDOW_OFFSETS
  simp [windowOffsets]

theorem window_offsets_at (k : ℕ) (hk : k < 9) :
    (keccak.WINDOW_OFFSETS.val[k]!).val = windowOffsets.getD k 0 := by
  rw [← window_offsets_vals]
  simp [hk]

/-- Where the search for an offset stands at `k`: on it, or before it. -/
theorem window_offsets_search : ∀ s ∈ windowOffsets, ∀ k : Fin 9, k.val ≤ windowOffsets.idxOf s →
    (windowOffsets.getD k.val 0 = s → k.val = windowOffsets.idxOf s) ∧
    (windowOffsets.getD k.val 0 ≠ s → k.val + 1 ≤ windowOffsets.idxOf s) ∧
    windowOffsets.idxOf s < 9 ∧ s ≠ 0 ∧ s ≠ 8 ∧ s ≠ 16 := by
  decide

theorem window_word_body (s : Std.Isize) (hs : s.val ∈ windowOffsets) (k : Std.Usize)
    (hk : k.val ≤ windowOffsets.idxOf s.val) :
    keccak.window_word_loop.body s k ⦃ r => match r with
      | .cont k' => k'.val = k.val + 1 ∧ k'.val ≤ windowOffsets.idxOf s.val
      | .done k' => k'.val = windowOffsets.idxOf s.val ⦄ := by
  have hk9 : k.val < 9 := by
    have := (window_offsets_search s.val hs ⟨0, by omega⟩ (Nat.zero_le _)).2.2.1
    omega
  obtain ⟨hon, hoff, -⟩ := window_offsets_search s.val hs ⟨k.val, hk9⟩ hk
  have hat := window_offsets_at k.val hk9
  unfold keccak.window_word_loop.body
  step*
  · have hne : i.val ≠ s.val := by scalar_tac
    rw [i_post1, ← getElem!_pos, hat] at hne
    exact ⟨k1_post, by rw [k1_post]; exact hoff hne⟩
  · have he : i.val = s.val := by scalar_tac
    rw [i_post1, ← getElem!_pos, hat] at he
    exact hon he

theorem window_word_loop_spec (s : Std.Isize) (hs : s.val ∈ windowOffsets) :
    ∃ k, keccak.window_word_loop s 0#usize = ok k ∧ k.val = windowOffsets.idxOf s.val := by
  unfold keccak.window_word_loop
  refine loop_induct _ (fun k : Std.Usize ↦ k.val ≤ windowOffsets.idxOf s.val)
    (fun k : Std.Usize ↦ k.val = windowOffsets.idxOf s.val) (fun k ↦ 9 - k.val) ?_ 0#usize
    (Nat.zero_le _)
  intro k hk
  obtain ⟨r, hr, hpost⟩ := exists_of_spec (window_word_body s hs k hk)
  refine ⟨r, hr, ?_⟩
  have h9 := (window_offsets_search s.val hs ⟨0, by omega⟩ (Nat.zero_le _)).2.2.1
  cases r with
  | cont k' => exact ⟨hpost.2, by omega⟩
  | done k' => exact hpost

/-- **`window_word`**: the statement's `windowWord`, at the offsets it has a word for: `0`, `8`,
`16` and those of `WINDOW_OFFSETS`. (At any other the Rust's search runs off the table.) -/
theorem window_word_spec (s : Std.Isize)
    (hs : s.val = 0 ∨ s.val = 8 ∨ s.val = 16 ∨ s.val ∈ windowOffsets) :
    ∃ w, keccak.window_word s = ok w ∧ w.val = windowWord s.val := by
  unfold keccak.window_word
  split
  · next h => exact ⟨0#usize, rfl, by rw [h]; rfl⟩
  · next h => exact ⟨1#usize, rfl, by rw [h]; rfl⟩
  · next h => exact ⟨hash.STATE_LANES, rfl, by rw [h, STATE_LANES_eq]; rfl⟩
  · next h0 h8 h16 =>
    have hs' : s.val ∈ windowOffsets := by tauto
    obtain ⟨k, hk, hkv⟩ := window_word_loop_spec s hs'
    have h9 := (window_offsets_search s.val hs' ⟨0, by omega⟩ (Nat.zero_le _)).2.2.1
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_add 25#usize 1#usize (by scalar_tac)
    obtain ⟨w, hw, hwv⟩ := Multilinear.usize_add i k (by scalar_tac)
    refine ⟨w, ?_, ?_⟩
    · rw [STATE_LANES_eq]
      exact (bind_of_eq hk _).trans ((bind_of_eq hi _).trans hw)
    · rw [hwv, hiv, hkv, windowWord, ite_eq_right h0, ite_eq_right h8, ite_eq_right h16]
      rfl

end VerifierProofs.KeccakGkr
