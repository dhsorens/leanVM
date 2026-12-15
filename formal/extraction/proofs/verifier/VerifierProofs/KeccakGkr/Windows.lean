import VerifierProofs.KeccakGkr.WindowsTable

/-!
# The words' windows

`keccak.rs`'s tables of windows (`OUTPUT_WINDOWS`, `INPUT_WINDOWS`, built by `const` loops from
`byte_windows` and `value_windows`) against the statement's `outputWordWindows` and
`inputWordWindows` (`Statement/Verifier/Layout.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open Keccak256Proofs.Permutation (exists_of_spec loop_induct loop_cont loop_done)
open verifier

namespace VerifierProofs.KeccakGkr

/-! ## The output words -/

theorem outputWordWindows_length : ∀ w : Fin 35, (outputWordWindows w.val).length ≤ 2 := by
  decide

theorem windowOffsets_mem : ∀ k : Fin 9, windowOffsets.getD k.val 0 ∈ windowOffsets := by
  decide

theorem output_windows_body (t : keccak.WordWindows 35#usize 2#usize) (w : Std.Usize)
    (hw : w.val < 35) (hf : Filled t w.val outputWordWindows) :
    ∃ r, keccak.OUTPUT_WINDOWS_loop.body t w = ok r ∧
      ∃ t' w', r = .cont (t', w') ∧ w'.val = w.val + 1 ∧
        Filled t' (w.val + 1) outputWordWindows := by
  obtain ⟨w', hw', hw'v⟩ := Multilinear.usize_add w 1#usize (by scalar_tac)
  have hlen0 : rowLen t w.val = 0 := hf.2 _ le_rfl
  have hlen := outputWordWindows_length ⟨w.val, hw⟩
  unfold keccak.OUTPUT_WINDOWS_loop.body
  rust_steps [OUTPUT_WORDS_eq]
  rw [ite_eq_left (by scalar_tac : w < 35#usize)]
  simp only [STATE_LANES_eq]
  by_cases h25 : w.val < 25
  · have hL : outputWordWindows w.val = [toWindow ⟨w, 0#usize, 64#usize, 0#usize⟩] := by
      rw [outputWordWindows, ite_eq_left h25]
      rfl
    obtain ⟨t', ht', hp⟩ := push_spec t w ⟨w, 0#usize, 64#usize, 0#usize⟩ hw (by rw [hlen0]; decide)
    rw [ite_eq_left (by scalar_tac : w < 25#usize)]
    rust_steps [(bind_of_eq (window_spec w 0#usize 64#usize 0#usize) _).trans ht', hw']
    exact ⟨_, rfl, t', w', rfl, hw'v, hf.step (hL ▸ hp) hlen⟩
  rw [ite_eq_right (by scalar_tac : ¬w < 25#usize)]
  by_cases h25' : w.val = 25
  · have hL : outputWordWindows w.val = [toWindow ⟨2#usize, 0#usize, 16#usize, 0#usize⟩] := by
      rw [h25']
      rfl
    obtain ⟨t', ht', hp⟩ := push_spec t w ⟨2#usize, 0#usize, 16#usize, 0#usize⟩ hw
      (by rw [hlen0]; decide)
    rw [ite_eq_left ((UScalar.eq_equiv w 25#usize).2 h25')]
    unfold keccak.PIECE_LANE
    rust_steps [(bind_of_eq (window_spec 2#usize 0#usize 16#usize 0#usize) _).trans ht', hw']
    exact ⟨_, rfl, t', w', rfl, hw'v, hf.step (hL ▸ hp) hlen⟩
  · obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_sub w 25#usize (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_sub i1 1#usize (by scalar_tac)
    have hi29 : i2.val < 9 := by scalar_tac
    have hi3 := Keccak256Proofs.array_index_eq keccak.WINDOW_OFFSETS i2 hi29
    have hs : (keccak.WINDOW_OFFSETS.val[i2.val]!).val ∈ windowOffsets := by
      rw [window_offsets_at i2.val hi29]
      exact windowOffsets_mem ⟨i2.val, hi29⟩
    obtain ⟨a, ha, hav⟩ := value_windows_spec _ hs
    obtain ⟨t', ht', hp⟩ := push_all_spec t w a hw (by rw [hlen0]; rfl)
    have hL : outputWordWindows w.val = someWindows a := by
      rw [hav, window_offsets_at i2.val hi29, outputWordWindows, ite_eq_right h25,
        ite_eq_right h25']
      congr 2
      scalar_tac
    rw [ite_eq_right (fun h ↦ h25' ((UScalar.eq_equiv w 25#usize).1 h))]
    rust_steps [(bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq hi3 _).trans
      ((bind_of_eq ha _).trans ht'))), hw']
    exact ⟨_, rfl, t', w', rfl, hw'v, hf.step (hL ▸ hp) hlen⟩

theorem output_windows_done (t : keccak.WordWindows 35#usize 2#usize) (w : Std.Usize)
    (hw : 35 ≤ w.val) : keccak.OUTPUT_WINDOWS_loop.body t w = ok (.done t) := by
  unfold keccak.OUTPUT_WINDOWS_loop.body
  refine (bind_of_eq OUTPUT_WORDS_eq _).trans ?_
  rw [ite_eq_right (by scalar_tac : ¬w < 35#usize)]

/-- **`OUTPUT_WINDOWS`**: the table of the statement's `outputWordWindows`, each of its `35` words'
windows (`row`) the statement's, and no more than the two its array holds. -/
theorem output_windows_spec :
    ∃ t, keccak.OUTPUT_WINDOWS = ok t ∧ Filled t 35 outputWordWindows := by
  obtain ⟨z, hz, hzv⟩ := new_spec 35#usize 2#usize
  unfold keccak.OUTPUT_WINDOWS keccak.OUTPUT_WINDOWS_loop
  refine Library.bind_exists hz ?_
  refine loop_induct _
    (fun x : keccak.WordWindows 35#usize 2#usize × Std.Usize ↦
      x.2.val ≤ 35 ∧ Filled x.1 x.2.val outputWordWindows)
    (fun t ↦ Filled t 35 outputWordWindows) (fun x ↦ 35 - x.2.val) ?_ (z, 0#usize)
    ⟨Nat.zero_le _, Filled.zero hzv _⟩
  rintro ⟨t, w⟩ ⟨hw, hf⟩
  simp only at hw hf ⊢
  by_cases hlt : w.val < 35
  · obtain ⟨r, hr, t', w', rfl, hw', hf'⟩ := output_windows_body t w hlt hf
    exact ⟨_, hr, ⟨by simp only [hw']; omega, by simpa only [hw'] using hf'⟩,
      by simp only [hw']; omega⟩
  · refine ⟨.done t, output_windows_done t w (by omega), ?_⟩
    have : w.val = 35 := by omega
    simpa only [this] using hf

/-- **`output_word_windows`**: the statement's `outputWordWindows`, for a word there is. (Past the
last word the Rust indexes its table out of bounds.) -/
theorem output_word_windows_spec (w : Std.Usize) (hw : w.val < keccakOutputWords) :
    ∃ s : Slice keccak.Window, keccak.output_word_windows w = ok s ∧
      s.val.map toWindow = outputWordWindows w.val := by
  rw [keccakOutputWords_eq] at hw
  obtain ⟨t, ht, hf⟩ := output_windows_spec
  obtain ⟨s, hs, hsv⟩ := get_spec t w hw (hf.1 w.val hw).2
  exact ⟨s, (bind_of_eq ht _).trans hs, hsv.trans (hf.1 w.val hw).1⟩

/-! ## The input words -/

/-- The input words holding value bytes, as runs of input bytes: `VALUE_WORDS`, in the order of the
statement's `iwLo16In7`, `iwLo32In9`, `iwW58`, `iwW66`, `iwW74`. -/
def valueRuns : List (ℕ × ℕ) := [(56, 58), (72, 76), (58, 66), (66, 74), (74, 76)]

/-- `VALUE_WORDS`: the five runs. -/
theorem VALUE_WORDS_eq : keccak.VALUE_WORDS = ok (Array.make 5#usize [(56#usize, 58#usize),
    (72#usize, 76#usize), (58#usize, 66#usize), (66#usize, 74#usize), (74#usize, 76#usize)]) := by
  have hat : keccak.VALUE_AT = ok (Array.make 2#usize [40#usize, 58#usize]) := by
    have h : 40#usize + 18#usize = ok 58#usize := usize_ok_of_val _ (by step*)
    unfold keccak.VALUE_AT keccak.VALUE_BYTES
    exact bind_of_eq h _
  have h1 : (Array.make 2#usize [40#usize, 58#usize]).index_usize 1#usize = ok 58#usize := rfl
  have h0 : (Array.make 2#usize [40#usize, 58#usize]).index_usize 0#usize = ok 40#usize := rfl
  have he : 58#usize + 18#usize = ok 76#usize := usize_ok_of_val _ (by step*)
  have h56 : 40#usize + 16#usize = ok 56#usize := usize_ok_of_val _ (by step*)
  have h9 : 76#usize / 8#usize = ok 9#usize := usize_ok_of_val _ (by step*)
  have h72 : 9#usize * 8#usize = ok 72#usize := usize_ok_of_val _ (by step*)
  have h66 : 58#usize + 8#usize = ok 66#usize := usize_ok_of_val _ (by step*)
  have h74 : 58#usize + 16#usize = ok 74#usize := usize_ok_of_val _ (by step*)
  unfold keccak.VALUE_WORDS keccak.VALUE_BYTES
  rw [hat]
  simp only [Aeneas.Std.bind_ok, h1, h0, he, h56, h9, h72, h66, h74]

/-- `IW_FILL_LO`: the statement's `iwFillLo`. -/
theorem IW_FILL_LO_eq : keccak.IW_FILL_LO = ok 18#usize := by
  unfold keccak.IW_FILL_LO layout.KECCAK_FLAGS
  rw [VALUE_WORDS_eq]
  exact (bind_of_eq (v := Array.make 5#usize _) rfl _).trans
    ((bind_of_eq (v := Std.Array.to_slice _) rfl _).trans
      ((bind_of_eq (Library.slice_len _) _).trans (usize_ok_of_val _ (by
        have h5 : (Std.Array.to_slice (Array.make 5#usize [(56#usize, 58#usize),
          (72#usize, 76#usize), (58#usize, 66#usize), (66#usize, 74#usize),
          (74#usize, 76#usize)])).len.val = 5 := by simp
        step*))))

theorem value_words_at (i : Std.Usize) (hi : i.val < 5) :
    ∃ p : Std.Usize × Std.Usize, (Array.make 5#usize [(56#usize, 58#usize),
      (72#usize, 76#usize), (58#usize, 66#usize), (66#usize, 74#usize),
      (74#usize, 76#usize)]).index_usize i = ok p ∧
      (p.1.val, p.2.val) = valueRuns.getD i.val (0, 0) := by
  refine ⟨_, Keccak256Proofs.array_index_eq _ i hi, ?_⟩
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases this with h | h | h | h | h <;> rw [h] <;> rfl

theorem INPUT_WORDS_count : keccak.INPUT_WORDS = ok 21#usize := by
  unfold keccak.INPUT_WORDS
  exact (bind_of_eq IW_FILL_LO_eq _).trans (usize_ok_of_val _ (by step*))

theorem inputWordWindows_length : ∀ v : Fin 21, (inputWordWindows v.val).length ≤ 2 := by
  decide

/-- Each run of `VALUE_WORDS` is over at most two lanes, and its windows are the statement's. -/
theorem valueRuns_windows : ∀ k : Fin 5,
    (valueRuns.getD k.val (0, 0)).2 ≤ ((valueRuns.getD k.val (0, 0)).1 / 8 + 2) * 8 ∧
    (valueRuns.getD k.val (0, 0)).2 ≤ 2 ^ 16 ∧
    byteRun (valueRuns.getD k.val (0, 0)).1 (valueRuns.getD k.val (0, 0)).2 0 =
      inputWordWindows (13 + k.val) := by
  decide

theorem inputWordWindows_fill : ∀ k : Fin 3,
    inputWordWindows (18 + k.val) = [⟨53, 0, 16 * (k.val + 1), 0⟩] := by
  decide

theorem input_windows_body (t : keccak.WordWindows 21#usize 2#usize) (v : Std.Usize)
    (hv : v.val < 21) (hf : Filled t v.val inputWordWindows) :
    ∃ r, keccak.INPUT_WINDOWS_loop.body t v = ok r ∧
      ∃ t' v', r = .cont (t', v') ∧ v'.val = v.val + 1 ∧
        Filled t' (v.val + 1) inputWordWindows := by
  obtain ⟨v', hv', hv'v⟩ := Multilinear.usize_add v 1#usize (by scalar_tac)
  have hlen0 : rowLen t v.val = 0 := hf.2 _ le_rfl
  have hlen := inputWordWindows_length ⟨v.val, hv⟩
  unfold keccak.INPUT_WINDOWS_loop.body
  rust_steps [INPUT_WORDS_count]
  rw [ite_eq_left (by scalar_tac : v < 21#usize)]
  unfold layout.KECCAK_FLAGS
  by_cases h13 : v.val < 13
  · have hL : inputWordWindows v.val = [toWindow ⟨52#usize, v, 1#usize, 0#usize⟩] := by
      rw [inputWordWindows, ite_eq_left (show v.val < keccakFlagCount from h13), flagSlot_eq]
      rfl
    obtain ⟨t', ht', hp⟩ := push_spec t v ⟨52#usize, v, 1#usize, 0#usize⟩ hv
      (by rw [hlen0]; decide)
    rw [ite_eq_left (by scalar_tac : v < 13#usize)]
    rust_steps [(bind_of_eq FLAG_SLOT_eq _).trans
      ((bind_of_eq (window_spec 52#usize v 1#usize 0#usize) _).trans ht'), hv']
    exact ⟨_, rfl, t', v', rfl, hv'v, hf.step (hL ▸ hp) hlen⟩
  rw [ite_eq_right (by scalar_tac : ¬v < 13#usize)]
  by_cases h18 : v.val < 18
  · obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_sub v 13#usize (by scalar_tac)
    have hi25 : i2.val < 5 := by scalar_tac
    obtain ⟨⟨«from», «to»⟩, hp, hpv⟩ := value_words_at i2 hi25
    obtain ⟨hrun, hto, hwin⟩ := valueRuns_windows ⟨i2.val, hi25⟩
    rw [← hpv] at hrun hto hwin
    obtain ⟨a, ha, hav⟩ := byte_windows_spec «from» «to» 0#usize hrun hto (by decide)
    obtain ⟨t', ht', hp'⟩ := push_all_spec t v a hv (by rw [hlen0]; rfl)
    have hL : inputWordWindows v.val = someWindows a := by
      rw [hav]
      refine Eq.trans ?_ hwin.symm
      congr 1
      scalar_tac
    refine Library.bind_exists ((bind_of_eq IW_FILL_LO_eq _).trans (?_ : _ = ok t')) ?_
    · rw [ite_eq_left (by scalar_tac : v < 18#usize)]
      exact (bind_of_eq VALUE_WORDS_eq _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq hp _).trans
        ((bind_of_eq ha _).trans ht')))
    rust_steps [hv']
    exact ⟨_, rfl, t', v', rfl, hv'v, hf.step (hL ▸ hp') hlen⟩
  · obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_sub v 18#usize (by scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_add i2 1#usize (by scalar_tac)
    obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_mul 16#usize i3 (by scalar_tac)
    have hL : inputWordWindows v.val = [toWindow ⟨53#usize, 0#usize, i4, 0#usize⟩] := by
      have := inputWordWindows_fill ⟨i2.val, by scalar_tac⟩
      rw [show 18 + i2.val = v.val by scalar_tac] at this
      rw [this, toWindow, hi4v, hi3v]
      rfl
    obtain ⟨t', ht', hp⟩ := push_spec t v ⟨53#usize, 0#usize, i4, 0#usize⟩ hv
      (by rw [hlen0]; decide)
    refine Library.bind_exists ((bind_of_eq IW_FILL_LO_eq _).trans (?_ : _ = ok t')) ?_
    · rw [ite_eq_right (by scalar_tac : ¬v < 18#usize)]
      exact (bind_of_eq hi2 _).trans ((bind_of_eq hi3 _).trans ((bind_of_eq hi4 _).trans
        ((bind_of_eq FILL_SLOT_eq _).trans
          ((bind_of_eq (window_spec 53#usize 0#usize i4 0#usize) _).trans ht'))))
    rust_steps [hv']
    exact ⟨_, rfl, t', v', rfl, hv'v, hf.step (hL ▸ hp) hlen⟩

theorem input_windows_done (t : keccak.WordWindows 21#usize 2#usize) (v : Std.Usize)
    (hv : 21 ≤ v.val) : keccak.INPUT_WINDOWS_loop.body t v = ok (.done t) := by
  unfold keccak.INPUT_WINDOWS_loop.body
  refine (bind_of_eq INPUT_WORDS_count _).trans ?_
  rw [ite_eq_right (by scalar_tac : ¬v < 21#usize)]

/-- **`INPUT_WINDOWS`**: the table of the statement's `inputWordWindows`, each of its `21` words'
windows (`row`) the statement's, and no more than the two its array holds. -/
theorem input_windows_spec :
    ∃ t, keccak.INPUT_WINDOWS = ok t ∧ Filled t 21 inputWordWindows := by
  obtain ⟨z, hz, hzv⟩ := new_spec 21#usize 2#usize
  unfold keccak.INPUT_WINDOWS keccak.INPUT_WINDOWS_loop
  refine Library.bind_exists hz ?_
  refine loop_induct _
    (fun x : keccak.WordWindows 21#usize 2#usize × Std.Usize ↦
      x.2.val ≤ 21 ∧ Filled x.1 x.2.val inputWordWindows)
    (fun t ↦ Filled t 21 inputWordWindows) (fun x ↦ 21 - x.2.val) ?_ (z, 0#usize)
    ⟨Nat.zero_le _, Filled.zero hzv _⟩
  rintro ⟨t, v⟩ ⟨hv, hf⟩
  simp only at hv hf ⊢
  by_cases hlt : v.val < 21
  · obtain ⟨r, hr, t', v', rfl, hv', hf'⟩ := input_windows_body t v hlt hf
    exact ⟨_, hr, ⟨by simp only [hv']; omega, by simpa only [hv'] using hf'⟩,
      by simp only [hv']; omega⟩
  · refine ⟨.done t, input_windows_done t v (by omega), ?_⟩
    have : v.val = 21 := by omega
    simpa only [this] using hf

/-- **`input_word_windows`**: the statement's `inputWordWindows`, for a word there is. -/
theorem input_word_windows_spec (v : Std.Usize) (hv : v.val < keccakInputWords) :
    ∃ s : Slice keccak.Window, keccak.input_word_windows v = ok s ∧
      s.val.map toWindow = inputWordWindows v.val := by
  rw [keccakInputWords_eq] at hv
  obtain ⟨t, ht, hf⟩ := input_windows_spec
  obtain ⟨s, hs, hsv⟩ := get_spec t v hv (hf.1 v.val hv).2
  exact ⟨s, (bind_of_eq ht _).trans hs, hsv.trans (hf.1 v.val hv).1⟩

/-! ## The input word of a run -/

/-- Where the search for a run stands at `k`: on it, or before it. -/
theorem valueRuns_search : ∀ r ∈ valueRuns, ∀ k : Fin 5, k.val ≤ valueRuns.idxOf r →
    (valueRuns.getD k.val (0, 0) = r → k.val = valueRuns.idxOf r) ∧
    (valueRuns.getD k.val (0, 0) ≠ r → k.val + 1 ≤ valueRuns.idxOf r) ∧
    valueRuns.idxOf r < 5 := by
  decide

theorem value_word_body («from» «to» : Std.Usize) (hr : («from».val, «to».val) ∈ valueRuns)
    (k : Std.Usize) (hk : k.val ≤ valueRuns.idxOf («from».val, «to».val)) :
    keccak.value_word_loop.body «from» «to» k ⦃ r => match r with
      | .cont k' => k'.val = k.val + 1 ∧ k'.val ≤ valueRuns.idxOf («from».val, «to».val)
      | .done k' => k'.val = valueRuns.idxOf («from».val, «to».val) ⦄ := by
  have hk5 : k.val < 5 := by
    have := (valueRuns_search _ hr ⟨0, by omega⟩ (Nat.zero_le _)).2.2
    omega
  obtain ⟨hon, hoff, -⟩ := valueRuns_search _ hr ⟨k.val, hk5⟩ hk
  obtain ⟨⟨f, t⟩, hp, hpv⟩ := value_words_at k hk5
  rw [← hpv] at hon hoff
  unfold keccak.value_word_loop.body
  rw [VALUE_WORDS_eq]
  simp only [Aeneas.Std.bind_ok, hp]
  step*

/-- **`value_word`**: the input word holding input bytes `[from, to)`, for the five runs of
`VALUE_WORDS` (`hr`): the flags' count plus the run's place, so the statement's `iwLo16In7`,
`iwLo32In9`, `iwW58`, `iwW66`, `iwW74` in the order of `valueRuns`. (At any other run the Rust's
search runs off the table.) -/
theorem value_word_spec («from» «to» : Std.Usize) (hr : («from».val, «to».val) ∈ valueRuns) :
    ∃ w, keccak.value_word «from» «to» = ok w ∧
      w.val = keccakFlagCount + valueRuns.idxOf («from».val, «to».val) := by
  have h5 := (valueRuns_search _ hr ⟨0, by omega⟩ (Nat.zero_le _)).2.2
  obtain ⟨k, hk, hkv⟩ : ∃ k, keccak.value_word_loop «from» «to» 0#usize = ok k ∧
      k.val = valueRuns.idxOf («from».val, «to».val) := by
    unfold keccak.value_word_loop
    refine loop_induct _ (fun k : Std.Usize ↦ k.val ≤ valueRuns.idxOf («from».val, «to».val))
      (fun k : Std.Usize ↦ k.val = valueRuns.idxOf («from».val, «to».val)) (fun k ↦ 5 - k.val) ?_
      0#usize (Nat.zero_le _)
    intro k hk
    obtain ⟨r, hr', hpost⟩ := exists_of_spec (value_word_body «from» «to» hr k hk)
    refine ⟨r, hr', ?_⟩
    cases r with
    | cont k' => exact ⟨hpost.2, by omega⟩
    | done k' => exact hpost
  obtain ⟨w, hw, hwv⟩ := Multilinear.usize_add 13#usize k (by scalar_tac)
  refine ⟨w, ?_, by rw [hwv, hkv]; rfl⟩
  unfold keccak.value_word layout.KECCAK_FLAGS
  exact (bind_of_eq hk _).trans hw

/-- The runs' words are the statement's, by name. -/
theorem valueRuns_words :
    keccakFlagCount + valueRuns.idxOf (56, 58) = iwLo16In7 ∧
    keccakFlagCount + valueRuns.idxOf (72, 76) = iwLo32In9 ∧
    keccakFlagCount + valueRuns.idxOf (58, 66) = iwW58 ∧
    keccakFlagCount + valueRuns.idxOf (66, 74) = iwW66 ∧
    keccakFlagCount + valueRuns.idxOf (74, 76) = iwW74 := by
  decide

end VerifierProofs.KeccakGkr
