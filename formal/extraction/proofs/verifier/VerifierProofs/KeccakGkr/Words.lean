import VerifierProofs.KeccakGkr.Windows
import VerifierProofs.Hash

/-!
# The words of windows

`keccak.rs`'s `word_of`, `output_words` and `input_words` against the statement's `wordOf`,
`outputWords` and `inputWords` (`Statement/Verifier/Layout.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open Keccak256Proofs.Permutation (exists_of_spec)
open verifier

namespace VerifierProofs.KeccakGkr

/-- What `wordOf` adds for a window over a slot holding `x`. -/
def windowBits (acc x : UInt64) (w : Window) : UInt64 :=
  let bits := x >>> w.fromBit.toUInt64
  let bits := if w.len < 64 then bits &&& (((1 : UInt64) <<< w.len.toUInt64) - 1) else bits
  acc ^^^ (bits <<< w.toBit.toUInt64)

theorem shr_lane (b : BitVec 64) (n : ℕ) (h : n < 64) :
    UInt64.ofBitVec b >>> n.toUInt64 = UInt64.ofBitVec (b >>> n) := by
  apply UInt64.toBitVec_inj.mp
  have h1 : n % 64 = n := by omega
  have h0 : n % 18446744073709551616 = n := by omega
  simp [h1, h0]

theorem shl_lane (b : BitVec 64) (n : ℕ) (h : n < 64) :
    UInt64.ofBitVec b <<< n.toUInt64 = UInt64.ofBitVec (b <<< n) := by
  apply UInt64.toBitVec_inj.mp
  have h1 : n % 64 = n := by omega
  have h0 : n % 18446744073709551616 = n := by omega
  simp [h1, h0]

theorem mask_lane (n : ℕ) (h : n < 64) :
    ((1 : UInt64) <<< n.toUInt64) - 1 = UInt64.ofBitVec ((1#64 <<< n) - 1#64) := by
  rw [show (1 : UInt64) = UInt64.ofBitVec 1#64 from rfl, shl_lane _ _ h]
  rfl

theorem windowBits_eq (acc x : BitVec 64) (s f l t : ℕ) (hf : f < 64) (ht : t < 64) :
    windowBits (UInt64.ofBitVec acc) (UInt64.ofBitVec x) ⟨s, f, l, t⟩ =
      UInt64.ofBitVec (acc ^^^
        ((if l < 64 then (x >>> f) &&& ((1#64 <<< l) - 1#64) else x >>> f) <<< t)) := by
  unfold windowBits
  simp only [shr_lane _ _ hf]
  split_ifs with hl
  · rw [mask_lane _ hl, show UInt64.ofBitVec (x >>> f) &&& UInt64.ofBitVec (1#64 <<< l - 1#64) =
      UInt64.ofBitVec ((x >>> f) &&& (1#64 <<< l - 1#64)) from rfl, shl_lane _ _ ht]
    rfl
  · rw [shl_lane _ _ ht]
    rfl

theorem window_bits {γ : Type} (c : γ) (acc v : Std.U64) (w : keccak.Window)
    (hfrom : w.from.val < 64) (hto : w.to.val < 64) :
    (do
      let bits ← v >>> w.from
      let bits1 ←
        if w.len < 64#usize
        then do
             let i1 ← 1#u64 <<< w.len
             let i2 ← i1 - 1#u64
             ok (bits &&& i2)
        else ok bits
      let i1 ← bits1 <<< w.to
      let i2 ← lift (acc ^^^ i1)
      ok (i2, c)) ⦃ r => r.2 = c ∧ lane r.1 = windowBits (lane acc) (lane v) (toWindow w) ⦄ := by
  step as ⟨bits, _, hbits, _⟩
  split
  · next hlt =>
    have hlen : w.len.val < 64 := by scalar_tac
    obtain ⟨m, hm, hmbv, hmv⟩ : ∃ m : Std.U64, 1#u64 <<< w.len = ok m ∧
        m.bv = 1#64 <<< w.len.val ∧ m.val = 2 ^ w.len.val := by
      have : 1#u64 <<< w.len ⦃ m => m.bv = 1#64 <<< w.len.val ∧ m.val = 2 ^ w.len.val ⦄ := by
        step*
        refine ⟨m_post1, ?_⟩
        rw [m_post, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (by
          have := Nat.pow_lt_pow_right Nat.one_lt_two hlen
          scalar_tac)
      exact exists_of_spec this
    have hpos := Nat.one_le_two_pow (n := w.len.val)
    simp only [hm, Aeneas.Std.bind_ok]
    step*
    have hmask : (x.bv : BitVec 64) = m.bv - 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have h1 : x.bv.toNat = m.bv.toNat - 1 := x_post
      have h2 : 1 ≤ m.val := x_post1
      have h3 : m.val < 18446744073709551616 := m.bv.isLt
      rw [BitVec.toNat_sub, h1]
      simp
      omega
    rw [lane, lane, lane, toWindow, windowBits_eq _ _ _ _ _ _ hfrom hto, ite_eq_left hlen]
    have e1 : (i2.bv : BitVec 64) = acc.bv ^^^ i1.bv := i2_post1
    have e2 : (i1.bv : BitVec 64) = (bits.bv &&& x.bv) <<< w.to.val := i1_post1
    have e3 : (bits.bv : BitVec 64) = v.bv >>> w.from.val := hbits
    have e4 : (m.bv : BitVec 64) = 1#64 <<< w.len.val := hmbv
    exact congrArg UInt64.ofBitVec (by rw [e1, e2, e3, hmask, e4])
  · step*
    rw [lane, lane, lane, toWindow, windowBits_eq _ _ _ _ _ _ hfrom hto,
      ite_eq_right (by scalar_tac : ¬w.len.val < 64)]
    have e1 : (i2.bv : BitVec 64) = acc.bv ^^^ i1.bv := i2_post1
    have e2 : (i1.bv : BitVec 64) = bits.bv <<< w.to.val := i1_post1
    have e3 : (bits.bv : BitVec 64) = v.bv >>> w.from.val := hbits
    exact congrArg UInt64.ofBitVec (by rw [e1, e2, e3])

theorem wordOf_eq (l : List Window) (g : ℕ → UInt64) :
    wordOf l g = l.foldl (fun acc w ↦ windowBits acc (g w.slot) w) 0 := rfl

/-- **`word_of`**, over a slice of windows: the statement's `wordOf` over the slots `g`. `hcall`
says the closure returns slot `g`'s lanes at the windows' slots, `hbits` that each window starts
and is placed within a lane (the Rust shifts by both). -/
theorem word_of_spec {T2 : Type} (finst : core.ops.function.Fn T2 Std.Usize Std.U64) (slots : T2)
    (g : ℕ → UInt64) (s : Slice keccak.Window)
    (hcall : ∀ w ∈ s.val, ∃ v, finst.call slots w.slot = ok v ∧ lane v = g w.slot.val)
    (hbits : ∀ w ∈ s.val, w.from.val < 64 ∧ w.to.val < 64) :
    ∃ r, keccak.word_of
        (core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter keccak.Window)
        finst s slots = ok r ∧
      lane r = wordOf (s.val.map toWindow) g := by
  unfold keccak.word_of
  rust_steps [Library.slice_into_iter s]
  obtain ⟨r, hr, -, hrv⟩ := Library.fold_list
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT keccak.Window)
    (keccak.word_of.closure.Insts.CoreOpsFunctionFnMutPairU64Shared1WindowU64
      (core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter keccak.Window) finst)
    slots Library.sliceRep Eq
    (fun it h ↦ ⟨it, Library.sliceRep_nil it h⟩)
    (fun it x xs hrep ↦ by
      obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs hrep
      exact ⟨x, it', hnext, rfl, hrep'⟩)
    (fun l acc ↦ (∀ w ∈ l, w ∈ s.val) ∧
      (l.map toWindow).foldl (fun acc w ↦ windowBits acc (g w.slot) w) (lane acc) =
        wordOf (s.val.map toWindow) g)
    (by
      rintro w x rest acc rfl ⟨hmem, hinv⟩
      have hw := hmem w List.mem_cons_self
      obtain ⟨v, hv, hvg⟩ := hcall w hw
      obtain ⟨r, hr, hc, hrv⟩ := exists_of_spec
        (window_bits slots acc v w (hbits w hw).1 (hbits w hw).2)
      obtain ⟨acc', c⟩ := r
      simp only at hc hrv
      subst hc
      refine ⟨acc', (bind_of_eq hv _).trans hr, fun w' h ↦ hmem w' (List.mem_cons_of_mem _ h), ?_⟩
      rw [← hinv, List.map_cons, List.foldl_cons, hrv, hvg]
      rfl)
    s.val s 0#u64 rfl ⟨fun _ h ↦ h, rfl⟩
  exact ⟨r, hr, hrv⟩

/-- An array of lanes that holds, word by word, what `f` gives is the list of `f`'s values. -/
theorem lanes_eq_map {N : Std.Usize} (a : Array Std.U64 N) (f : ℕ → UInt64)
    (h : ∀ n < N.val, lane a.val[n]! = f n) : a.val.map lane = (List.range N.val).map f := by
  have hlen : a.val.length = N.val := a.property
  refine List.ext_getElem (by simp [hlen]) fun n h1 h2 ↦ ?_
  have hn : n < N.val := by simpa [hlen] using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← h n hn,
    getElem!_pos a.val n (by omega)]

/-- The output words' windows are over the state's lanes, each within a lane. -/
theorem outputWordWindows_bits : ∀ w : Fin 35, ∀ win ∈ outputWordWindows w.val,
    win.slot < 25 ∧ win.fromBit < 64 ∧ win.toBit < 64 := by
  decide

/-- **`output_words`**: the statement's `outputWords` of the state the array holds. -/
theorem output_words_spec (output : Array Std.U64 25#usize) :
    ∃ a, keccak.output_words output = ok a ∧ a.val.map lane = outputWords (toState output) := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.from_fn_pred 35#usize
    keccak.output_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 output
    (fun n r ↦ lane r = wordOf (outputWordWindows n) (Keccak.lane (toState output))) (by
      intro w hw
      have hw35 : w.val < 35 := hw
      obtain ⟨s, hs, hsv⟩ := output_word_windows_spec w (by rw [keccakOutputWords_eq]; exact hw35)
      have hwin : ∀ win ∈ s.val, win.slot.val < 25 ∧ win.from.val < 64 ∧ win.to.val < 64 :=
        fun win hmem ↦ outputWordWindows_bits ⟨w.val, hw35⟩ (toWindow win)
          (hsv ▸ List.mem_map_of_mem hmem)
      obtain ⟨r, hr, hrv⟩ := word_of_spec
        keccak.output_words.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 output
        (Keccak.lane (toState output)) s
        (fun win hmem ↦ ⟨_, Keccak256Proofs.array_index_eq output win.slot (hwin win hmem).1,
          (Hash.lane_toState output _ (hwin win hmem).1).symm⟩)
        (fun win hmem ↦ (hwin win hmem).2)
      exact ⟨r, (bind_of_eq hs _).trans ((bind_of_eq hr _).trans rfl), hsv ▸ hrv⟩)
  exact ⟨a, ha, lanes_eq_map a _ hav⟩

/-- The input words' windows are over the state's lanes, the flag word or `fill1`, each within a
lane. -/
theorem inputWordWindows_bits : ∀ v : Fin 21, ∀ win ∈ inputWordWindows v.val,
    (win.slot = 52 ∨ win.slot = 53 ∨ win.slot < 25) ∧ win.fromBit < 64 ∧ win.toBit < 64 := by
  decide

/-- The slots the input words read: `q_keccak`'s flag word, `fill1`, or a lane. -/
theorem input_slot (lanes : Array Std.U64 25#usize) (flags fill1 : Std.U64) (slot : Std.Usize)
    (h : slot.val = 52 ∨ slot.val = 53 ∨ slot.val < 25) :
    ∃ v, keccak.input_words.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
        (flags, fill1, lanes) slot = ok v ∧
      lane v = (if slot.val = flagSlot then lane flags else if slot.val = fillSlot then lane fill1
        else Keccak.lane (toState lanes) slot.val) := by
  unfold keccak.input_words.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
  rw [flagSlot_eq, fillSlot_eq]
  split
  · next h52 => exact ⟨flags, rfl, by rw [ite_eq_left h52]⟩
  · next h53 => exact ⟨fill1, rfl, by rw [h53]; rfl⟩
  · next h52 h53 =>
    have h25 : slot.val < 25 := by tauto
    exact ⟨_, Keccak256Proofs.array_index_eq lanes slot h25, by
      rw [ite_eq_right h52, ite_eq_right h53, Hash.lane_toState lanes _ h25]⟩

/-- **`input_words`**: the statement's `inputWords` of the state the array holds, the flag word
and `fill1`. -/
theorem input_words_spec (lanes : Array Std.U64 25#usize) (flags fill1 : Std.U64) :
    ∃ a, keccak.input_words lanes flags fill1 = ok a ∧
      a.val.map lane = inputWords (toState lanes) (lane flags) (lane fill1) := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.from_fn_pred 21#usize
    keccak.input_words.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (flags, fill1, lanes)
    (fun n r ↦ lane r = wordOf (inputWordWindows n) fun s ↦
      if s = flagSlot then lane flags else if s = fillSlot then lane fill1
      else Keccak.lane (toState lanes) s) (by
      intro v hv
      have hv21 : v.val < 21 := hv
      obtain ⟨s, hs, hsv⟩ := input_word_windows_spec v (by rw [keccakInputWords_eq]; exact hv21)
      have hwin : ∀ win ∈ s.val, (win.slot.val = 52 ∨ win.slot.val = 53 ∨ win.slot.val < 25) ∧
          win.from.val < 64 ∧ win.to.val < 64 :=
        fun win hmem ↦ inputWordWindows_bits ⟨v.val, hv21⟩ (toWindow win)
          (hsv ▸ List.mem_map_of_mem hmem)
      obtain ⟨r, hr, hrv⟩ := word_of_spec
        keccak.input_words.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 (flags, fill1, lanes)
        (fun s ↦ if s = flagSlot then lane flags else if s = fillSlot then lane fill1
          else Keccak.lane (toState lanes) s) s
        (fun win hmem ↦ input_slot lanes flags fill1 win.slot (hwin win hmem).1)
        (fun win hmem ↦ (hwin win hmem).2)
      exact ⟨r, (bind_of_eq hs _).trans ((bind_of_eq hr _).trans rfl), hsv ▸ hrv⟩)
  exact ⟨a, ha, lanes_eq_map a _ hav⟩

end VerifierProofs.KeccakGkr
