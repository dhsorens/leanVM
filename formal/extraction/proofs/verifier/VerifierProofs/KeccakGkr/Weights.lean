import VerifierProofs.KeccakGkr.Windows
import VerifierProofs.KeccakGkr.WeightsModel
import VerifierProofs.Whir.Queries
import VerifierProofs.Whir.Stack
import VerifierProofs.Layout.Slot

/-!
# The opening's weights

`weights_of`, `output_weights`, `input_weights` and `input_slice_weights` against the statement's
`keccakOutputWeights` and `keccakInputSliceWeights`.

`weights_of` is the statement's own accumulation, in its order (`wordWeights`,
`WeightsModel.lean`): `output_weights` is `keccakOutputWeights` step for step. The statement has no
name for the input's weights; `input_slice_weights` sums them slot by slot where the statement
adds each window's bits at their slice, which is the same sum in another order
(`inputSlice_getElem?`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

/-! ## Library -/

/-- `&mut a[i]` within the array: the entry, and the array with it replaced. -/
theorem array_index_mut {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < N.val) :
    ∃ x back, Array.index_mut_usize a i = ok (x, back) ∧ a.val[i.val]? = some x ∧
      ∀ y, (back y).val = a.val.set i.val y := by
  have hs : Array.index_mut_usize a i ⦃ r => a.val[i.val]? = some r.1 ∧ r.2 = a.set i ⦄ := by
    step*
    simp_all
  obtain ⟨⟨x, back⟩, hx, hxv, hback⟩ := WP.spec_imp_exists hs
  exact ⟨x, back, hx, hxv, fun y ↦ by simp at hback; simp [hback]⟩

/-- `a.div_ceil(64)` of a multiple of `64`. -/
theorem div_ceil_64 (a : Std.Usize) (k : ℕ) (h : a.val = 64 * k) :
    ∃ c : Std.Usize, core.num.Usize.div_ceil a 64#usize = ok c ∧ c.val = k := by
  unfold core.num.Usize.div_ceil
  have hs : (do
      let d ← a / 64#usize
      let r ← a % 64#usize
      if r > 0#usize then d + 1#usize else ok d) ⦃ c => c.val = k ⦄ := by
    step*
  exact WP.spec_imp_exists hs

/-- An entry of a list of scalars, as the statement reads it. -/
theorem map_toE_getD (l : List field.E) (i : ℕ) (x : field.E) (h : l[i]? = some x) :
    (l.map toE).getD i 0 = toE x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem take_min_length {α : Type} (l : List α) (n : ℕ) :
    l.take (min l.length n) = l.take n := by
  rcases Nat.le_total l.length n with h | h
  · rw [Nat.min_eq_left h, List.take_of_length_le le_rfl, List.take_of_length_le h]
  · rw [Nat.min_eq_right h]

/-! ## `weights_of` -/

/-- The windows of word `w`: the input's or the output's, as `weights_of` chooses. -/
def windowsOf (input : Bool) (w : ℕ) : List Window :=
  if input then inputWordWindows w else outputWordWindows w

theorem windowsOf_false : windowsOf false = outputWordWindows := rfl

theorem windowsOf_true : windowsOf true = inputWordWindows := rfl

/-- The innermost loop of `weights_of`: a window's bits (`addBits`). -/
theorem weights_of_bits (words : Slice field.E) (w slot «from» n toB : Std.Usize)
    (weights : Slice field.E) (x : field.E) (acc : Array E) (hw : words.val[w.val]? = some x)
    (hfit : 64 * slot.val + «from».val + n.val ≤ acc.size) (hto : toB.val + n.val ≤ 64)
    (hacc : toEs weights = acc.toList) :
    ∃ weights' : Slice field.E,
      keccak.weights_of_loop0_loop0_loop0 { start := 0#usize, «end» := n } words weights w slot
        «from» toB = ok weights' ∧
      toEs weights' =
        (addBits (toE x) ⟨slot.val, «from».val, n.val, toB.val⟩ n.val acc).toList := by
  unfold keccak.weights_of_loop0_loop0_loop0
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ n
    (fun k (o : Slice field.E) ↦
      toEs o = (addBits (toE x) ⟨slot.val, «from».val, n.val, toB.val⟩ k acc).toList)
    _ ?_ ?_ 0#usize weights (by simp) (by simpa [addBits] using hacc)
  · rintro k o hk hinv
    exact ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge k n hk.ge) _).trans rfl, by
      rw [hinv, hk]⟩
  · rintro k o hk hinv
    have hlen : o.val.length = acc.size := by
      have h : (o.val.map toE).length = _ := congrArg List.length hinv
      rw [List.length_map] at h
      exact h.trans (by rw [Array.length_toList, addBits_size])
    have hmax : o.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k n hk
    obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_mul 64#usize slot (by scalar_tac)
    obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_add i3 «from» (by scalar_tac)
    obtain ⟨i5, hi5, hi5v⟩ := Multilinear.usize_add i4 k (by scalar_tac)
    have hi5' : i5.val = 64 * slot.val + «from».val + k.val := by scalar_tac
    obtain ⟨e, back, hback, hev, hbackv⟩ := Library.vec_index_mut o i5 (by
      show i5.val < o.val.length
      omega)
    obtain ⟨e1, he1, he1v⟩ := Library.slice_index words w (List.getElem?_eq_some_iff.1 hw).1
    obtain rfl : x = e1 := Option.some.inj (hw.symm.trans he1v)
    obtain ⟨i6, hi6, hi6v⟩ := Multilinear.usize_add toB k (by scalar_tac)
    obtain ⟨i7, hi7, hi7v⟩ := Multilinear.u64_shl_one i6 (by omega)
    obtain ⟨e2, he2, he2v⟩ := E.mulK_spec x i7
    obtain ⟨e3, he3, he3v⟩ := E.add_assign_spec e e2
    refine ⟨k', back e3, hk', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hi3 _).trans ((bind_of_eq hi4 _).trans
        ((bind_of_eq hi5 _).trans ((bind_of_eq hback _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hi6 _).trans ((bind_of_eq hi7 _).trans ((bind_of_eq he2 _).trans
        ((bind_of_eq he3 _).trans rfl)))))))))
    · have hget : (addBits (toE x) ⟨slot.val, «from».val, n.val, toB.val⟩ k.val acc).toList[
          64 * slot.val + «from».val + k.val]? = some (toE e) := by
        rw [← hinv, toEs, List.getElem?_map, ← hi5', hev]
        rfl
      rw [hk', addBits_succ, toList_modify_of_getElem? _ _ _ _ hget, ← hinv]
      show (back e3 : Slice field.E).val.map toE = _
      rw [hbackv, List.map_set, he3v, he2v, Whir.toK_ofBits, hi7v, hi6v, hi5']
      rfl

/-- The middle loop of `weights_of`: a word's windows (`addWindows`). -/
theorem weights_of_windows (words : Slice field.E) (w : Std.Usize)
    (windows : Slice keccak.Window) (weights : Slice field.E) (x : field.E) (acc : Array E)
    (hw : words.val[w.val]? = some x)
    (hfit : ∀ win ∈ windows.val.map toWindow,
      64 * win.slot + win.fromBit + win.len ≤ acc.size ∧ win.toBit + win.len ≤ 64)
    (hacc : toEs weights = acc.toList) :
    ∃ weights' : Slice field.E,
      keccak.weights_of_loop0_loop0 { start := 0#usize, «end» := windows.len } words weights w
        windows = ok weights' ∧
      toEs weights' = (addWindows (toE x) (windows.val.map toWindow) acc).toList := by
  unfold keccak.weights_of_loop0_loop0
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ windows.len
    (fun k (o : Slice field.E) ↦
      toEs o = (addWindows (toE x) ((windows.val.map toWindow).take k) acc).toList)
    _ ?_ ?_ 0#usize weights (by simp) (by simpa [addWindows] using hacc)
  · rintro k o hk hinv
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge k _ hk.ge) _).trans rfl, ?_⟩
    rw [hinv, hk, List.take_of_length_le (by simp)]
  · rintro k o hk hinv
    have hk0 : k.val < windows.val.length := by simpa using hk
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k _ hk
    obtain ⟨win, hwin, hwinv⟩ := Library.slice_index windows k hk0
    have hget : (windows.val.map toWindow)[k.val]? = some (toWindow win) := by
      rw [List.getElem?_map, hwinv]
      rfl
    obtain ⟨h1, h2⟩ := hfit _ (List.mem_of_getElem? hget)
    obtain ⟨o', ho', ho'v⟩ := weights_of_bits words w win.slot win.from win.len win.to o x _ hw
      (by rw [addWindows_size]; exact h1) h2 hinv
    refine ⟨k', o', hk', (bind_of_eq hnext _).trans ((bind_of_eq hwin _).trans
      ((bind_of_eq ho' _).trans rfl)), ?_⟩
    rw [ho'v, hk', addWindows_take_succ _ _ _ _ hget]
    rfl

/-- **`weights_of`**: the model's `wordWeights`, over the input's windows or the output's, the
statement's accumulation in its order. The words are among the table's (`hwords`: past it the
Rust indexes the table out of bounds) and their windows' positions are within `len` and within
a word (`hfit`: the Rust indexes the weights and shifts a `u64`); `output_weights` and
`input_weights` discharge both. -/
theorem weights_of_spec (input : Bool) (words : Slice field.E) (len : Std.Usize)
    (hwords : words.length ≤ if input then keccakInputWords else keccakOutputWords)
    (hfit : ∀ w < words.length, ∀ win ∈ windowsOf input w,
      64 * win.slot + win.fromBit + win.len ≤ len.val ∧ win.toBit + win.len ≤ 64) :
    ∃ v : alloc.vec.Vec field.E, keccak.weights_of input words len = ok v ∧
      toEs v =
        (wordWeights (windowsOf input) (words.val.map toE) words.length len.val).toList := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨w0, hw0, hw0v⟩ :=
    Library.from_elem field.E.Insts.CoreCloneClone (fun _ ↦ rfl) zero len
  unfold keccak.weights_of keccak.weights_of_loop0
  rust_steps [hzero, hw0, Library.slice_len words]
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ words.len
    (fun k (o : Slice field.E) ↦ toEs o =
      (addWords (windowsOf input) (words.val.map toE) k (Array.replicate len.val 0)).toList)
    _ ?_ ?_ 0#usize w0 (by simp) ?_
  · rintro k o hk hinv
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge k _ hk.ge) _).trans rfl, ?_⟩
    rw [hinv, hk]
    rfl
  · rintro k o hk hinv
    have hk0 : k.val < words.val.length := by simpa using hk
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k _ hk
    obtain ⟨x, hx⟩ : ∃ x, words.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hk0⟩
    obtain ⟨windows, hwindows, hwv⟩ : ∃ s : Slice keccak.Window,
        (if input = true then keccak.input_word_windows k else keccak.output_word_windows k) =
          ok s ∧ s.val.map toWindow = windowsOf input k.val := by
      have hwords' : words.val.length ≤ if input then keccakInputWords else keccakOutputWords :=
        hwords
      cases input
      · exact output_word_windows_spec k (lt_of_lt_of_le hk0 hwords')
      · exact input_word_windows_spec k (lt_of_lt_of_le hk0 hwords')
    obtain ⟨o', ho', ho'v⟩ := weights_of_windows words k windows o x _ hx (by
      rw [hwv, addWords_size, Array.size_replicate]
      exact hfit k.val hk0) hinv
    refine ⟨k', o', hk', (bind_of_eq hnext _).trans ((bind_of_eq hwindows _).trans
      ((bind_of_eq (Library.slice_len windows) _).trans ((bind_of_eq ho' _).trans rfl))), ?_⟩
    rw [ho'v, hk', addWords_succ, hwv, map_toE_getD _ _ _ hx]
  · show w0.val.map toE = (Array.replicate len.val 0).toList
    rw [hw0v, List.map_replicate, hzerov, Array.toList_replicate]

/-- `weights_of` on the words there are of a table's `n`: the model over all `n`, a word past
the end weighing nothing. -/
theorem weights_of_first (input : Bool) (words s : Slice field.E) (n m len : Std.Usize)
    (hn : n.val = if input then keccakInputWords else keccakOutputWords)
    (hm : m.val = min words.length n.val) (hs : s.val = words.val.take m.val)
    (hfit : ∀ w < n.val, ∀ win ∈ windowsOf input w,
      64 * win.slot + win.fromBit + win.len ≤ len.val ∧ win.toBit + win.len ≤ 64) :
    ∃ v : alloc.vec.Vec field.E, keccak.weights_of input s len = ok v ∧
      toEs v = (wordWeights (windowsOf input) (words.val.map toE) n.val len.val).toList := by
  have hm' : m.val = min words.val.length n.val := hm
  have hsl : s.val.length = m.val := by rw [hs, List.length_take]; omega
  obtain ⟨v, hv, hvv⟩ := weights_of_spec input s len
    (by show s.val.length ≤ _; rw [← hn]; omega)
    (fun w hw ↦ hfit w (by have : w < s.val.length := hw; omega))
  refine ⟨v, hv, ?_⟩
  have hl : s.length = min (words.val.map toE).length n.val := by
    show s.val.length = _
    rw [hsl, hm', List.length_map]
  rw [hvv, wordWeights, wordWeights, hl, hs, hm', List.map_take,
    ← (List.length_map toE : (words.val.map toE).length = words.val.length), take_min_length,
    addWords_take]

/-! ## `output_weights` -/

/-- **`output_weights`**: the statement's `keccakOutputWeights`, a weight per bit position. -/
theorem output_weights_spec (words : Slice field.E) :
    ∃ v : alloc.vec.Vec field.E, keccak.output_weights words = ok v ∧ v.length = keccakBits ∧
      toEs v = keccakOutputWeights (words.val.map toE) := by
  obtain ⟨m, hm, hmv⟩ := Whir.Queries.usize_min words.len 35#usize
  have hmv' : m.val = min words.val.length 35 := by simpa using hmv
  obtain ⟨s, hs, hsv⟩ := Whir.slice_index_to words m (by
    show m.val ≤ words.val.length
    omega)
  obtain ⟨v, hv, hvv⟩ := weights_of_first false words s 35#usize m 1600#usize rfl hmv' hsv
    (fun w hw win hwin ↦ by
      obtain ⟨h1, h2, h3⟩ := outputWindows_fit w hw win hwin
      exact ⟨by show _ ≤ 1600; omega, h3⟩)
  have heq : toEs v = keccakOutputWeights (words.val.map toE) := by
    rw [hvv, keccakOutputWeights_eq]
    rfl
  unfold keccak.output_weights
  rust_steps [Library.slice_len words, OUTPUT_WORDS_eq, hm, hs, BITS_eq]
  refine ⟨v, hv, ?_, heq⟩
  have h : (v.val.map toE).length = _ := congrArg List.length hvv
  rw [List.length_map] at h
  exact h.trans (by rw [Array.length_toList, wordWeights_size]; rfl)

/-! ## `input_weights` -/

/-- **`input_weights`**: the model's `wordWeights` over the input's windows, a weight per bit of
each of `q_keccak`'s `64` slots (the statement has no name for it; `input_slice_weights` is its
one reader). -/
theorem input_weights_spec (rho : Slice field.E) :
    ∃ v : alloc.vec.Vec field.E, keccak.input_weights rho = ok v ∧
      toEs v =
        (wordWeights inputWordWindows (rho.val.map toE) keccakInputWords 4096).toList := by
  obtain ⟨m, hm, hmv⟩ := Whir.Queries.usize_min rho.len 21#usize
  have hmv' : m.val = min rho.val.length 21 := by simpa using hmv
  obtain ⟨s, hs, hsv⟩ := Whir.slice_index_to rho m (by
    show m.val ≤ rho.val.length
    omega)
  have h64 : 50#usize + 14#usize = ok 64#usize := usize_ok_of_val _ (by step*)
  have h4096 : 64#usize * 64#usize = ok 4096#usize := usize_ok_of_val _ (by step*)
  obtain ⟨v, hv, hvv⟩ := weights_of_first true rho s 21#usize m 4096#usize rfl hmv' hsv
    (fun w hw win hwin ↦ by
      obtain ⟨h1, h2, h3⟩ := inputWindows_fit w hw win hwin
      exact ⟨by show _ ≤ 4096; omega, h3⟩)
  unfold keccak.input_weights
  rust_steps [Library.slice_len rho, INPUT_WORDS_count, hm, hs, QKECCAK_SLOTS_eq,
    Layout.QKECCAK_SPARE_eq, h64, h4096]
  exact ⟨v, hv, hvv⟩

/-! ## `input_slice_weights` -/

/-- A row of `64` scalars, entry by entry. -/
def RowIs (row : Array field.E 64#usize) (g : ℕ → E) : Prop :=
  ∀ z < 64, (row.val.map toE)[z]? = some (g z)

theorem RowIs.set {row row' : Array field.E 64#usize} {g : ℕ → E} (h : RowIs row g) (z : ℕ)
    (y : field.E) (hrow' : row'.val = row.val.set z y) :
    RowIs row' (Function.update g z (toE y)) := by
  intro j hj
  rw [hrow', List.map_set, List.getElem?_set]
  by_cases hzj : z = j
  · subst hzj
    rw [ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.1 (h z hj)).1,
      Function.update_self]
  · rw [ite_eq_right hzj, Function.update_of_ne (Ne.symm hzj)]
    exact h j hj

/-- The inner loop of `input_slice_weights`: slice `z` gains, slot by slot, the slot's weight
times the input's weight at its bit `z`. -/
theorem input_slice_slots (slots weights : Slice field.E) (z e : Std.Usize)
    (row : Array field.E 64#usize) (g : ℕ → E) (hz : z.val < 64) (he : e.val ≤ slots.length)
    (hw : 64 * e.val ≤ weights.length) (hrow : RowIs row g) :
    ∃ row', keccak.input_slice_weights_loop0_loop0 { start := 0#usize, «end» := e } slots weights
        row z = ok row' ∧
      RowIs row' (Function.update g z.val ((List.range e.val).foldl (fun s slot ↦
        s + (slots.val.map toE).getD slot 0 * (toEs weights).getD (64 * slot + z.val) 0)
        (g z.val))) := by
  have he' : e.val ≤ slots.val.length := he
  have hw' : 64 * e.val ≤ weights.val.length := hw
  have hmax : weights.val.length ≤ Usize.max := by scalar_tac
  unfold keccak.input_slice_weights_loop0_loop0
  refine Loops.range_loop (β := Array field.E 64#usize) _ e
    (fun k row ↦ RowIs row (Function.update g z.val ((List.range k).foldl (fun s slot ↦
      s + (slots.val.map toE).getD slot 0 * (toEs weights).getD (64 * slot + z.val) 0)
      (g z.val))))
    _ ?_ ?_ 0#usize row (by simp) (by
      rw [show (0#usize).val = 0 from rfl, List.range_zero, List.foldl_nil,
        Function.update_eq_self]
      exact hrow)
  · rintro k r hk hinv
    exact ⟨r, (bind_of_eq (Keccak256Proofs.range_next_ge k e hk.ge) _).trans rfl, by
      rw [← hk]; exact hinv⟩
  · rintro k r hk hinv
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k e hk
    obtain ⟨x, back, hback, hxv, hbackv⟩ := array_index_mut r z hz
    obtain ⟨e1, he1, he1v⟩ := Library.slice_index slots k (by
      show k.val < slots.val.length
      omega)
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_mul 64#usize k (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add i z (by scalar_tac)
    have hi1' : i1.val = 64 * k.val + z.val := by scalar_tac
    obtain ⟨e2, he2, he2v⟩ := Library.vec_index weights i1 (by
      show i1.val < weights.val.length
      omega)
    obtain ⟨e3, he3, he3v⟩ := E.mul_spec e1 e2
    obtain ⟨e4, he4, he4v⟩ := E.add_assign_spec x e3
    refine ⟨k', back e4, hk', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hback _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hi _).trans ((bind_of_eq hi1 _).trans ((bind_of_eq he2 _).trans
        ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans rfl)))))))
    · have hx : toE x = (List.range k.val).foldl (fun s slot ↦
          s + (slots.val.map toE).getD slot 0 * (toEs weights).getD (64 * slot + z.val) 0)
          (g z.val) := by
        have := hinv z.val hz
        rw [List.getElem?_map, hxv, Function.update_self] at this
        exact Option.some.inj this
      have h2 : (toEs weights).getD (64 * k.val + z.val) 0 = toE e2 :=
        map_toE_getD _ _ _ (hi1' ▸ he2v)
      have h := RowIs.set hinv z.val e4 (hbackv e4)
      rw [Function.update_idem] at h
      rw [hk', List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hx,
        map_toE_getD _ _ _ he1v, h2, ← he3v, ← he4v]
      exact h

/-- **`input_slice_weights`**: the statement's `keccakInputSliceWeights`. -/
theorem input_slice_weights_spec (rho slots : Slice field.E) :
    ∃ row : Array field.E 64#usize, keccak.input_slice_weights rho slots = ok row ∧
      row.val.map toE = keccakInputSliceWeights (rho.val.map toE) (slots.val.map toE) := by
  obtain ⟨weights, hweights, hwv⟩ := input_weights_spec rho
  have hwl : weights.val.length = 4096 := by
    have h : (weights.val.map toE).length = _ := congrArg List.length hwv
    rw [List.length_map] at h
    exact h.trans (by rw [Array.length_toList, wordWeights_size])
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨row0, hrow0, hrow0v⟩ :=
    Keccak256Proofs.array_repeat 64#usize field.E.Insts.CoreCloneClone (fun _ ↦ rfl) zero
  obtain ⟨c, hc, hcv⟩ := div_ceil_64 (Slice.len weights) 64 (by
    show weights.val.length = _
    omega)
  obtain ⟨m, hm, hmv⟩ := Whir.Queries.usize_min c slots.len
  have hmv' : m.val = min 64 slots.val.length := by simpa [hcv] using hmv
  unfold keccak.input_slice_weights keccak.input_slice_weights_loop0
  rust_steps [hweights, hzero, hrow0]
  refine Loops.range_loop (β := Array field.E 64#usize) _ 64#usize
    (fun k row ↦ RowIs row (fun j ↦ if j < k then
      (List.range (min 64 slots.val.length)).foldl (fun s slot ↦
        s + (slots.val.map toE).getD slot 0 * (toEs weights).getD (64 * slot + j) 0) 0
      else 0))
    _ ?_ ?_ 0#usize row0 (by simp) ?_
  · rintro k row hk hinv
    refine ⟨row, (bind_of_eq (Keccak256Proofs.range_next_ge k _ hk.ge) _).trans rfl, ?_⟩
    refine List.ext_getElem? fun j ↦ ?_
    by_cases hj : j < 64
    · have hjk : j < k.val := by rw [hk]; exact hj
      rw [hinv j hj, inputSlice_getElem? _ _ j hj, hwv, List.length_map]
      simp only [hjk, ↓reduceIte]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [keccakInputSliceWeights_length]; omega)]
  · rintro k row hk hinv
    have hk0 : k.val < 64 := hk
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k _ hk
    obtain ⟨row', hrow', hrow'v⟩ := input_slice_slots slots weights k m row _ hk0
      (by show m.val ≤ slots.val.length; omega) (by show 64 * m.val ≤ weights.val.length; omega)
      hinv
    refine ⟨k', row', hk', (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len weights) _).trans
      ((bind_of_eq hc _).trans ((bind_of_eq (Library.slice_len slots) _).trans
      ((bind_of_eq hm _).trans ((bind_of_eq hrow' _).trans rfl))))), ?_⟩
    intro j hj
    rw [hrow'v j hj, hk', hmv']
    by_cases hjk : j = k.val
    · subst hjk
      simp only [Function.update_self, lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    · have hiff : j < k.val + 1 ↔ j < k.val := by omega
      rw [Function.update_of_ne hjk]
      simp only [hiff]
  · intro j hj
    rw [hrow0v, List.map_replicate, List.getElem?_replicate, hzerov]
    simp [hj]

end VerifierProofs.KeccakGkr
