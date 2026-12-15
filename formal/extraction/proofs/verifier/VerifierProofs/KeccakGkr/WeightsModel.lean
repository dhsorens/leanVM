import VerifierProofs.KeccakGkr.Consts
import VerifierProofs.Bus.Forms

/-!
# The words' bit weights, as a function

What `keccak.rs`'s `weights_of` computes, in the statement's own shape (`keccakOutputWeights`,
`Statement/Verifier/Keccak.lean`): every word adds, for each bit of each of its windows, its
weight times a power of `x` at the position `64·slot + bit`. `wordWeights` is that for any table
of windows and any length, so that the output's weights are it over `outputWordWindows`, and the
input's over `inputWordWindows`.

The statement's `keccakInputSliceWeights` adds the same terms at `bit`, each times the slot's
weight; the Rust sums the input's weights slot by slot. `inputSlice_getElem?` is the two as one
sum, in the other order.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

namespace VerifierProofs.KeccakGkr

/-! ## The model -/

/-- A window's first `n` bits, each weighing `c` times its power of `x`. -/
def addBits (c : E) (win : Window) (n : ℕ) (acc : Array E) : Array E :=
  (List.range n).foldl (fun acc z ↦
    acc.modify (64 * win.slot + win.fromBit + z) (· + c * eOfNat (2 ^ (win.toBit + z)))) acc

/-- A word's windows, the word weighing `c`. -/
def addWindows (c : E) (wins : List Window) (acc : Array E) : Array E :=
  wins.foldl (fun acc win ↦ addBits c win win.len acc) acc

/-- The first `n` words, word `w` weighing `words[w]` (zero past the end). -/
def addWords (windows : ℕ → List Window) (words : List E) (n : ℕ) (acc : Array E) : Array E :=
  (List.range n).foldl (fun acc w ↦ addWindows (words.getD w 0) (windows w) acc) acc

/-- The weight of each of `len` bit positions, of the first `n` words of `windows` combined by
`words`. -/
def wordWeights (windows : ℕ → List Window) (words : List E) (n len : ℕ) : Array E :=
  addWords windows words n (Array.replicate len 0)

/-- The statement's output weights, unfolded. Stated of the function: the kernel compares the two
bodies as they are written, where at an argument it would evaluate the array to read its list. -/
theorem keccakOutputWeights_def : keccakOutputWeights = fun words ↦
    ((List.range keccakOutputWords).foldl (fun (acc : Array E) w ↦
      (outputWordWindows w).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (64 * win.slot + win.fromBit + z)
            (· + words.getD w 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate keccakBits 0)).toList := rfl

/-- The statement's input slice weights, unfolded (as `keccakOutputWeights_def`). -/
theorem keccakInputSliceWeights_def : keccakInputSliceWeights = fun rho slots ↦
    ((List.range keccakInputWords).foldl (fun (acc : Array E) v ↦
      (inputWordWindows v).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (win.fromBit + z) (· + rho.getD v 0 * slots.getD win.slot 0 *
            eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate 64 0)).toList := rfl

/-- The statement's output weights are the model's, over the output's windows. -/
theorem keccakOutputWeights_eq (words : List E) :
    keccakOutputWeights words =
      (wordWeights outputWordWindows words keccakOutputWords keccakBits).toList := by
  refine (congrFun keccakOutputWeights_def words).trans (congrArg Array.toList ?_)
  simp only [wordWeights, addWords, addWindows, addBits]

/-! ## Its steps -/

theorem foldl_size {α : Type} (f : Array E → α → Array E) (hf : ∀ a x, (f a x).size = a.size)
    (l : List α) (init : Array E) : (l.foldl f init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

theorem addBits_size (c : E) (win : Window) (n : ℕ) (acc : Array E) :
    (addBits c win n acc).size = acc.size :=
  foldl_size _ (fun _ _ ↦ Array.size_modify) _ _

theorem addWindows_size (c : E) (wins : List Window) (acc : Array E) :
    (addWindows c wins acc).size = acc.size :=
  foldl_size _ (fun _ _ ↦ addBits_size _ _ _ _) _ _

theorem addWords_size (windows : ℕ → List Window) (words : List E) (n : ℕ) (acc : Array E) :
    (addWords windows words n acc).size = acc.size :=
  foldl_size _ (fun _ _ ↦ addWindows_size _ _ _) _ _

theorem wordWeights_size (windows : ℕ → List Window) (words : List E) (n len : ℕ) :
    (wordWeights windows words n len).size = len := by
  rw [wordWeights, addWords_size, Array.size_replicate]

theorem addBits_succ (c : E) (win : Window) (n : ℕ) (acc : Array E) :
    addBits c win (n + 1) acc = (addBits c win n acc).modify (64 * win.slot + win.fromBit + n)
      (· + c * eOfNat (2 ^ (win.toBit + n))) := by
  simp only [addBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem addWindows_take_succ (c : E) (wins : List Window) (k : ℕ) (win : Window)
    (h : wins[k]? = some win) (acc : Array E) :
    addWindows c (wins.take (k + 1)) acc =
      addBits c win win.len (addWindows c (wins.take k) acc) := by
  simp only [addWindows, List.take_add_one, h, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem addWords_succ (windows : ℕ → List Window) (words : List E) (n : ℕ) (acc : Array E) :
    addWords windows words (n + 1) acc =
      addWindows (words.getD n 0) (windows n) (addWords windows words n acc) := by
  simp only [addWords, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An entry there is, rewritten: the list with it set. -/
theorem toList_modify_of_getElem? (a : Array E) (i : ℕ) (f : E → E) (x : E)
    (h : a.toList[i]? = some x) : (a.modify i f).toList = a.toList.set i (f x) := by
  rw [Array.toList_modify, List.modify_eq_set_getElem?, h]
  rfl

/-! ## Words past the end weigh nothing -/

theorem modify_add_zero_mul (acc : Array E) (i : ℕ) (x : E) : acc.modify i (· + 0 * x) = acc := by
  let := Multilinear.E.commRing
  refine Array.ext_getElem? fun j ↦ ?_
  rw [Array.getElem?_modify]
  split
  · cases acc[j]? with
    | none => rfl
    | some y => exact congrArg some (by ring)
  · rfl

theorem foldl_id {α β : Type} (f : β → α → β) (l : List α) (hf : ∀ b, ∀ x ∈ l, f b x = b)
    (init : β) : l.foldl f init = init := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, hf init x (by simp)]
    exact ih fun b y hy ↦ hf b y (by simp [hy])

theorem addWindows_zero (wins : List Window) (acc : Array E) : addWindows 0 wins acc = acc :=
  foldl_id _ _ (fun _ _ _ ↦ foldl_id _ _ (fun _ _ _ ↦ modify_add_zero_mul _ _ _) _) _

/-- **The words the Rust keeps**: it combines the words there are, at most `n`, and the model
reads a word past the end as zero. -/
theorem addWords_take (windows : ℕ → List Window) (words : List E) (n : ℕ) (acc : Array E) :
    addWords windows (words.take n) (min words.length n) acc = addWords windows words n acc := by
  obtain ⟨k, hk⟩ : ∃ k, n = min words.length n + k := ⟨n - min words.length n, by omega⟩
  conv_rhs => rw [addWords, hk, List.range_add, List.foldl_append]
  rw [foldl_id]
  · refine List.foldl_ext _ _ _ fun a w hw ↦ ?_
    have hw' : w < min words.length n := List.mem_range.1 hw
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  · intro b x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' : j < k := List.mem_range.1 hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact addWindows_zero _ _

/-! ## The windows fit -/

/-- The output's windows read lanes, and place their bits within a word. -/
theorem outputWindows_fit : ∀ w < 35, ∀ win ∈ outputWordWindows w,
    win.slot < 25 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64 := by
  decide

/-- The input's windows read `q_keccak`'s slots, and place their bits within a word. -/
theorem inputWindows_fit : ∀ v < 21, ∀ win ∈ inputWordWindows v,
    win.slot < 64 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64 := by
  decide

/-! ## Sums -/

theorem foldl_add_eq_sum {α : Type} (f : α → E) (l : List α) (a : E) :
    l.foldl (fun s x ↦ s + f x) a = a + (l.map f).sum := by
  let := Multilinear.E.commRing
  induction l generalizing a with
  | nil => rw [List.foldl_nil, List.map_nil, List.sum_nil]; ring
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ ↦ (0 : E)).sum = 0 := by
  let := Multilinear.E.commRing
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_add {α : Type} (f g : α → E) (l : List α) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  let := Multilinear.E.commRing
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; ring
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mul {α : Type} (c : E) (f : α → E) (l : List α) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  let := Multilinear.E.commRing
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; ring
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A sum of sums, in the other order. -/
theorem sum_comm {α β : Type} (f : α → β → E) (l : List α) (m : List β) :
    (l.map fun a ↦ (m.map fun b ↦ f a b).sum).sum =
      (m.map fun b ↦ (l.map fun a ↦ f a b).sum).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, sum_map_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

/-- A sum over `0..m` with one term: that term, if it is within. -/
theorem sum_range_single (f : ℕ → E) (k m : ℕ) :
    ((List.range m).map fun s ↦ if s = k then f s else 0).sum = if k < m then f k else 0 := by
  let := Multilinear.E.commRing
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    by_cases h1 : k < m
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · by_cases h2 : m = k
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; ring

/-- **An entry of a scatter**: what it held, and every term added at it. -/
theorem foldl_modify_getElem? {α : Type} (idx : α → ℕ) (val : α → E) (i : ℕ) (l : List α)
    (init : Array E) (a : E) (ha : init[i]? = some a) :
    (l.foldl (fun acc x ↦ acc.modify (idx x) (· + val x)) init)[i]? =
      some (a + (l.map fun x ↦ if idx x = i then val x else 0).sum) := by
  let := Multilinear.E.commRing
  induction l generalizing init a with
  | nil => rw [List.foldl_nil, ha, List.map_nil, List.sum_nil]; exact congrArg some (by ring)
  | cons x l ih =>
    rw [List.foldl_cons, ih (init.modify (idx x) (· + val x)) (if idx x = i then a + val x else a)
      (by rw [Array.getElem?_modify, ha]; split <;> rfl), List.map_cons, List.sum_cons]
    split <;> exact congrArg some (by ring)

/-! ## The terms, one list -/

/-- Every bit of every window of the first `n` words: the word, the window, the bit. -/
def bitTerms (windows : ℕ → List Window) (n : ℕ) : List (ℕ × Window × ℕ) :=
  (List.range n).flatMap fun w ↦ (windows w).flatMap fun win ↦
    (List.range win.len).map fun z ↦ (w, win, z)

theorem mem_bitTerms (windows : ℕ → List Window) (n : ℕ) (t : ℕ × Window × ℕ)
    (h : t ∈ bitTerms windows n) : t.1 < n ∧ t.2.1 ∈ windows t.1 ∧ t.2.2 < t.2.1.len := by
  simp only [bitTerms, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨w, hw, win, hwin, z, hz, rfl⟩ := h
  exact ⟨hw, hwin, hz⟩

theorem addWords_eq_terms (windows : ℕ → List Window) (words : List E) (n : ℕ)
    (acc : Array E) :
    addWords windows words n acc = (bitTerms windows n).foldl (fun acc t ↦
      acc.modify (64 * t.2.1.slot + t.2.1.fromBit + t.2.2)
        (· + words.getD t.1 0 * eOfNat (2 ^ (t.2.1.toBit + t.2.2)))) acc := by
  simp only [addWords, addWindows, addBits, bitTerms, List.foldl_flatMap, List.foldl_map]

theorem keccakInputSliceWeights_eq_terms (rho slots : List E) :
    keccakInputSliceWeights rho slots =
      ((bitTerms inputWordWindows keccakInputWords).foldl (fun acc t ↦
        acc.modify (t.2.1.fromBit + t.2.2) (· + rho.getD t.1 0 * slots.getD t.2.1.slot 0 *
          eOfNat (2 ^ (t.2.1.toBit + t.2.2)))) (Array.replicate 64 0)).toList := by
  refine (congrFun (congrFun keccakInputSliceWeights_def rho) slots).trans
    (congrArg Array.toList ?_)
  simp only [bitTerms, List.foldl_flatMap, List.foldl_map]

theorem keccakInputSliceWeights_length (rho slots : List E) :
    (keccakInputSliceWeights rho slots).length = 64 := by
  rw [keccakInputSliceWeights_eq_terms, Array.length_toList,
    foldl_size _ (fun _ _ ↦ Array.size_modify), Array.size_replicate]

/-- **The input's slice weights, slot by slot**: slice `z` weighs, over the slots there are, the
slot's weight times the input's weight at its bit `z` (`q_keccak` has `64` slots of `64` bits).
The statement adds a window's bit at its slice directly; a slot the table lacks weighs zero in
both. -/
theorem inputSlice_getElem? (rho slots : List E) (z : ℕ) (hz : z < 64) :
    (keccakInputSliceWeights rho slots)[z]? = some ((List.range (min 64 slots.length)).foldl
      (fun s slot ↦ s + slots.getD slot 0 *
        (wordWeights inputWordWindows rho keccakInputWords 4096).toList.getD (64 * slot + z) 0)
      0) := by
  let := Multilinear.E.commRing
  have hfit : ∀ t ∈ bitTerms inputWordWindows keccakInputWords,
      t.2.1.slot < 64 ∧ t.2.1.fromBit + t.2.2 < 64 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_bitTerms _ _ t ht
    obtain ⟨h4, h5, -⟩ := inputWindows_fit t.1 (by rwa [keccakInputWords_eq] at h1) t.2.1 h2
    exact ⟨h4, by omega⟩
  have hentry : ∀ slot < min 64 slots.length,
      (wordWeights inputWordWindows rho keccakInputWords 4096).toList.getD (64 * slot + z) 0 =
        ((bitTerms inputWordWindows keccakInputWords).map fun t ↦
          if 64 * t.2.1.slot + t.2.1.fromBit + t.2.2 = 64 * slot + z then
            rho.getD t.1 0 * eOfNat (2 ^ (t.2.1.toBit + t.2.2)) else 0).sum := by
    intro slot hslot
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, wordWeights, addWords_eq_terms,
      foldl_modify_getElem? _ _ _ _ _ 0 (by
        rw [Array.getElem?_replicate, ite_eq_left (by omega)]), Option.getD_some]
    ring
  rw [keccakInputSliceWeights_eq_terms, Array.getElem?_toList,
    foldl_modify_getElem? _ _ _ _ _ 0 (by rw [Array.getElem?_replicate, ite_eq_left hz]),
    foldl_add_eq_sum]
  refine congrArg some (congrArg (0 + ·) ?_)
  rw [List.map_congr_left (g := fun slot ↦
      ((bitTerms inputWordWindows keccakInputWords).map fun t ↦
        if slot = t.2.1.slot then (if t.2.1.fromBit + t.2.2 = z then
          slots.getD slot 0 * (rho.getD t.1 0 * eOfNat (2 ^ (t.2.1.toBit + t.2.2))) else 0)
        else 0).sum) (fun slot hslot ↦ by
    rw [hentry slot (List.mem_range.1 hslot), ← sum_map_mul]
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    obtain ⟨h1, h2⟩ := hfit t ht
    by_cases hs : slot = t.2.1.slot
    · by_cases hb : t.2.1.fromBit + t.2.2 = z
      · rw [ite_eq_left hs, ite_eq_left hb, ite_eq_left (by omega)]
      · rw [ite_eq_left hs, ite_eq_right hb, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hs, ite_eq_right (by omega)]; ring), sum_comm]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  obtain ⟨h1, h2⟩ := hfit t ht
  rw [sum_range_single (fun slot ↦ if t.2.1.fromBit + t.2.2 = z then
    slots.getD slot 0 * (rho.getD t.1 0 * eOfNat (2 ^ (t.2.1.toBit + t.2.2))) else 0)]
  by_cases hb : t.2.1.fromBit + t.2.2 = z
  · rw [ite_eq_left hb, ite_eq_left hb]
    by_cases hlt : t.2.1.slot < min 64 slots.length
    · rw [ite_eq_left hlt]; ring
    · have h0 : slots.getD t.2.1.slot 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [ite_eq_right hlt, h0]
      ring
  · simp only [ite_eq_right hb, ite_self]

end VerifierProofs.KeccakGkr
