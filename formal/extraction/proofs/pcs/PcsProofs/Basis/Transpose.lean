import PcsProofs.Basis.BitFold

/-!
# `transpose_bits`

The 8 by 64 bit matrix of eight words, transposed: bit `k` of byte `b` of word `c` of the result
is bit `8c + b` of row `k`. The Rust moves the bits by swaps of masked shifts: three layers
between pairs of words, which gather the bytes by row, then three within each word, which
transpose each 8 by 8 block. Each layer reads every bit of its result from one bit of its
argument (`gsrc`, `ssrc`), and the six of them composed are the transposition, which is a check
on the 512 positions.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.Basis

/-- Bit `p.2` of word `p.1` of eight words. -/
def bitA (w : Array Std.U64 8#usize) (p : ℕ × ℕ) : Bool := (w.val[p.1]!).bv.getLsbD p.2

/-- Where a layer between words `j` apart reads the bit at `p` from: the masked bits of the word
with bit `j` set in its index trade places with the bits `8j` higher of the word without. -/
def gsrc (j mask : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 &&& j = 0 then
    if 8 * j ≤ p.2 ∧ mask.testBit (p.2 - 8 * j) = true then (p.1 + j, p.2 - 8 * j) else p
  else if mask.testBit p.2 = true then (p.1 - j, p.2 + 8 * j) else p

/-- Where a layer within a word reads bit `n` from: the masked bits trade places with the bits
`s` higher. -/
def ssrc (s mask n : ℕ) : ℕ :=
  if mask.testBit n = true then n + s else if s ≤ n ∧ mask.testBit (n - s) = true then n - s else n

/-! ## The swaps, bit by bit -/

/-- The word of a pair that takes the masked bits. -/
theorem pair_hi (a b mask : Std.U64) (sh n : ℕ) :
    (b ^^^ (((⟨a.bv >>> sh⟩ : Std.U64) ^^^ b) &&& mask)).bv.getLsbD n =
      if mask.val.testBit n = true then a.bv.getLsbD (n + sh) else b.bv.getLsbD n := by
  have hm : mask.val.testBit n = mask.bv.getLsbD n := rfl
  rw [hm]
  simp only [UScalar.bv_xor, UScalar.bv_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm sh n]
  cases mask.bv.getLsbD n <;> cases a.bv.getLsbD (n + sh) <;> cases b.bv.getLsbD n <;> rfl

/-- The word of a pair that gives the bits `sh` higher. -/
theorem pair_lo (a b mask : Std.U64) (sh n : ℕ) (hn : n < 64) :
    (a ^^^ (⟨((((⟨a.bv >>> sh⟩ : Std.U64) ^^^ b) &&& mask)).bv <<< sh⟩ : Std.U64)).bv.getLsbD n =
      if sh ≤ n ∧ mask.val.testBit (n - sh) = true then b.bv.getLsbD (n - sh)
      else a.bv.getLsbD n := by
  have hm : mask.val.testBit (n - sh) = mask.bv.getLsbD (n - sh) := rfl
  have hn' : n < UScalarTy.U64.numBits := hn
  rw [hm]
  simp only [UScalar.bv_xor, UScalar.bv_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hs : sh ≤ n
  · have h1 : sh + (n - sh) = n := by omega
    have h2 : ¬ n < sh := by omega
    simp only [hn', decide_true, h2, decide_false, Bool.not_false, Bool.true_and, h1, hs, true_and]
    cases mask.bv.getLsbD (n - sh) <;> cases a.bv.getLsbD n <;> cases b.bv.getLsbD (n - sh) <;> simp
  · have h2 : n < sh := by omega
    simp [h2, hs]

/-- A swap within a word, where no bit both gives and takes. -/
theorem word_swap (x mask : Std.U64) (s n : ℕ) (hn : n < 64)
    (hd : ¬ (mask.val.testBit n = true ∧ s ≤ n ∧ mask.val.testBit (n - s) = true)) :
    (x ^^^ (((x ^^^ (⟨x.bv >>> s⟩ : Std.U64)) &&& mask) ^^^
      (⟨((x ^^^ (⟨x.bv >>> s⟩ : Std.U64)) &&& mask).bv <<< s⟩ : Std.U64))).bv.getLsbD n =
      x.bv.getLsbD (ssrc s mask.val n) := by
  have hm : ∀ i, mask.val.testBit i = mask.bv.getLsbD i := fun _ ↦ rfl
  have hn' : n < UScalarTy.U64.numBits := hn
  rw [ssrc]
  simp only [hm] at hd ⊢
  simp only [UScalar.bv_xor, UScalar.bv_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hn', decide_true, Bool.true_and]
  by_cases h1 : mask.bv.getLsbD n = true
  · have h3 : ¬ (s ≤ n ∧ mask.bv.getLsbD (n - s) = true) := fun h ↦ hd ⟨h1, h⟩
    rw [ite_eq_left h1, Nat.add_comm n s]
    by_cases hs : s ≤ n
    · have h4 : mask.bv.getLsbD (n - s) = false := by simpa using fun h ↦ h3 ⟨hs, h⟩
      simp only [h1, h4, Bool.and_true, Bool.and_false, Bool.xor_false]
      cases x.bv.getLsbD n <;> cases x.bv.getLsbD (s + n) <;> simp
    · have h2 : n < s := by omega
      simp only [h1, h2, decide_true, Bool.not_true, Bool.false_and, Bool.and_true,
        Bool.xor_false]
      cases x.bv.getLsbD n <;> cases x.bv.getLsbD (s + n) <;> simp
  · have h1' : mask.bv.getLsbD n = false := by simpa using h1
    rw [ite_eq_right h1]
    by_cases hs : s ≤ n ∧ mask.bv.getLsbD (n - s) = true
    · have h2 : ¬ n < s := by omega
      have h5 : s + (n - s) = n := by omega
      rw [ite_eq_left hs]
      simp only [h1', hs.2, h2, decide_false, Bool.not_false, Bool.true_and, Bool.and_true,
        Bool.and_false, Bool.false_xor, h5]
      cases x.bv.getLsbD n <;> cases x.bv.getLsbD (n - s) <;> simp
    · rw [ite_eq_right hs]
      by_cases hsn : s ≤ n
      · have h4 : mask.bv.getLsbD (n - s) = false := by simpa using fun h ↦ hs ⟨hsn, h⟩
        simp [h1', h4]
      · have h2 : n < s := by omega
        simp [h1', h2]

/-! ## The Rust's steps -/

theorem lift_ok {α : Type} (x : α) : lift x = ok x := rfl

/-- A right shift of a word by a `usize` below its width. -/
theorem shr_usize (x : Std.U64) (s : Std.Usize) (h : s.val < 64) :
    x >>> s = ok ⟨x.bv >>> s.val⟩ := by
  have hn : s.val < UScalarTy.U64.numBits := h
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hn,
    ↓reduceIte]

/-- A left shift of a word by a `usize` below its width. -/
theorem shl_usize (x : Std.U64) (s : Std.Usize) (h : s.val < 64) :
    x <<< s = ok ⟨x.bv <<< s.val⟩ := by
  have hn : s.val < UScalarTy.U64.numBits := h
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hn,
    ↓reduceIte]

theorem set_get_ne {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (x : α) (h : i ≠ k) :
    (l.set i x)[k]! = l[k]! := by
  simp [h]

theorem set_get_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

/-- A loop whose body goes on, goes on. -/
theorem loop_cont {α β : Type} (body : α → RustM (ControlFlow α β)) (x x' : α)
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  rw [loop.eq_def, h, Aeneas.Std.bind_ok]

/-- A loop whose body is done returns. -/
theorem loop_done {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_def, h, Aeneas.Std.bind_ok]

/-- The word a pair shares, for words 1, 2 or 4 apart: the pairs of a layer are disjoint. -/
theorem pair_facts (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 4) : ∀ i < 8, ∀ m < 8,
    (i &&& j ≠ 0 ∨ (i + j < 8 ∧ (i + j) &&& j ≠ 0)) ∧
      ((if m &&& j = 0 then m else m - j) ≠ i ∨ (i &&& j = 0 ∧ (m = i ∨ m = i + j))) := by
  rcases hj with rfl | rfl | rfl <;> decide

/-- **A layer between words**: every bit of the result is the bit `gsrc` names. -/
theorem gather_loop (w : Array Std.U64 8#usize) (j : Std.Usize) (mask : Std.U64)
    (hj : j.val = 1 ∨ j.val = 2 ∨ j.val = 4) :
    ∃ out, stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0 w j mask 0#usize =
        ok out ∧
      ∀ m n, m < 8 → n < 64 → bitA out (m, n) = bitA w (gsrc j.val mask.val (m, n)) := by
  have hj4 : j.val ≤ 4 := by omega
  have hmax : 64 ≤ Usize.max := by scalar_tac
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hwl : w.val.length = 8 := w.property
  let base : ℕ → ℕ := fun m ↦ if m &&& j.val = 0 then m else m - j.val
  have hbase : ∀ m, m < 8 → base m < 8 := fun m hm ↦ by
    show (if m &&& j.val = 0 then m else m - j.val) < 8
    split <;> omega
  unfold stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0
  refine Keccak256Proofs.Permutation.loop_induct
    (fun x : Array Std.U64 8#usize × Std.Usize ↦
      stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0.body j mask x.1 x.2)
    (fun x ↦ x.2.val ≤ 8 ∧ (∀ m, m < 8 → x.2.val ≤ base m → x.1.val[m]! = w.val[m]!) ∧
      ∀ m n, m < 8 → n < 64 → base m < x.2.val →
        bitA x.1 (m, n) = bitA w (gsrc j.val mask.val (m, n)))
    (fun out ↦ ∀ m n, m < 8 → n < 64 → bitA out (m, n) = bitA w (gsrc j.val mask.val (m, n)))
    (fun x ↦ 8 - x.2.val) ?_ (w, 0#usize)
    ⟨Nat.zero_le _, fun _ _ _ ↦ rfl, fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨acc, i⟩ ⟨hi8, hfix, hdone⟩
  dsimp only at hi8 hfix hdone
  have hal : acc.val.length = 8 := acc.property
  by_cases hlt : i.val < 8
  swap
  · refine ⟨.done acc, ?_, fun m n hm hn ↦ hdone m n hm hn (by have := hbase m hm; omega)⟩
    unfold stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0.body
    rw [ite_eq_right (by scalar_tac)]
  have hlt' : i < 8#usize := by scalar_tac
  obtain ⟨i', hi', hi'v⟩ := VerifierProofs.Multilinear.usize_add i 1#usize (by omega)
  have hi'v' : i'.val = i.val + 1 := hi'v
  have hF := pair_facts j.val hj i.val hlt
  by_cases h0 : i.val &&& j.val = 0
  · have h0' : (i &&& j) = 0#usize := (UScalar.eq_equiv _ _).2 (by rw [UScalar.val_and]; exact h0)
    obtain ⟨hij, hijn⟩ := (hF 0 (by omega)).1.resolve_left (not_not.2 h0)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize j (by rw [h8]; omega)
    have hi3v' : i3.val = 8 * j.val := hi3v
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Multilinear.usize_add i j (by omega)
    have hi5v' : i5.val = i.val + j.val := hi5v
    obtain ⟨t, ht⟩ : ∃ t : Std.U64, t = ((⟨acc.val[i.val]!.bv >>> i3.val⟩ : Std.U64) ^^^
      acc.val[i5.val]!) &&& mask := ⟨_, rfl⟩
    obtain ⟨w2, hw2, hw2v⟩ := array_update acc i5 (acc.val[i5.val]! ^^^ t) (by omega)
    obtain ⟨w3, hw3, hw3v⟩ := array_update w2 i
      (w2.val[i.val]! ^^^ (⟨t.bv <<< i3.val⟩ : Std.U64)) hlt
    have hw2i : w2.val[i.val]! = acc.val[i.val]! := by
      rw [hw2v]
      exact set_get_ne _ _ _ _ (by omega)
    have hbi : base i.val = i.val := by
      show (if i.val &&& j.val = 0 then _ else _) = _
      rw [ite_eq_left h0]
    have hb5 : base (i.val + j.val) = i.val := by
      show (if (i.val + j.val) &&& j.val = 0 then _ else _) = _
      rw [ite_eq_right hijn]
      omega
    have hai : acc.val[i.val]! = w.val[i.val]! := hfix _ hlt (by omega)
    have ha5 : acc.val[i5.val]! = w.val[i.val + j.val]! := by
      rw [hi5v']
      exact hfix _ hij (by omega)
    refine ⟨.cont (w3, i'), ?_, ⟨by show i'.val ≤ 8; omega, fun m hm hle ↦ ?_,
      fun m n hm hn hb ↦ ?_⟩, by show 8 - i'.val < 8 - i.val; omega⟩
    · unfold stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0.body
      rw [ite_eq_left hlt']
      refine (Keccak256Proofs.bind_of_eq (lift_ok _) _).trans ?_
      rw [ite_eq_left h0']
      refine (Keccak256Proofs.bind_of_eq (v := w3) ?_ _).trans ?_
      · rust_run [Keccak256Proofs.array_index_eq acc i hlt, hi3,
          shr_usize acc.val[i.val]! i3 (by omega), hi5,
          Keccak256Proofs.array_index_eq acc i5 (by omega), lift_ok _, lift_ok _,
          Keccak256Proofs.array_index_eq acc i5 (by omega), lift_ok _, ht ▸ hw2,
          shl_usize _ i3 (by omega), Keccak256Proofs.array_index_eq w2 i hlt, lift_ok _,
          ht ▸ hw3]
      · rust_run [hi']
    · replace hle : i'.val ≤ base m := hle
      rw [hi'v'] at hle
      have hne : m ≠ i.val := fun h ↦ by rw [h, hbi] at hle; omega
      have hne5 : m ≠ i.val + j.val := fun h ↦ by rw [h, hb5] at hle; omega
      show w3.val[m]! = _
      rw [hw3v, set_get_ne _ _ _ _ (Ne.symm hne), hw2v, set_get_ne _ _ _ _ (by omega)]
      exact hfix m hm (by omega)
    · have hb' : base m < i.val + 1 := by rw [← hi'v']; exact hb
      by_cases hbm : base m < i.val
      · have hne : m ≠ i.val := fun h ↦ by rw [h, hbi] at hbm; omega
        have hne5 : m ≠ i.val + j.val := fun h ↦ by rw [h, hb5] at hbm; omega
        rw [← hdone m n hm hn hbm]
        show (w3.val[m]!).bv.getLsbD n = (acc.val[m]!).bv.getLsbD n
        rw [hw3v, set_get_ne _ _ _ _ (Ne.symm hne), hw2v, set_get_ne _ _ _ _ (by omega)]
      · rcases ((hF m hm).2.resolve_left (not_not.2 (by omega : base m = i.val))).2 with rfl | rfl
        · show (w3.val[i.val]!).bv.getLsbD n = _
          rw [hw3v, set_get_eq _ _ _ (by rw [hw2v, List.length_set]; omega), hw2i, ht,
            pair_lo _ _ _ _ _ hn, hi3v', hai, ha5]
          have hg : gsrc j.val mask.val (i.val, n) =
              if 8 * j.val ≤ n ∧ mask.val.testBit (n - 8 * j.val) = true then
                (i.val + j.val, n - 8 * j.val) else (i.val, n) := by
            simp only [gsrc, h0, ↓reduceIte]
          rw [hg]
          split <;> rfl
        · show (w3.val[i.val + j.val]!).bv.getLsbD n = _
          rw [hw3v, set_get_ne _ _ _ _ (by omega), hw2v, ← hi5v',
            set_get_eq _ _ _ (by omega), ht, pair_hi, hi3v', hai, ha5]
          have hg : gsrc j.val mask.val (i.val + j.val, n) =
              if mask.val.testBit n = true then (i.val, n + 8 * j.val)
              else (i.val + j.val, n) := by
            simp only [gsrc, hijn, ↓reduceIte, Nat.add_sub_cancel]
          rw [hi5v', hg]
          split <;> rfl
  · have h0' : ¬ (i &&& j) = 0#usize := fun h ↦ h0 (by
      have := (UScalar.eq_equiv _ _).1 h
      rwa [UScalar.val_and] at this)
    have hne : ∀ m, m < 8 → base m ≠ i.val := fun m hm h ↦
      h0 ((hF m hm).2.resolve_left (not_not.2 h)).1
    refine ⟨.cont (acc, i'), ?_, ⟨by show i'.val ≤ 8; omega,
      fun m hm hle ↦ hfix m hm (by
        replace hle : i'.val ≤ base m := hle
        omega),
      fun m n hm hn hb ↦ hdone m n hm hn (by
        have := hne m hm
        replace hb : base m < i'.val := hb
        omega)⟩, by show 8 - i'.val < 8 - i.val; omega⟩
    unfold stable_primitives.field.lanes.portable.transpose_bits_loop0_loop0.body
    rw [ite_eq_left hlt']
    refine (Keccak256Proofs.bind_of_eq (lift_ok _) _).trans ?_
    rw [ite_eq_right h0']
    exact (Aeneas.Std.bind_ok _ _).trans (by rust_run [hi'])

/-- **A step of the layers between words.** -/
theorem gather_step (gs : Array (Std.Usize × Std.U64) 3#usize) (w : Array Std.U64 8#usize)
    (g j : Std.Usize) (mask : Std.U64) (hg : g.val < 3) (hp : gs.val[g.val]! = (j, mask))
    (hj : j.val = 1 ∨ j.val = 2 ∨ j.val = 4) :
    ∃ w' g', stable_primitives.field.lanes.portable.transpose_bits_loop0.body gs w g =
        ok (.cont (w', g')) ∧ g'.val = g.val + 1 ∧
      ∀ m n, m < 8 → n < 64 → bitA w' (m, n) = bitA w (gsrc j.val mask.val (m, n)) := by
  obtain ⟨w', hw', hw'v⟩ := gather_loop w j mask hj
  obtain ⟨g', hg', hg'v⟩ := VerifierProofs.Multilinear.usize_add g 1#usize (by scalar_tac)
  refine ⟨w', g', ?_, hg'v, hw'v⟩
  unfold stable_primitives.field.lanes.portable.transpose_bits_loop0.body
  rw [ite_eq_left (by scalar_tac)]
  rust_run [(Keccak256Proofs.array_index_eq gs g hg).trans (congrArg ok hp), hw', hg']

/-- Where the three layers between words read a bit from. -/
def gathered (p : ℕ × ℕ) : ℕ × ℕ :=
  gsrc 4 4294967295 (gsrc 2 281470681808895 (gsrc 1 71777214294589695 p))

/-- The layers between words keep a position among the eight words' bits. -/
theorem gsrc_range : ∀ m < 8, ∀ n < 64,
    ((gsrc 1 71777214294589695 (m, n)).1 < 8 ∧ (gsrc 1 71777214294589695 (m, n)).2 < 64) ∧
    ((gsrc 2 281470681808895 (m, n)).1 < 8 ∧ (gsrc 2 281470681808895 (m, n)).2 < 64) := by
  decide

/-- **The layers between words**, together. -/
theorem gather_all (rows : Array Std.U64 8#usize) :
    ∃ w, stable_primitives.field.lanes.portable.transpose_bits_loop0 rows
        (Array.make 3#usize [(4#usize, 4294967295#u64), (2#usize, 281470681808895#u64),
          (1#usize, 71777214294589695#u64)]) 0#usize = ok w ∧
      ∀ m n, m < 8 → n < 64 → bitA w (m, n) = bitA rows (gathered (m, n)) := by
  obtain ⟨w1, g1, h1, hg1, hw1⟩ := gather_step
    (Array.make 3#usize [(4#usize, 4294967295#u64), (2#usize, 281470681808895#u64),
      (1#usize, 71777214294589695#u64)]) rows 0#usize 4#usize 4294967295#u64 (by decide) rfl
    (Or.inr (Or.inr rfl))
  replace hg1 : g1.val = 1 := hg1
  replace hw1 : ∀ m n, m < 8 → n < 64 → bitA w1 (m, n) = bitA rows (gsrc 4 4294967295 (m, n)) :=
    hw1
  obtain ⟨w2, g2, h2, hg2, hw2⟩ := gather_step
    (Array.make 3#usize [(4#usize, 4294967295#u64), (2#usize, 281470681808895#u64),
      (1#usize, 71777214294589695#u64)]) w1 g1 2#usize 281470681808895#u64 (by omega)
    (by rw [hg1]; rfl) (Or.inr (Or.inl rfl))
  replace hg2 : g2.val = 2 := by rw [hg2, hg1]
  replace hw2 : ∀ m n, m < 8 → n < 64 →
      bitA w2 (m, n) = bitA w1 (gsrc 2 281470681808895 (m, n)) := hw2
  obtain ⟨w3, g3, h3, hg3, hw3⟩ := gather_step
    (Array.make 3#usize [(4#usize, 4294967295#u64), (2#usize, 281470681808895#u64),
      (1#usize, 71777214294589695#u64)]) w2 g2 1#usize 71777214294589695#u64 (by omega)
    (by rw [hg2]; rfl) (Or.inl rfl)
  replace hw3 : ∀ m n, m < 8 → n < 64 →
      bitA w3 (m, n) = bitA w2 (gsrc 1 71777214294589695 (m, n)) := hw3
  refine ⟨w3, ?_, fun m n hm hn ↦ ?_⟩
  · unfold stable_primitives.field.lanes.portable.transpose_bits_loop0
    refine (loop_cont _ _ _ h1).trans ((loop_cont _ _ _ h2).trans ((loop_cont _ _ _ h3).trans
      (loop_done _ _ _ ?_)))
    show stable_primitives.field.lanes.portable.transpose_bits_loop0.body _ w3 g3 = _
    unfold stable_primitives.field.lanes.portable.transpose_bits_loop0.body
    rw [ite_eq_right (by scalar_tac)]
  · obtain ⟨⟨ha1, ha2⟩, _⟩ := gsrc_range m hm n hn
    obtain ⟨_, hb1, hb2⟩ := gsrc_range _ ha1 _ ha2
    exact (hw3 m n hm hn).trans ((hw2 _ _ ha1 ha2).trans (hw1 _ _ hb1 hb2))

/-! ## The layers within a word -/

/-- A swap of the masked bits of a word with the bits `s` higher. -/
def dswap (s : ℕ) (mask x : Std.U64) : Std.U64 :=
  x ^^^ (((x ^^^ (⟨x.bv >>> s⟩ : Std.U64)) &&& mask) ^^^
    (⟨((x ^^^ (⟨x.bv >>> s⟩ : Std.U64)) &&& mask).bv <<< s⟩ : Std.U64))

/-- **A step of the layers within word `c`.** -/
theorem swap_step (sw : Array (Std.I32 × Std.U64) 3#usize) (c : Std.Usize)
    (w : Array Std.U64 8#usize) (g : Std.Usize) (s : Std.I32) (mask : Std.U64) (n : ℕ)
    (hc : c.val < 8) (hg : g.val < 3) (hp : sw.val[g.val]! = (s, mask)) (hs : s.val = n)
    (hn : n < 64) :
    ∃ w' g', stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0.body sw c w g =
        ok (.cont (w', g')) ∧ g'.val = g.val + 1 ∧
      w'.val = w.val.set c.val (dswap n mask w.val[c.val]!) := by
  obtain ⟨w', hw', hw'v⟩ := array_update w c (dswap n mask w.val[c.val]!) hc
  obtain ⟨g', hg', hg'v⟩ := VerifierProofs.Multilinear.usize_add g 1#usize (by scalar_tac)
  refine ⟨w', g', ?_, hg'v, hw'v⟩
  unfold stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0.body
  rw [ite_eq_left (by scalar_tac)]
  rust_run [(Keccak256Proofs.array_index_eq sw g hg).trans (congrArg ok hp),
    Keccak256Proofs.array_index_eq w c hc, VerifierProofs.Field.shr_i32 (ty := .U64) _ s n hs hn, lift_ok _,
    lift_ok _, VerifierProofs.Field.shl_i32 (ty := .U64) _ s n hs hn, lift_ok _, lift_ok _, hw', hg']

/-- The three layers within a word. -/
def swapWord (x : Std.U64) : Std.U64 :=
  dswap 28 4042322160#u64 (dswap 14 225176545447116#u64 (dswap 7 47851476196393130#u64 x))

/-- **The layers within word `c`**, together. -/
theorem swap_word (w : Array Std.U64 8#usize) (c : Std.Usize) (hc : c.val < 8) :
    ∃ w', stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0 w
        (Array.make 3#usize [(7#i32, 47851476196393130#u64), (14#i32, 225176545447116#u64),
          (28#i32, 4042322160#u64)]) c 0#usize = ok w' ∧
      w'.val = w.val.set c.val (swapWord w.val[c.val]!) := by
  have hwl : w.val.length = 8 := w.property
  obtain ⟨w1, g1, h1, hg1, hw1⟩ := swap_step
    (Array.make 3#usize [(7#i32, 47851476196393130#u64), (14#i32, 225176545447116#u64),
      (28#i32, 4042322160#u64)]) c w 0#usize 7#i32 47851476196393130#u64 7 hc (by decide) rfl
    rfl (by decide)
  replace hg1 : g1.val = 1 := hg1
  obtain ⟨w2, g2, h2, hg2, hw2⟩ := swap_step
    (Array.make 3#usize [(7#i32, 47851476196393130#u64), (14#i32, 225176545447116#u64),
      (28#i32, 4042322160#u64)]) c w1 g1 14#i32 225176545447116#u64 14 hc (by omega)
    (by rw [hg1]; rfl) rfl (by decide)
  replace hg2 : g2.val = 2 := by rw [hg2, hg1]
  obtain ⟨w3, g3, h3, hg3, hw3⟩ := swap_step
    (Array.make 3#usize [(7#i32, 47851476196393130#u64), (14#i32, 225176545447116#u64),
      (28#i32, 4042322160#u64)]) c w2 g2 28#i32 4042322160#u64 28 hc (by omega)
    (by rw [hg2]; rfl) rfl (by decide)
  refine ⟨w3, ?_, ?_⟩
  · unfold stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0
    refine (loop_cont _ _ _ h1).trans ((loop_cont _ _ _ h2).trans ((loop_cont _ _ _ h3).trans
      (loop_done _ _ _ ?_)))
    show stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0.body _ c w3 g3 = _
    unfold stable_primitives.field.lanes.portable.transpose_bits_loop1_loop0.body
    rw [ite_eq_right (by scalar_tac)]
  · have e1 : w1.val[c.val]! = dswap 7 47851476196393130#u64 w.val[c.val]! := by
      rw [hw1]
      exact set_get_eq _ _ _ (by omega)
    have e2 : w2.val[c.val]! = dswap 14 225176545447116#u64 w1.val[c.val]! := by
      rw [hw2]
      exact set_get_eq _ _ _ (by rw [show w1.val.length = 8 from w1.property]; exact hc)
    rw [hw3, e2, e1, hw2, List.set_set, hw1, List.set_set]
    rfl

/-- **The layers within the words**: every word swapped. -/
theorem swap_all (w : Array Std.U64 8#usize) :
    ∃ out, stable_primitives.field.lanes.portable.transpose_bits_loop1 w
        (Array.make 3#usize [(7#i32, 47851476196393130#u64), (14#i32, 225176545447116#u64),
          (28#i32, 4042322160#u64)]) 0#usize = ok out ∧
      ∀ m, m < 8 → out.val[m]! = swapWord w.val[m]! := by
  have hmax : 64 ≤ Usize.max := by scalar_tac
  unfold stable_primitives.field.lanes.portable.transpose_bits_loop1
  refine Keccak256Proofs.Permutation.loop_induct
    (fun x : Array Std.U64 8#usize × Std.Usize ↦
      stable_primitives.field.lanes.portable.transpose_bits_loop1.body _ x.1 x.2)
    (fun x ↦ x.2.val ≤ 8 ∧ ∀ m, m < 8 →
      x.1.val[m]! = if m < x.2.val then swapWord w.val[m]! else w.val[m]!)
    (fun out ↦ ∀ m, m < 8 → out.val[m]! = swapWord w.val[m]!)
    (fun x ↦ 8 - x.2.val) ?_ (w, 0#usize)
    ⟨Nat.zero_le _, fun m _ ↦ (ite_eq_right (Nat.not_lt_zero m)).symm⟩
  rintro ⟨acc, c⟩ ⟨hc8, hinv⟩
  dsimp only at hc8 hinv
  have hal : acc.val.length = 8 := acc.property
  by_cases hlt : c.val < 8
  swap
  · refine ⟨.done acc, ?_, fun m hm ↦ by rw [hinv m hm, ite_eq_left (by omega)]⟩
    unfold stable_primitives.field.lanes.portable.transpose_bits_loop1.body
    rw [ite_eq_right (by scalar_tac)]
  obtain ⟨w', hw', hw'v⟩ := swap_word acc c hlt
  obtain ⟨c', hc', hc'v⟩ := VerifierProofs.Multilinear.usize_add c 1#usize (by scalar_tac)
  have hc'v' : c'.val = c.val + 1 := hc'v
  refine ⟨.cont (w', c'), ?_, ⟨by show c'.val ≤ 8; omega, fun m hm ↦ ?_⟩,
    by show 8 - c'.val < 8 - c.val; omega⟩
  · unfold stable_primitives.field.lanes.portable.transpose_bits_loop1.body
    rw [ite_eq_left (by scalar_tac)]
    rust_run [hw', hc']
  · show w'.val[m]! = if m < c'.val then _ else _
    rw [hw'v, hc'v']
    by_cases hmc : m = c.val
    · subst hmc
      rw [set_get_eq _ _ _ (by omega), hinv _ hm, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [set_get_ne _ _ _ _ (Ne.symm hmc), hinv m hm]
      by_cases hml : m < c.val
      · rw [ite_eq_left hml, ite_eq_left (by omega)]
      · rw [ite_eq_right hml, ite_eq_right (by omega)]

/-- Where the three layers within a word read a bit from. -/
def swapped (n : ℕ) : ℕ :=
  ssrc 7 47851476196393130 (ssrc 14 225176545447116 (ssrc 28 4042322160 n))

/-- The layers within a word keep a position in the word, and no bit both gives and takes. -/
theorem ssrc_ok : ∀ n < 64,
    (ssrc 28 4042322160 n < 64 ∧ ¬ (Nat.testBit 4042322160 n = true ∧ 28 ≤ n ∧
      Nat.testBit 4042322160 (n - 28) = true)) ∧
    (ssrc 14 225176545447116 n < 64 ∧ ¬ (Nat.testBit 225176545447116 n = true ∧ 14 ≤ n ∧
      Nat.testBit 225176545447116 (n - 14) = true)) ∧
    ¬ (Nat.testBit 47851476196393130 n = true ∧ 7 ≤ n ∧
      Nat.testBit 47851476196393130 (n - 7) = true) := by
  decide

/-- The layers within a word, bit by bit. -/
theorem swapWord_bit (x : Std.U64) (n : ℕ) (hn : n < 64) :
    (swapWord x).bv.getLsbD n = x.bv.getLsbD (swapped n) := by
  obtain ⟨⟨h1, d1⟩, -⟩ := ssrc_ok n hn
  obtain ⟨-, ⟨h2, d2⟩, -⟩ := ssrc_ok _ h1
  obtain ⟨-, -, d3⟩ := ssrc_ok _ h2
  exact (word_swap _ 4042322160#u64 28 n hn d1).trans
    ((word_swap _ 225176545447116#u64 14 _ h1 d2).trans
      (word_swap x 47851476196393130#u64 7 _ h2 d3))

/-- The six layers are the transposition. -/
theorem transposed : ∀ c < 8, ∀ b < 8, ∀ k < 8,
    swapped (8 * b + k) < 64 ∧ gathered (c, swapped (8 * b + k)) = (k, 8 * c + b) := by
  decide

/-- **`transpose_bits` transposes the 8 by 64 bit matrix of its rows**: bit `k` of byte `b` of
word `c` of the result is bit `8c + b` of row `k`. -/
theorem transpose_bits_spec (rows : Array Std.U64 8#usize) :
    ∃ out, stable_primitives.field.lanes.portable.transpose_bits rows = ok out ∧
      ∀ c b k, c < 8 → b < 8 → k < 8 →
        (out.val[c]!).bv.getLsbD (8 * b + k) = (rows.val[k]!).bv.getLsbD (8 * c + b) := by
  obtain ⟨w, hw, hwv⟩ := gather_all rows
  obtain ⟨out, hout, houtv⟩ := swap_all w
  refine ⟨out, ?_, fun c b k hc hb hk ↦ ?_⟩
  · unfold stable_primitives.field.lanes.portable.transpose_bits
    rust_run [hw, hout]
  · obtain ⟨hlt, heq⟩ := transposed c hc b hb k hk
    rw [houtv c hc, swapWord_bit _ _ (by omega)]
    have := hwv c _ hc hlt
    rw [heq] at this
    exact this

end PcsProofs.Basis
