import PcsProofs.Basis.FoldColumns
import PcsProofs.Basis.Patterns

/-!
# `Ring::fold`

A ring's fold of a block of 64 words: entry `m` of the result is the sum of the ring's weights
`e_lo` at the words whose bit `m` is set. The Rust transposes the bits of the words eight at a
time (`transpose_bits`), writes the eight words of each transpose out as 64 bytes, and folds the
64 rows the bytes hold against the tables of `e_lo` (`fold_columns`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A block's words, as machine words. -/
def wordsU (words : Array F64 64#usize) : List Std.U64 := words.val

/-- Byte `m` of column `j`. -/
def byteAt (B : Array (Array Std.U8 64#usize) 8#usize) (j m : ℕ) : Std.U8 := (B.val[j]!).val[m]!

/-- `&mut a[i]`, and the array with a value written back. -/
theorem array_index_mut {T : Type} [Inhabited T] {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  unfold Array.index_mut_usize
  exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i h) _).trans rfl

/-- A byte of the columns after one is written. -/
theorem byteAt_set (B B' : Array (Array Std.U8 64#usize) 8#usize) (a : Array Std.U8 64#usize)
    (j i : ℕ) (x : Std.U8) (hj : j < 8) (hi : i < 64) (hB : B'.val = B.val.set j a)
    (ha : a.val = (B.val[j]!).val.set i x) (j' m : ℕ) :
    byteAt B' j' m = if j' = j ∧ m = i then x else byteAt B j' m := by
  have hBl : B.val.length = 8 := B.property
  have hal : (B.val[j]!).val.length = 64 := (B.val[j]!).property
  unfold byteAt
  rw [hB]
  by_cases hjj : j' = j
  · subst hjj
    rw [set_get_eq _ _ _ (by omega), ha]
    by_cases hm : m = i
    · subst hm
      rw [set_get_eq _ _ _ (by omega), ite_eq_left ⟨rfl, rfl⟩]
    · rw [set_get_ne _ _ _ _ (Ne.symm hm), ite_eq_right (fun h ↦ hm h.2)]
  · rw [set_get_ne _ _ _ _ (Ne.symm hjj), ite_eq_right (fun h ↦ hjj h.1)]

/-- **The bytes of one word**, written to a column. -/
theorem bytes_word (B : Array (Array Std.U8 64#usize) 8#usize) (j k : Std.Usize)
    (word : Array Std.U8 8#usize) (hj : j.val < 8) (hk : k.val < 8) :
    ∃ B', stack_open.basis.Ring.impl.fold_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } B j k word = ok B' ∧
      ∀ j' m, byteAt B' j' m =
        if j' = j.val ∧ 8 * k.val ≤ m ∧ m < 8 * k.val + 8 then word.val[m - 8 * k.val]!
        else byteAt B j' m := by
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have hmax : 64 ≤ Usize.max := by scalar_tac
  unfold stack_open.basis.Ring.impl.fold_loop0_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ 8#usize
    (fun n (acc : Array (Array Std.U8 64#usize) 8#usize) ↦ ∀ j' m, byteAt acc j' m =
      if j' = j.val ∧ 8 * k.val ≤ m ∧ m < 8 * k.val + n then word.val[m - 8 * k.val]!
      else byteAt B j' m) _ ?_ ?_ 0#usize B (by scalar_tac)
    (fun j' m ↦ (ite_eq_right (by
      show ¬ (j' = j.val ∧ 8 * k.val ≤ m ∧ m < 8 * k.val + 0)
      omega)).symm)
  · rintro n acc hn hinv
    refine ⟨acc, ?_, fun j' m ↦ by rw [hinv j' m, hn, h8]⟩
    unfold stack_open.basis.Ring.impl.fold_loop0_loop0_loop0.body
    rust_run [Keccak256Proofs.range_next_ge n 8#usize hn.ge]
  · rintro n acc hn hinv
    have hn' : n.val < 8 := hn
    obtain ⟨n', hn'v, hnext⟩ := Keccak256Proofs.range_next_lt n 8#usize hn
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize k (by
      rw [h8]
      omega)
    have hi1v' : i1.val = 8 * k.val := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 n (by omega)
    have hi2v' : i2.val = 8 * k.val + n.val := by rw [hi2v, hi1v']
    obtain ⟨a1, ha1, ha1v⟩ := array_update acc.val[j.val]! i2 word.val[n.val]! (by
      show i2.val < 64
      omega)
    refine ⟨n', acc.set j a1, hn'v, ?_, fun j' m ↦ ?_⟩
    · unfold stack_open.basis.Ring.impl.fold_loop0_loop0_loop0.body
      rust_run [hnext, Keccak256Proofs.array_index_eq word n hn', hi1, hi2,
        array_index_mut acc j hj, ha1]
    · rw [byteAt_set acc (acc.set j a1) a1 j.val i2.val word.val[n.val]! hj (by omega)
        (by simp) ha1v, hinv j' m, hn'v, hi2v']
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- Bit `b` of byte `n` of a word is bit `8n + b` of the word. -/
theorem leByte_bit (c : Std.U64) (n b : ℕ) (hb : b < 8) :
    (Keccak256Proofs.Sponge.leByte c n).val.testBit b = c.val.testBit (8 * n + b) := by
  rw [Keccak256Proofs.Sponge.leByte_val, show (256 : ℕ) = 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

/-- **The bytes of a column's eight words.** -/
theorem bytes_column (cols : Array (Array Std.U64 8#usize) 8#usize)
    (B : Array (Array Std.U8 64#usize) 8#usize) (j : Std.Usize) (hj : j.val < 8) :
    ∃ B', stack_open.basis.Ring.impl.fold_loop0_loop0
        { start := 0#usize, «end» := 8#usize } cols B j = ok B' ∧
      ∀ j' m, m < 64 → byteAt B' j' m =
        if j' = j.val then Keccak256Proofs.Sponge.leByte ((cols.val[j.val]!).val[m / 8]!) (m % 8)
        else byteAt B j' m := by
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  unfold stack_open.basis.Ring.impl.fold_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ 8#usize
    (fun k (acc : Array (Array Std.U8 64#usize) 8#usize) ↦ ∀ j' m, m < 64 → byteAt acc j' m =
      if j' = j.val ∧ m < 8 * k then
        Keccak256Proofs.Sponge.leByte ((cols.val[j.val]!).val[m / 8]!) (m % 8)
      else byteAt B j' m) _ ?_ ?_ 0#usize B (by scalar_tac)
    (fun j' m _ ↦ (ite_eq_right (by
      show ¬ (j' = j.val ∧ m < 8 * 0)
      omega)).symm)
  · rintro k acc hk hinv
    refine ⟨acc, ?_, fun j' m hm ↦ ?_⟩
    · unfold stack_open.basis.Ring.impl.fold_loop0_loop0.body
      rust_run [Keccak256Proofs.range_next_ge k 8#usize hk.ge]
    · rw [hinv j' m hm, hk, h8]
      by_cases hjj : j' = j.val
      · rw [ite_eq_left ⟨hjj, by omega⟩, ite_eq_left hjj]
      · rw [ite_eq_right (fun h ↦ hjj h.1), ite_eq_right hjj]
  · rintro k acc hk hinv
    have hk' : k.val < 8 := hk
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k 8#usize hk
    obtain ⟨word, hword, hwordv⟩ := u64_le_bytes ((cols.val[j.val]!).val[k.val]!)
    obtain ⟨acc', hacc', hacc'v⟩ := bytes_word acc j k word hj hk'
    refine ⟨k', acc', hk'v, ?_, fun j' m hm ↦ ?_⟩
    · unfold stack_open.basis.Ring.impl.fold_loop0_loop0.body
      rust_run [hnext, Keccak256Proofs.array_index_eq cols j hj,
        Keccak256Proofs.array_index_eq (cols.val[j.val]!) k hk', hword, hacc']
    · have hw : ∀ m, 8 * k.val ≤ m → m < 8 * k.val + 8 → word.val[m - 8 * k.val]! =
          Keccak256Proofs.Sponge.leByte ((cols.val[j.val]!).val[m / 8]!) (m % 8) := by
        intro m h1 h2
        have hd : m / 8 = k.val := by omega
        have hmod : m % 8 = m - 8 * k.val := by omega
        rw [hwordv, hd, hmod, limbBytes, getElem!_pos _ _ (by simp; omega)]
        simp
      rw [hacc'v j' m, hinv j' m hm, hk'v]
      split_ifs <;> first | rfl | (exfalso; omega) | exact hw m (by omega) (by omega)

/-- **The bytes of the columns' words.** -/
theorem bytes_all (cols : Array (Array Std.U64 8#usize) 8#usize)
    (B : Array (Array Std.U8 64#usize) 8#usize) (e : Std.Usize) (he : e.val = 8) :
    ∃ B', stack_open.basis.Ring.impl.fold_loop0 { start := 0#usize, «end» := e } cols B =
        ok B' ∧
      ∀ j m, j < 8 → m < 64 → byteAt B' j m =
        Keccak256Proofs.Sponge.leByte ((cols.val[j]!).val[m / 8]!) (m % 8) := by
  unfold stack_open.basis.Ring.impl.fold_loop0
  refine VerifierProofs.Loops.range_loop _ e
    (fun j (acc : Array (Array Std.U8 64#usize) 8#usize) ↦ ∀ j' m, m < 64 → byteAt acc j' m =
      if j' < j then Keccak256Proofs.Sponge.leByte ((cols.val[j']!).val[m / 8]!) (m % 8)
      else byteAt B j' m) _ ?_ ?_ 0#usize B (by scalar_tac)
    (fun j' m _ ↦ (ite_eq_right (Nat.not_lt_zero j')).symm)
  · rintro j acc hj hinv
    refine ⟨acc, ?_, fun j' m hj' hm ↦ by rw [hinv j' m hm, ite_eq_left (by omega)]⟩
    unfold stack_open.basis.Ring.impl.fold_loop0.body
    rust_run [Keccak256Proofs.range_next_ge j e hj.ge]
  · rintro j acc hj hinv
    have hj' : j.val < 8 := by omega
    obtain ⟨j', hj'v, hnext⟩ := Keccak256Proofs.range_next_lt j e hj
    obtain ⟨acc', hacc', hacc'v⟩ := bytes_column cols acc j hj'
    refine ⟨j', acc', hj'v, ?_, fun i m hm ↦ ?_⟩
    · unfold stack_open.basis.Ring.impl.fold_loop0.body
      rust_run [hnext, hacc']
    · rw [hacc'v i m hm, hinv i m hm, hj'v]
      split_ifs <;> first | rfl | (exfalso; omega) | ((obtain rfl : i = j.val := (by omega)); rfl)

/-- **The transposes of a block's words**, eight at a time: bit `k` of byte `b` of word `c` of
column `j` is bit `8c + b` of word `8j + k`. -/
theorem fold_cols (words : Array F64 64#usize) :
    ∃ cols : Array (Array Std.U64 8#usize) 8#usize, core.array.from_fn 8#usize
        stack_open.basis.Ring.fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU648
        words = ok cols ∧
      ∀ j c b k, j < 8 → c < 8 → b < 8 → k < 8 →
        (((cols.val[j]!).val[c]!).bv.getLsbD (8 * b + k)) =
          ((wordsU words)[8 * j + k]!).bv.getLsbD (8 * c + b) := by
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have hmax : 64 ≤ Usize.max := by scalar_tac
  have hwl : (wordsU words).length = 64 := words.property
  obtain ⟨cols, hcols, hcolsv⟩ := Keccak256Proofs.from_fn_pred 8#usize
    stack_open.basis.Ring.fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU648 words
    (fun j (r : Array Std.U64 8#usize) ↦ ∀ c b k, c < 8 → b < 8 → k < 8 →
      ((r.val[c]!).bv.getLsbD (8 * b + k)) = ((wordsU words)[8 * j + k]!).bv.getLsbD (8 * c + b))
    (fun j hj ↦ by
      have hj' : j.val < 8 := hj
      obtain ⟨rows, hrows, hrowsv⟩ := Keccak256Proofs.from_fn_eq 8#usize
        stack_open.basis.Ring.fold.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (words, j) (fun k ↦ (wordsU words)[8 * j.val + k]!) (fun k hk ↦ by
          have hk' : k.val < 8 := hk
          obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize j (by
            rw [h8]
            omega)
          have hi1v' : i1.val = 8 * j.val := hi1v
          obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 k (by omega)
          have hi2v' : i2.val = 8 * j.val + k.val := by rw [hi2v, hi1v']
          show stack_open.basis.Ring.fold.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
            (words, j) k = _
          unfold stack_open.basis.Ring.fold.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          have hidx : Array.index_usize (show Array Std.U64 64#usize from words) i2 =
              ok ((wordsU words)[8 * j.val + k.val]!) := by
            rw [← hi2v']
            exact Keccak256Proofs.array_index_eq (show Array Std.U64 64#usize from words) i2
              (by show i2.val < 64; omega)
          rust_run [hi1, hi2, hidx])
      obtain ⟨out, hout, houtv⟩ := transpose_bits_spec rows
      refine ⟨out, ?_, fun c b k hc hb hk ↦ ?_⟩
      · show stack_open.basis.Ring.fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU648.call_mut
          words j = _
        unfold stack_open.basis.Ring.fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU648.call_mut
        rust_run [hrows, hout]
      · rw [houtv c b k hc hb hk, hrowsv, h8, getElem!_pos _ _ (by simp; exact hk)]
        simp)
  exact ⟨cols, hcols, fun j c b k hj hc hb hk ↦ hcolsv j hj c b k hc hb hk⟩

/-- **`Ring::fold` folds a block's bit rows**: entry `m` is the sum of the weights at the words
whose bit `m` is set. -/
theorem ring_fold_spec (ring : stack_open.basis.Ring) (ws : List E)
    (hbf : BitFoldIs ring.fold ws) (hws : ws.length = 64) (words : Array F64 64#usize) :
    ∃ a, stack_open.basis.Ring.impl.fold ring words = ok a ∧
      ∀ m, m < 64 → (lanesE a).getD m 0 =
        ∑ x ∈ Finset.range 64, if ((wordsU words)[x]!).val.testBit m then ws.getD x 0 else 0 := by
  have hlen : ring.fold.tables.val.length = 8 := by
    have := hbf.1
    omega
  obtain ⟨cols, hcols, hcolsv⟩ := fold_cols words
  obtain ⟨a0, ha0, -⟩ := Keccak256Proofs.array_repeat 64#usize core.U8.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u8
  obtain ⟨B, hB, -⟩ := Keccak256Proofs.array_repeat 8#usize
    (core.Array.Insts.CoreCloneClone 64#usize core.U8.Insts.CoreCloneClone)
    (fun y ↦ Keccak256Proofs.array_clone _ (fun _ ↦ rfl) y) a0
  obtain ⟨e, he, hev⟩ := VerifierProofs.KeccakGkr.usize_div 64#usize 8#usize (by decide)
  obtain ⟨B1, hB1, hB1v⟩ := bytes_all cols B e hev
  obtain ⟨z, hz, -⟩ := Keccak256Proofs.array_repeat 64#usize
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    (⟨0#u64, 0#u64, 0#u64⟩ : F192)
  obtain ⟨folded, hfolded, hfoldedv⟩ := fold_columns_spec ring.fold ws hbf hlen B1 z
  obtain ⟨a, ha, hav⟩ := in_lanes_eq folded
  refine ⟨a, ?_, fun m hm ↦ ?_⟩
  · unfold stack_open.basis.Ring.impl.fold
    rust_run [hcols, ha0, hB, BLOCK_eq, he, hB1, Field.zero_eq, hz, hfolded, ha]
  · have hfl : folded.val.length = 64 := folded.property
    have hget : (es folded.val).getD m 0 = toE folded.val[m]! := by
      rw [getElem!_pos _ _ (by omega)]
      simp [es, List.getD_eq_getElem?_getD, hfl, hm]
    rw [hav, hget, hfoldedv m hm]
    refine Eq.trans ?_ (Multilinear.sum_range_rows 8 8 _).symm
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hj' : j < 8 := Finset.mem_range.1 hj
    have hb' : b < 8 := Finset.mem_range.1 hb
    have hbit : ((B1.val[j]!).val[m]!).val.testBit b =
        ((wordsU words)[j * 8 + b]!).val.testBit m := by
      have h1 := hB1v j m hj' hm
      unfold byteAt at h1
      rw [h1, leByte_bit _ _ _ hb']
      have h2 := hcolsv j (m / 8) (m % 8) b hj' (by omega) (Nat.mod_lt _ (by omega)) hb'
      have h3 : 8 * (m / 8) + m % 8 = m := by omega
      rw [h3, Nat.mul_comm 8 j] at h2
      exact h2
    rw [hbit, Nat.mul_comm 8 j]

end PcsProofs.Basis
