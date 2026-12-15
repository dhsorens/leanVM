import VerifierProofs.Layout.Keccak
import VerifierProofs.KeccakGkr.Words
import VerifierProofs.Layout.Slot

/-!
# `tables`: the statement's tables

Each Rust table against the statement's table of the same opcode: its flushes (`Instr.lean`,
`Keccak.lean`) and its padding row, zero but for `KECCAK`'s output words, which `tables` writes
from the permutation of the zero state.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep)
open VerifierProofs.Library

theorem OP_XOR_eq : layout.OP_XOR = 0#usize := by unfold layout.OP_XOR; rfl

theorem OP_MUL_eq : layout.OP_MUL = 1#usize := by unfold layout.OP_MUL; rfl

/-- **`table`**: the opcode, the flushes, and a zero row of the table's width. -/
theorem table_spec (opcode w : Std.Usize)
    (hw : (Array.make 6#usize [15#usize, 15#usize, 8#usize, 15#usize, 14#usize, 128#usize] :
      Array Std.Usize 6#usize).val[opcode.val]? = some w) (f : layout.Flushes) :
    ∃ t, layout.table opcode f = ok t ∧ t.opcode = opcode ∧ t.flushes = f ∧
      t.padding.val.length = w.val ∧ ∀ e ∈ t.padding.val, toE e = 0 := by
  obtain ⟨e, he, hev⟩ := E.ZERO_spec
  obtain ⟨v, hv, hvv⟩ := Library.from_elem field.E.Insts.CoreCloneClone (fun _ ↦ rfl) e w
  unfold layout.table
  rust_steps [TABLE_WIDTHS_eq, cols_at _ opcode w hw, he, hv]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · show v.val.length = _
    rw [hvv, List.length_replicate]
  · intro x hx
    rw [show x = e from List.eq_of_mem_replicate (hvv ▸ hx), hev]

/-- A table outside `KECCAK` with a zero row and the statement's flushes stands for the
statement's. -/
theorem tableFull_of {t : layout.Table} {T : Table} {n : ℕ} (hop : t.opcode.val = T.opcode)
    (hk : T.opcode ≠ opKeccak) (hlen : t.padding.val.length = T.width)
    (hzero : ∀ e ∈ t.padding.val, toE e = 0) (hf : FlushesRep T.width n t.flushes T.flushes) :
    TableFull t T where
  opcode := hop
  padding := by
    refine List.ext_getElem (by simp [Table.padding, hlen]) fun i h1 h2 ↦ ?_
    simp [Table.padding, hk, hzero _ (List.getElem_mem _)]
  push := hf.push
  pull := hf.pull

/-- The output word a `u64` holds, as the padding row holds it. -/
def wordE (words : List Std.U64) (n : ℕ) : E := ⟨⟨lane words[n]!⟩, ⟨lane 0#u64⟩, ⟨lane 0#u64⟩⟩

/-- **`tables`' loop** writes the output words into `KECCAK`'s padding row, from `KECCAK_OUT`
on. -/
theorem tables_loop_spec (base e : Std.Usize) (hbase : base.val = 41) (he : e.val = 35)
    (words : Array Std.U64 35#usize) (t : layout.Table) (hlen : t.padding.val.length = 128)
    (hzero : ∀ x ∈ t.padding.val, toE x = 0) :
    ∃ t', layout.tables_loop base { start := 0#usize, «end» := e } t words = ok t' ∧
      t'.opcode = t.opcode ∧ t'.flushes = t.flushes ∧
      t'.padding.val.map toE = (List.range 128).map fun p ↦
        if 41 ≤ p ∧ p < 41 + 35 then wordE words.val (p - 41) else 0 := by
  unfold layout.tables_loop
  refine Loops.range_loop _ e
    (fun j (t' : layout.Table) ↦ t'.opcode = t.opcode ∧ t'.flushes = t.flushes ∧
      t'.padding.val.map toE = (List.range 128).map fun p ↦
        if 41 ≤ p ∧ p < 41 + j then wordE words.val (p - 41) else 0)
    _ ?_ ?_ 0#usize t (by scalar_tac) ⟨rfl, rfl, ?_⟩
  · intro i t' hi hinv
    refine ⟨t', (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hi, he] at hinv
    exact hinv
  · intro i t' hi ⟨hop, hfl, hpad⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    have hi35 : i.val < 35 := by omega
    obtain ⟨x, hx, hxv⟩ := Layout.array_index words i (by
      rw [words.property]
      exact hi35)
    obtain ⟨c, hc, hcv⟩ := E.new_spec x 0#u64 0#u64
    obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_add base i (by scalar_tac)
    have hlen' : t'.padding.val.length = 128 := by
      have := congrArg List.length hpad
      simpa using this
    obtain ⟨y, back, hback, -, hbackv⟩ := Library.vec_index_mut t'.padding i2 (by
      show i2.val < t'.padding.val.length
      omega)
    refine ⟨i', { t' with padding := back c }, hi', ?_, hop, hfl, ?_⟩
    · show layout.tables_loop.body base words _ t' = _
      unfold layout.tables_loop.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq hc _).trans
        ((bind_of_eq hi2 _).trans ((bind_of_eq hback _).trans rfl))))
    · show (back c).val.map toE = _
      rw [hbackv, List.map_set, hpad, hi', hi2v, hbase, hcv]
      refine List.ext_getElem (by simp) fun n h1 h2 ↦ ?_
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hn : 41 + i.val = n
      · subst hn
        have hw : wordE words.val i.val = ⟨⟨lane x⟩, ⟨lane 0#u64⟩, ⟨lane 0#u64⟩⟩ := by
          simp [wordE, hxv]
        simp [hw]
      · have hiff : (41 ≤ n ∧ n < 41 + i.val) ↔ (41 ≤ n ∧ n < 41 + (i.val + 1)) := by omega
        simp only [hn, ↓reduceIte, hiff]
  · refine List.ext_getElem (by simp [hlen]) fun n h1 h2 ↦ ?_
    simp [hzero _ (List.getElem_mem _)]

/-- The zero state. -/
theorem toState_zero (a : Array Std.U64 25#usize) (h : a.val = List.replicate 25 0#u64) :
    toState a = Vector.replicate 25 0 := by
  refine Vector.ext fun i hi ↦ ?_
  simp only [toState, Vector.getElem_ofFn, Vector.getElem_replicate, h,
    getElem!_pos (List.replicate 25 0#u64) i (by simpa using hi), List.getElem_replicate]
  rfl

/-- **`KECCAK`'s padding row**: the statement's, the output words of the permutation of the zero
state. -/
theorem keccak_padding (words : Array Std.U64 35#usize)
    (hwords : words.val.map lane = outputWords (keccakF1600 (Vector.replicate 25 0))) :
    ((List.range 128).map fun p ↦
      if 41 ≤ p ∧ p < 41 + 35 then wordE words.val (p - 41) else 0) =
      (⟨opKeccak, keccakColumns, flushesKeccak, fun _ ↦ []⟩ : Table).padding := by
  have hw : (⟨opKeccak, keccakColumns, flushesKeccak, fun _ ↦ []⟩ : Table).width = 128 := by
    decide +kernel
  simp only [Table.padding, hw, keccak_cols.2.1, KeccakGkr.keccakOutputWords_eq, ← hwords,
    true_and]
  refine List.map_congr_left fun p _ ↦ ?_
  by_cases hp : 41 ≤ p ∧ p < 41 + 35
  · have hlt : p - 41 < words.val.length := by
      rw [words.property]
      show p - 41 < 35
      omega
    simp only [hp, and_self, ↓reduceIte, wordE, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
      getElem!_pos words.val (p - 41) hlt,
      eOfNat, ofK, K.ofBits, UInt64.ofNat_toNat]
    rfl
  · simp only [hp, ↓reduceIte]

/-- **`tables`**: the statement's tables, in every field. -/
theorem tables_spec : ∃ ts, layout.tables = ok ts ∧ List.Forall₂ TableFull ts.val tables := by
  obtain ⟨fk, hfk, hfkr⟩ := flushes_keccak_spec
  obtain ⟨k1, hk1, hk1op, hk1f, hk1len, hk1zero⟩ := table_spec 5#usize 128#usize rfl fk
  obtain ⟨out0, hout0, hout0v⟩ := Keccak256Proofs.array_repeat 25#usize
    core.U64.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u64
  obtain ⟨out1, hout1, hout1v⟩ := Hash.keccak_f_eq out0
  rw [toState_zero out0 hout0v] at hout1v
  obtain ⟨words, hwords, hwordsv⟩ := KeccakGkr.output_words_spec out1
  rw [hout1v] at hwordsv
  have h35 : 76#usize - 41#usize = ok 35#usize := KeccakGkr.usize_ok_of_val _ (by step*)
  have hmin : (if (35#usize : Std.Usize).val ≤ (Slice.len words.to_slice).val then 35#usize
      else Slice.len words.to_slice) = 35#usize := by
    simp
  obtain ⟨k2, hk2, hk2op, hk2f, hk2pad⟩ := tables_loop_spec 41#usize 35#usize rfl rfl words k1
    hk1len hk1zero
  obtain ⟨f1, hf1, hf1r⟩ := flushes_arith_spec 0#usize false
  obtain ⟨t0, ht0, ht0op, ht0f, ht0len, ht0zero⟩ := table_spec 0#usize 15#usize rfl f1
  obtain ⟨f2, hf2, hf2r⟩ := flushes_arith_spec 1#usize true
  obtain ⟨t1, ht1, ht1op, ht1f, ht1len, ht1zero⟩ := table_spec 1#usize 15#usize rfl f2
  obtain ⟨f3, hf3, hf3r⟩ := flushes_set_spec
  obtain ⟨t2, ht2, ht2op, ht2f, ht2len, ht2zero⟩ := table_spec 2#usize 8#usize rfl f3
  obtain ⟨f4, hf4, hf4r⟩ := flushes_deref_spec
  obtain ⟨t3, ht3, ht3op, ht3f, ht3len, ht3zero⟩ := table_spec 3#usize 15#usize rfl f4
  obtain ⟨f5, hf5, hf5r⟩ := flushes_jump_spec
  obtain ⟨t4, ht4, ht4op, ht4f, ht4len, ht4zero⟩ := table_spec 4#usize 14#usize rfl f5
  unfold layout.tables
  simp only [OP_KECCAK_eq, OP_XOR_eq, OP_MUL_eq, OP_SET_eq, OP_DEREF_eq, OP_JUMP_eq]
  rust_steps [hfk, hk1, hout0, hout1, hwords, KECCAK_INW_eq, KECCAK_OUT_eq, h35,
    (rfl : core.array.Array.as_slice words = ok words.to_slice), Library.slice_len _,
    (Keccak256Proofs.Hasher.usize_min _ _).trans (congrArg ok hmin), hk2, hf1, ht0, hf2, ht1,
    hf3, ht2, hf4, ht3, hf5, ht4, lift_eq _]
  refine ⟨_, Whir.into_vec_ok _, ?_⟩
  show List.Forall₂ TableFull [t0, t1, t2, t3, t4, k2] tables
  unfold tables
  refine .cons (tableFull_of (by rw [ht0op]; rfl) (by decide) ht0len ht0zero (ht0f ▸ hf1r))
    (.cons (tableFull_of (by rw [ht1op]; rfl) (by decide) ht1len ht1zero (ht1f ▸ hf2r))
    (.cons (tableFull_of (by rw [ht2op]; rfl) (by decide) ht2len ht2zero (ht2f ▸ hf3r))
    (.cons (tableFull_of (by rw [ht3op]; rfl) (by decide) ht3len ht3zero (ht3f ▸ hf4r))
    (.cons (tableFull_of (by rw [ht4op]; rfl) (by decide) ht4len ht4zero (ht4f ▸ hf5r))
    (.cons ?_ .nil)))))
  exact {
    opcode := by rw [hk2op, hk1op]; rfl
    padding := hk2pad.trans (keccak_padding words hwordsv)
    push := by rw [hk2f, hk1f]; exact hfkr.push
    pull := by rw [hk2f, hk1f]; exact hfkr.pull }

end VerifierProofs.Layout
