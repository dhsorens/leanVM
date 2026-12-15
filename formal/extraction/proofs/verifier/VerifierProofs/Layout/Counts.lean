import VerifierProofs.Layout.Table

/-!
# A table's count columns

`Table::count_columns`, which reads the columns' range off `COUNT_COLUMNS` by the opcode, against
the statement's `Table.countColumns`, the columns whose name starts with `cnt`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.KeccakGkr (usize_ok_of_val)

/-- Each table's count columns, from the first to before the end. -/
def countRanges : List (ℕ × ℕ) := [(11, 15), (11, 15), (6, 8), (11, 15), (8, 12), (97, 128)]

theorem COUNT_COLUMNS_eq : layout.COUNT_COLUMNS = ok (Array.make 6#usize [
    (11#usize, 15#usize), (11#usize, 15#usize), (6#usize, 8#usize), (11#usize, 15#usize),
    (8#usize, 12#usize), (97#usize, 128#usize)]) := by
  have h : 127#usize + 1#usize = ok 128#usize := usize_ok_of_val _ (by step*)
  unfold layout.COUNT_COLUMNS
  rw [KECCAK_CNT_BC_eq, KECCAK_CNT_eq]
  exact (bind_of_eq (v := 127#usize) rfl _).trans ((bind_of_eq h _).trans
    (bind_of_eq (v := 97#usize) rfl _))

/-- The statement's count columns are the ranges the Rust reads. -/
theorem countColumns_eq : tables.map Table.countColumns =
    countRanges.map fun p ↦ List.range' p.1 (p.2 - p.1) := by
  decide +kernel

/-- **`count_columns`' loop**: the columns from `start` to before `end`. -/
theorem count_columns_loop_spec (s e : Std.Usize) (acc : alloc.vec.Vec Std.Usize)
    (hacc : acc.val = []) (hs : s.val ≤ e.val) :
    ∃ r, layout.Table.count_columns_loop { start := s, «end» := e } acc = ok r ∧
      r.val.map (·.val) = List.range' s.val (e.val - s.val) := by
  unfold layout.Table.count_columns_loop
  refine Loops.range_loop _ e
    (fun i (a : alloc.vec.Vec Std.Usize) ↦ s.val ≤ i ∧
      a.val.map (·.val) = List.range' s.val (i - s.val)) _ ?_ ?_
    s acc hs ⟨le_refl _, by simp [hacc]⟩
  · rintro i a hi ⟨-, hinv⟩
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, hi]
  · rintro i a hi ⟨hsi, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    have hlen : a.val.length = i.val - s.val := by
      have := congrArg List.length hinv
      rwa [List.length_map, List.length_range'] at this
    obtain ⟨a', hpush, ha'⟩ := Loops.vec_push a i (by
      show a.val.length < _
      scalar_tac)
    refine ⟨i', a', hi', ?_, by omega, ?_⟩
    · unfold layout.Table.count_columns_loop.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hpush _).trans rfl)
    · rw [ha', List.map_append, hinv, hi', show i.val + 1 - s.val = (i.val - s.val) + 1 by omega,
        List.range'_concat]
      simp only [List.map_cons, List.map_nil, Nat.one_mul]
      congr 2
      omega

/-- **`Table::count_columns`**: the statement's `Table.countColumns`, of the table of the same
opcode. -/
theorem count_columns_spec (t : layout.Table) (T : Table) (hT : T ∈ tables)
    (hop : t.opcode.val = T.opcode) :
    ∃ v, layout.Table.count_columns t = ok v ∧ v.val.map (·.val) = T.countColumns ∧
      ∀ c ∈ v.val, c.val < T.width := by
  have hlt := opcode_lt hT
  obtain ⟨p, hp, hpv⟩ := array_index (Array.make 6#usize [
    (11#usize, 15#usize), (11#usize, 15#usize), (6#usize, 8#usize), (11#usize, 15#usize),
    (8#usize, 12#usize), (97#usize, 128#usize)] : Array (Std.Usize × Std.Usize) 6#usize)
    t.opcode (by rw [hop]; exact hlt)
  have hrange : countRanges[T.opcode]? = some (p.1.val, p.2.val) := by
    have : countRanges = ([(11#usize, 15#usize), (11#usize, 15#usize), (6#usize, 8#usize),
        (11#usize, 15#usize), (8#usize, 12#usize), (97#usize, 128#usize)] :
        List (Std.Usize × Std.Usize)).map fun p ↦ (p.1.val, p.2.val) := rfl
    rw [this, List.getElem?_map, ← hop]
    exact congrArg (Option.map fun p : Std.Usize × Std.Usize ↦ (p.1.val, p.2.val)) hpv
  have hcols : T.countColumns = List.range' p.1.val (p.2.val - p.1.val) := by
    have h := congrArg (·[T.opcode]?) countColumns_eq
    simp only [List.getElem?_map, tables_opcode T hT, hrange, Option.map_some] at h
    exact Option.some.inj h
  have hbound : p.1.val ≤ p.2.val ∧ p.2.val ≤ T.width := by
    have hw := congrArg (·[T.opcode]?) tableWidths_eq
    simp only [List.getElem?_map, tables_opcode T hT, Option.map_some] at hw
    have hmem := List.mem_of_getElem? hrange
    have hmem' := List.getElem?_eq_some_iff.mp hrange
    obtain ⟨hlt', hget⟩ := hmem'
    have h6 : T.opcode < 6 := hlt
    interval_cases hT' : T.opcode <;> simp [countRanges] at hget <;>
      simp at hw <;> omega
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new Std.Usize
  obtain ⟨r, hr, hrv⟩ := count_columns_loop_spec p.1 p.2 v0 hv0v hbound.1
  refine ⟨r, ?_, by rw [hrv, hcols], ?_⟩
  · unfold layout.Table.count_columns
    rw [COUNT_COLUMNS_eq]
    exact (bind_of_eq (v := _) rfl _).trans ((bind_of_eq hp _).trans ((bind_of_eq hv0 _).trans hr))
  · intro c hc
    have : c.val ∈ List.range' p.1.val (p.2.val - p.1.val) := by
      rw [← hrv]
      exact List.mem_map_of_mem hc
    rw [List.mem_range'_1] at this
    omega

end VerifierProofs.Layout
