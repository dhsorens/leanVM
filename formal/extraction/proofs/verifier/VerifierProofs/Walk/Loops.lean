import VerifierProofs.StackOpening
import VerifierProofs.Bus.Table

/-!
# The walk's loops

The loops `patches/pre/15-walk-loops-by-index.patch` gives `walk` in place of its iterator
adapters, each against what the statement's `verifyExecution`
(`formal/Statement/Verifier/Lib.lean`) computes at the same place: the announced scalars' limbs
(`high_limbs_are_zero`, `low_limbs`), the tables' column claims (`push_table_claims`), the public
input's claims (`push_public_claims`) and the claims with a placement (`push_stack_claims`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Walk

open VerifierProofs.Bus (toColumnClaim toTableRows)

/-! ## The announced scalars -/

/-- A scalar is a word, its two high limbs zero. -/
def IsWord (e : field.E) : Prop := e.c1 = 0#u64 ∧ e.c2 = 0#u64

instance (e : field.E) : Decidable (IsWord e) := inferInstanceAs (Decidable (_ ∧ _))

/-- **`high_limbs_are_zero`**: whether every scalar is a word. -/
theorem high_limbs_are_zero_spec (announced : Slice field.E) :
    high_limbs_are_zero announced = ok (decide (∀ e ∈ announced.val, IsWord e)) := by
  have hloop : ∃ r, high_limbs_are_zero_loop { start := 0#usize, «end» := Slice.len announced }
      announced true = ok r ∧ r = decide (∀ e ∈ announced.val, IsWord e) := by
    unfold high_limbs_are_zero_loop
    refine Loops.range_loop _ (Slice.len announced)
      (fun i (zero : Bool) ↦ zero = decide (∀ e ∈ announced.val.take i, IsWord e)) _ ?_ ?_
      0#usize true (by scalar_tac) (by simp)
    · intro i zero hi hinv
      refine ⟨zero, ?_, ?_⟩
      · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
      · have hi2 : announced.val.length ≤ i.val := by simpa using hi.ge
        rw [hinv, List.take_of_length_le hi2]
    · intro i zero hi hinv
      obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len announced) hi
      obtain ⟨e, he, hev⟩ := Library.slice_index announced i (by simpa using hi)
      have hi2 : i.val < announced.val.length := by simpa using hi
      have htake : announced.val.take (i.val + 1) = announced.val.take i.val ++ [e] := by
        rw [List.take_add_one, hev]; rfl
      refine ⟨i', zero && decide (IsWord e), hi', ?_, ?_⟩
      · refine (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ?_)
        by_cases h1 : e.c1 = 0#u64 <;> by_cases h2 : e.c2 = 0#u64 <;>
          simp [IsWord, h1, h2]
      · rw [hi', htake, hinv, ← Bool.decide_and]
        refine decide_eq_decide.mpr ?_
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun h x hx ↦ hx.elim (h.1 x) (· ▸ h.2),
          fun h ↦ ⟨fun x hx ↦ h x (.inl hx), h e (.inr rfl)⟩⟩
  obtain ⟨r, hr, rfl⟩ := hloop
  unfold high_limbs_are_zero
  exact (bind_of_eq (Library.slice_len announced) _).trans hr

/-- A Rust scalar is a word exactly when the statement's has its two high limbs zero. -/
theorem isWord_iff (e : field.E) : IsWord e ↔ (toE e).limb 1 = 0 ∧ (toE e).limb 2 = 0 := by
  have h : ∀ x : Std.U64, (⟨lane x⟩ : K) = 0 ↔ x = 0#u64 := fun x ↦ by
    have hz : verifier.field.K.ZERO = 0#u64 := by unfold verifier.field.K.ZERO; rfl
    rw [← K.ZERO_spec, hz]
    exact toK_inj (a := x) (b := 0#u64)
  have h1 : (toE e).limb 1 = ⟨lane e.c1⟩ := rfl
  have h2 : (toE e).limb 2 = ⟨lane e.c2⟩ := rfl
  rw [h1, h2, h, h]
  rfl

/-- **`low_limbs`**: the scalars' low limbs, in order. -/
theorem low_limbs_spec (values : Slice field.E) :
    ∃ limbs, low_limbs values = ok limbs ∧ limbs.val = values.val.map (·.c0) := by
  unfold low_limbs low_limbs_loop
  rust_steps [Library.slice_len values, Whir.with_capacity_ok Std.U64 (Slice.len values)]
  refine Loops.range_loop _ (Slice.len values)
    (fun i (acc : alloc.vec.Vec Std.U64) ↦ acc.val = (values.val.take i).map (·.c0)) _ ?_ ?_
    0#usize (Slice.new Std.U64) (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : values.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len values) hi
    obtain ⟨e, he, hev⟩ := Library.slice_index values i (by simpa using hi)
    have hi2 : i.val < values.val.length := by simpa using hi
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc e.c0 (by
      have := values.property
      simp [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hpush _).trans rfl))
    · rw [hacc', hinv, hi', List.take_add_one]
      simp [hev]

/-! ## The tables' column claims -/

/-- One table's column claims: a claim per evaluation, on the columns from `base` on, at the
table's point. -/
def tableClaims (base : ℕ) (row : List E × List E) : List ColumnClaim :=
  row.2.zipIdx.map fun (value, column) ↦ ⟨base + column, row.1, value⟩

theorem tableColumnClaims_eq (evaluations : List (List E × List E)) :
    tableColumnClaims evaluations =
      (globalColumnBases.zip evaluations).flatMap fun p ↦ tableClaims p.1 p.2 := rfl

theorem tableClaims_take_succ (base : ℕ) (point : List E) (values : List E) (i : ℕ) (x : E)
    (h : values[i]? = some x) :
    tableClaims base (point, values.take (i + 1)) =
      tableClaims base (point, values.take i) ++ [⟨base + i, point, x⟩] := by
  simp only [tableClaims]
  rw [Bus.zipIdx_take_succ values i x h, List.map_append]
  rfl

/-- One table's claims, pushed: the inner loop of `push_table_claims`. -/
theorem push_table_claims_inner (a : Array Std.Usize 6#usize)
    (evaluations : Slice (alloc.vec.Vec field.E × alloc.vec.Vec field.E)) (table : Std.Usize)
    (row : alloc.vec.Vec field.E × alloc.vec.Vec field.E) (ht : table.val < 6)
    (hrow : evaluations.val[table.val]? = some row) (claims : alloc.vec.Vec bus.ColumnClaim)
    (hroom : claims.length + row.2.length ≤ Usize.max)
    (hbase : a.val[table.val]!.val + row.2.length ≤ Usize.max) :
    ∃ v, push_table_claims_loop0_loop0 a { start := 0#usize, «end» := Slice.len row.2 } claims
        evaluations table = ok v ∧
      v.val.map toColumnClaim = claims.val.map toColumnClaim ++
        tableClaims a.val[table.val]!.val (toEs row.1, toEs row.2) := by
  have hlt : table.val < evaluations.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simpa [Slice.length] using hge)] at hrow
    cases hrow
  obtain ⟨row', hrow', hrowv⟩ := Library.slice_index evaluations table hlt
  have hrow'' : row' = row := by rw [hrow] at hrowv; exact (Option.some.inj hrowv).symm
  rw [hrow''] at hrow'
  unfold push_table_claims_loop0_loop0
  refine Loops.range_loop _ (Slice.len row.2)
    (fun i (acc : alloc.vec.Vec bus.ColumnClaim) ↦ acc.length = claims.length + i ∧
      acc.val.map toColumnClaim = claims.val.map toColumnClaim ++
        tableClaims a.val[table.val]!.val (toEs row.1, (toEs row.2).take i)) _ ?_ ?_
    0#usize claims (by scalar_tac) ⟨rfl, by simp [tableClaims]⟩
  · rintro i acc hi ⟨-, hinv⟩
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : (toEs row.2).length ≤ i.val := by simpa [toEs] using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · rintro i acc hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len row.2) hi
    have hi2 : i.val < row.2.length := by simpa using hi
    obtain ⟨column, hcolumn, hcolumnv⟩ := Multilinear.usize_add a.val[table.val]! i (by omega)
    obtain ⟨e, he, hev⟩ := Library.vec_index row.2 i hi2
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc
      ({ column := column, point := row.1, value := e } : bus.ColumnClaim) (by omega)
    refine ⟨i', acc', hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans
        ((bind_of_eq (Keccak256Proofs.Hasher.array_index_usize a table (by scalar_tac)) _).trans
        ((bind_of_eq hcolumn _).trans ((bind_of_eq hrow' _).trans
        ((bind_of_eq (Merkle.vec_clone _ (fun _ ↦ rfl) row.1) _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hpush _).trans rfl))))))
    · have := congrArg List.length hacc'
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [Slice.length] at hlen ⊢
      omega
    · rw [hacc', List.map_append, hinv, hi', List.append_assoc,
        tableClaims_take_succ _ _ _ _ (toE e) (by simp [toEs, hev])]
      simp [toColumnClaim, hcolumnv]

/-- **`push_table_claims`** appends the statement's `tableColumnClaims` of the tables'
evaluations. The Rust adds a column's index to its table's base and pushes a claim per column,
in a `usize`: `hbases` and `hroom`. -/
theorem push_table_claims_spec (claims : alloc.vec.Vec bus.ColumnClaim)
    (evaluations : Slice (alloc.vec.Vec field.E × alloc.vec.Vec field.E))
    (a : Array Std.Usize 6#usize) (ha : layout.GLOBAL_COLUMN_BASES = ok a)
    (hav : a.val.map (·.val) = globalColumnBases) (hbases : ∀ base ∈ a.val, base.val ≤ 2 ^ 16)
    (hroom : claims.length + (evaluations.val.map (·.2.length)).sum + 2 ^ 16 ≤ Usize.max) :
    ∃ v, push_table_claims claims evaluations = ok v ∧
      v.val.map toColumnClaim =
        claims.val.map toColumnClaim ++ tableColumnClaims (toTableRows evaluations) := by
  have hal : a.val.length = 6 := by simp
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice a
  obtain ⟨n, hn, hnv⟩ := Whir.Queries.usize_min (Slice.len s) (Slice.len evaluations)
  have hnv' : n.val = min 6 evaluations.val.length := by
    rw [hnv]; simp [hsv]
  unfold push_table_claims push_table_claims_loop0
  rust_steps [ha, hs, Library.slice_len s, Library.slice_len evaluations, hn]
  set rows := toTableRows evaluations with hrows
  have hzipl : (globalColumnBases.zip rows).length = n.val := by
    rw [List.length_zip, ← hav, hnv', hrows]
    simp [toTableRows]
  refine Loops.range_loop _ n
    (fun i (acc : alloc.vec.Vec bus.ColumnClaim) ↦
      acc.length = claims.length + ((evaluations.val.take i).map (·.2.length)).sum ∧
      acc.val.map toColumnClaim = claims.val.map toColumnClaim ++
        ((globalColumnBases.zip rows).take i).flatMap fun p ↦ tableClaims p.1 p.2) _ ?_ ?_
    0#usize claims (by scalar_tac) ⟨by simp, by simp⟩
  · rintro i acc hi ⟨-, hinv⟩
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · rw [hinv, tableColumnClaims_eq, List.take_of_length_le (by omega)]
  · rintro i acc hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i n hi
    have hi6 : i.val < 6 := by omega
    have hie : i.val < evaluations.length := by simp only [Slice.length]; omega
    obtain ⟨row, hrow, hrowv⟩ := Library.slice_index evaluations i hie
    have hsum := Bus.sum_take_succ (evaluations.val.map (·.2.length)) i.val row.2.length
      (by simp [hrowv])
    have hle := Bus.sum_take_le (evaluations.val.map (·.2.length)) (i.val + 1)
    rw [← List.map_take] at hsum hle
    rw [← List.map_take] at hsum
    have hbase : a.val[i.val]!.val ≤ 2 ^ 16 :=
      hbases _ (by rw [getElem!_pos a.val i.val (by omega)]; exact List.getElem_mem _)
    obtain ⟨acc', hacc', hacc'l, hacc'v⟩ : ∃ acc' : alloc.vec.Vec bus.ColumnClaim,
        push_table_claims_loop0_loop0 a { start := 0#usize, «end» := Slice.len row.2 } acc
          evaluations i = ok acc' ∧ acc'.length = acc.length + row.2.length ∧
        acc'.val.map toColumnClaim = acc.val.map toColumnClaim ++
          tableClaims a.val[i.val]!.val (toEs row.1, toEs row.2) := by
      obtain ⟨v, hv, hvv⟩ := push_table_claims_inner a evaluations i row hi6 hrowv acc
        (by omega) (by omega)
      refine ⟨v, hv, ?_, hvv⟩
      have := congrArg List.length hvv
      simpa [tableClaims, toEs, Slice.length] using this
    refine ⟨i', acc', hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hrow _).trans
        ((bind_of_eq (Library.vec_len row.2) _).trans ((bind_of_eq hacc' _).trans rfl)))
    · rw [hacc'l, hlen, hi', hsum]; omega
    · have hzip : (globalColumnBases.zip rows)[i.val]? =
          some (a.val[i.val]!.val, (toEs row.1, toEs row.2)) := by
        rw [List.getElem?_zip_eq_some]
        refine ⟨?_, by simp [hrows, toTableRows, hrowv]⟩
        rw [← hav, List.getElem?_map, getElem!_pos a.val i.val (by omega),
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hacc'v, hinv, hi', List.take_add_one, hzip, List.flatMap_append, List.append_assoc]
      simp

/-! ## The public input's claims -/

/-- A zip against one more item of the second list: one more item, with the first list's at
that index. -/
theorem zipWith_take_snoc {α β γ : Type} (f : α → β → γ) : ∀ (A : List α) (B : List β) (i : ℕ)
    (a : α) (b : β), A[i]? = some a → i ≤ B.length →
    List.zipWith f A (B.take i ++ [b]) = List.zipWith f A (B.take i) ++ [f a b]
  | [], _, _, _, _, ha, _ => by simp at ha
  | a' :: A, B, 0, a, b, ha, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    simp [ha]
  | _ :: _, [], i + 1, _, _, _, hi => by simp at hi
  | a' :: A, b' :: B, i + 1, a, b, ha, hi => by
    simp only [List.getElem?_cons_succ] at ha
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
    simp [zipWith_take_snoc f A B i a b ha hi]

/-- The public input's claims, as `publicInputPhase` builds them: a claim per memory limb, at
the public point, the limb's line through the two halves at the challenge. -/
def publicClaims (point : List E) (challenge : E) (pairs : List (Std.U64 × Std.U64)) :
    List ColumnClaim :=
  List.zipWith (fun column (pair : Std.U64 × Std.U64) ↦
    ⟨column, point, multilinearEval [ofK (toK pair.1), ofK (toK pair.2)] [challenge]⟩)
    [memory0, memory1, memory2] pairs

/-- **`push_public_claims`** appends the three memory limbs' claims, and returns no error: each
line has two values and one coordinate. -/
theorem push_public_claims_spec (claims : alloc.vec.Vec bus.ColumnClaim)
    (public_point : Slice field.E) (public_challenge : field.E)
    (public_pairs : Array (Std.U64 × Std.U64) 3#usize) (hroom : claims.length + 3 ≤ Usize.max) :
    ∃ v, push_public_claims claims public_point public_challenge public_pairs = ok (.Ok (), v) ∧
      v.val.map toColumnClaim = claims.val.map toColumnClaim ++
        publicClaims (public_point.val.map toE) (toE public_challenge) public_pairs.val := by
  suffices h : ∃ r, push_public_claims claims public_point public_challenge public_pairs = ok r ∧
      ∃ v, r = (.Ok (), v) ∧ v.val.map toColumnClaim = claims.val.map toColumnClaim ++
        publicClaims (public_point.val.map toE) (toE public_challenge) public_pairs.val by
    obtain ⟨r, hr, v, rfl, hv⟩ := h
    exact ⟨v, hr, hv⟩
  unfold push_public_claims push_public_claims_loop
  generalize hcolumns : (Array.make 3#usize [layout.MEMORY_0, layout.MEMORY_1, layout.MEMORY_2] _ :
    Array Std.Usize 3#usize) = columns
  have hcolumnsv : columns.val.map (·.val) = [memory0, memory1, memory2] := by
    rw [← hcolumns]
    unfold layout.MEMORY_0 layout.MEMORY_1 layout.MEMORY_2
    rfl
  have hpl : public_pairs.val.length = 3 := by simp
  have hcl : columns.val.length = 3 := by simp
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice columns
  have hslen : (Slice.len s).val = 3 := by simp [hsv]
  rust_steps [hs, Library.slice_len s]
  refine Loops.range_loop _ (Slice.len s)
    (fun i (acc : alloc.vec.Vec bus.ColumnClaim) ↦ acc.length = claims.length + i ∧
      acc.val.map toColumnClaim = claims.val.map toColumnClaim ++
        publicClaims (public_point.val.map toE) (toE public_challenge)
          (public_pairs.val.take i)) _ ?_ ?_
    0#usize claims (by scalar_tac) ⟨rfl, by simp [publicClaims]⟩
  · rintro i acc hi ⟨-, hinv⟩
    refine ⟨(.Ok (), acc), ?_, acc, rfl, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · rw [hinv, List.take_of_length_le (by omega)]
  · rintro i acc hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len s) hi
    have hi3 : i.val < 3 := by omega
    obtain ⟨point, hpoint, hpointv⟩ := Library.to_vec field.E.Insts.CoreCloneClone
      (fun _ ↦ rfl) public_point
    obtain ⟨sm, hsm, hsmv⟩ := Keccak256Proofs.array_as_slice
      (Array.make 2#usize [public_pairs.val[i.val]!.1, public_pairs.val[i.val]!.2])
    obtain ⟨sp, hsp, hspv⟩ := Keccak256Proofs.array_as_slice
      (Array.make 1#usize [public_challenge])
    obtain ⟨r, hr, hrv⟩ := Multilinear.multilinear_eval_spec field.K.Insts.CoreMarkerCopy
      (core.convert.Into.Blanket field.E.Insts.CoreConvertFromK)
      (fun k ↦ ({ c0 := k, c1 := 0#u64, c2 := 0#u64 } : field.E)) (fun _ ↦ rfl) sm sp
      (fun _ ↦ by
        have : sp.length = 1 := by simp [Slice.length, hspv]
        rw [this]; scalar_tac)
    rw [ite_eq_left ⟨by simp [Slice.length, hspv], by simp [Slice.length, hspv, hsmv]⟩] at hrv
    obtain ⟨e, rfl, hev⟩ := hrv
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc
      ({ column := columns.val[i.val]!, point := point, value := e } : bus.ColumnClaim)
      (by omega)
    refine ⟨i', acc', hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans
        ((bind_of_eq (Keccak256Proofs.Hasher.array_index_usize public_pairs i
          (by scalar_tac)) _).trans
        ((bind_of_eq (Keccak256Proofs.Hasher.array_index_usize columns i (by scalar_tac)) _).trans
        ((bind_of_eq hpoint _).trans ((bind_of_eq hsm _).trans ((bind_of_eq hsp _).trans
        ((bind_of_eq hr _).trans ((bind_of_eq (Multilinear.branch_ok e) _).trans
        ((bind_of_eq hpush _).trans rfl))))))))
    · have := congrArg List.length hacc'
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [Slice.length] at hlen ⊢
      omega
    · have hpair : public_pairs.val[i.val]? = some public_pairs.val[i.val]! := by
        rw [getElem!_pos public_pairs.val i.val (by omega)]
        exact List.getElem?_eq_getElem (by omega)
      have hcol : [memory0, memory1, memory2][i.val]? = some columns.val[i.val]!.val := by
        rw [← hcolumnsv, List.getElem?_map, getElem!_pos columns.val i.val (by omega),
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hacc', List.map_append, hinv, hi', List.append_assoc, List.take_add_one, hpair]
      simp only [publicClaims, Option.toList_some, List.map_cons, List.map_nil,
        List.append_cancel_left_eq]
      rw [zipWith_take_snoc _ _ _ _ _ _ hcol (by omega)]
      simp only [toColumnClaim, toEs, hpointv, hev, hsmv, hspv, List.append_cancel_left_eq,
        List.cons.injEq, and_true]
      rfl

/-! ## The claims with a placement -/

/-- **`push_stack_claims`** appends the statement's `ColumnClaim.onStack` of each claim that has
one, in order, each weight taking points of `stack_log` coordinates. The hypotheses are
`on_stack`'s, for every claim: its column has an entry among the placements, and where that is a
placement the claim's point fills its variables, within the stack. -/
theorem push_stack_claims_spec (init : alloc.vec.Vec (StackWeight × field.E))
    (claims : Slice bus.ColumnClaim)
    (placements : Slice (core.option.Option multilinear.Placement)) (stack_log : Std.Usize)
    (L : Layout)
    (hplacements : L.placements = placements.val.map (Option.map Multilinear.toPlacement))
    (hstack : L.stackLog = stack_log.val) (hroom : init.length + claims.length ≤ Usize.max)
    (hcolumn : ∀ c ∈ claims.val, c.column.val < placements.length)
    (hplaced : ∀ c ∈ claims.val, ∀ p, placements.val[c.column.val]? = some (some p) →
      p.variables.val < 64 ∧ p.variables.val ≤ stack_log.val ∧
        stack_log.val - p.variables.val ≤ 64 ∧
        c.point.length + (stack_log.val - p.variables.val) ≤ Usize.max ∧
        c.point.length = p.variables.val) :
    ∃ v, push_stack_claims init claims placements stack_log = ok v ∧
      toStackClaims v.val = toStackClaims init.val ++
        (claims.val.map toColumnClaim).filterMap (·.onStack L) ∧
      ∀ c ∈ v.val, c ∈ init.val ∨ StackWeight.Fits c.1 stack_log.val := by
  unfold push_stack_claims push_stack_claims_loop
  rust_steps [Library.slice_len claims]
  refine Loops.range_loop _ (Slice.len claims)
    (fun i (acc : alloc.vec.Vec (StackWeight × field.E)) ↦ acc.length ≤ init.length + i ∧
      toStackClaims acc.val = toStackClaims init.val ++
        ((claims.val.take i).map toColumnClaim).filterMap (·.onStack L) ∧
      ∀ c ∈ acc.val, c ∈ init.val ∨ StackWeight.Fits c.1 stack_log.val) _ ?_ ?_
    0#usize init (by scalar_tac) ⟨by simp, by simp, fun c hc ↦ .inl hc⟩
  · rintro i acc hi ⟨-, hinv, hfits⟩
    refine ⟨acc, ?_, ?_, hfits⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : claims.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · rintro i acc hi ⟨hlen, hinv, hfits⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len claims) hi
    have hi2 : i.val < claims.val.length := by simpa using hi
    obtain ⟨c, hc, hcv⟩ := Library.slice_index claims i hi2
    have hmem : c ∈ claims.val := List.mem_of_getElem? hcv
    obtain ⟨o, ho, hov, hofit⟩ := on_stack_spec c placements stack_log L hplacements hstack
      (hcolumn c hmem) (fun p hp ↦ by
        obtain ⟨h1, h2, h3, h4, -⟩ := hplaced c hmem p hp
        exact ⟨h1, h2, h3, h4⟩)
    have htake : ((claims.val.take (i.val + 1)).map toColumnClaim).filterMap (·.onStack L) =
        ((claims.val.take i.val).map toColumnClaim).filterMap (·.onStack L) ++
          (Option.map toStackClaim o).toList := by
      rw [List.take_add_one, hcv, List.map_append, List.filterMap_append, hov]
      cases h : ColumnClaim.onStack ⟨c.column.val, toEs c.point, toE c.value⟩ L <;>
        simp [toColumnClaim, h]
    cases o with
    | none =>
      refine ⟨i', acc, hi', ?_, by omega, ?_, hfits⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans ((bind_of_eq ho _).trans rfl))
      · rw [hi', htake, hinv]; simp
    | some claim =>
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc claim (by
        simp only [Slice.length] at hlen hroom ⊢; omega)
      refine ⟨i', acc', hi', ?_, ?_, ?_, ?_⟩
      · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans ((bind_of_eq ho _).trans
          ((bind_of_eq hpush _).trans rfl)))
      · have := congrArg List.length hacc'
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        simp only [Slice.length] at hlen ⊢
        omega
      · rw [hi', htake, hacc', toStackClaims, List.map_append, ← toStackClaims, hinv,
          List.append_assoc]
        rfl
      · intro c' hc'
        rw [hacc', List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · exact hfits c' hc'
        · right
          have hlt : c.column.val < placements.val.length := hcolumn c hmem
          obtain ⟨op, hop⟩ : ∃ op, placements.val[c.column.val]? = some op :=
            ⟨_, List.getElem?_eq_getElem hlt⟩
          cases op with
          | none =>
            have hnone : ColumnClaim.onStack ⟨c.column.val, toEs c.point, toE c.value⟩ L =
                none := by
              simp [ColumnClaim.onStack, hplacements, hop]
            rw [hnone] at hov
            cases hov
          | some p => exact hofit p _ hop rfl (hplaced c hmem p hop).2.2.2.2

end VerifierProofs.Walk
