import VerifierProofs.Bus.Defs

/-!
# The table sumcheck: the xi-powers' ranges, `table_weights`, `read_table_rows`, `table_terminal`, `table_sumcheck`

The table sumcheck of `crates/verifier/src/bus.rs`, as extracted (after
`patches/pre/16-bus-loops-by-index.patch`), against the statement's `tableWeights`, `tableTerms`
and `tableSumcheck` (`formal/Statement/Verifier/Bus.lean`).

The Rust tables are an argument: they stand for the statement's `tables` (`TableRep`), which
carries what the opaque `Table::n_constraints` and `jump_constraints` return. The bus's forms
stand for the statement's as `FormsRep`, which is a fact about the opaque `Form::evaluate`.

The statement reads a table's evaluations and adds its terms in one pass (`tableTerms`); the Rust
reads every table's first (`read_table_rows`) and sums on a checked walk (`table_terminal`).
`readRows` and `terminalOf` are the statement's pass split the same way (`runV_tableTerms`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bus

/-! ## The xi-powers' ranges -/

/-- The sum of a prefix of a list of naturals is at most the sum of the list. -/
theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
  omega

/-- The sum of the first `i + 1` entries: the first `i`, then entry `i`. -/
theorem sum_take_succ (l : List ℕ) (i : ℕ) (x : ℕ) (h : l[i]? = some x) :
    (l.take (i + 1)).sum = (l.take i).sum + x := by
  rw [List.take_add_one, h]
  simp

/-- The entry at an index of a list related entry by entry to another, and the other's. -/
theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {i : ℕ} {a : α} (hi : l[i]? = some a) :
    ∃ b, l'[i]? = some b ∧ R a b := by
  have hlt : i < l.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hl := h.length_eq
  refine ⟨l'[i]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  have := (List.forall₂_iff_get.mp h).2 i hlt (by omega)
  rw [List.getElem?_eq_getElem hlt] at hi
  cases hi
  exact this

/-- **`xi_form_base`**: the tables' constraints, counted. The Rust adds them in a `usize`. -/
theorem xi_form_base_spec (ts : Slice layout.Table) (Ts : List Table)
    (ht : List.Forall₂ TableRep ts.val Ts) (hsum : (Ts.map Table.nConstraints).sum ≤ Usize.max) :
    ∃ n, bus.xi_form_base ts = ok n ∧ n.val = (Ts.map Table.nConstraints).sum := by
  have hl : ts.val.length = Ts.length := ht.length_eq
  unfold bus.xi_form_base bus.xi_form_base_loop
  rust_steps [Library.slice_len ts]
  refine Loops.range_loop _ (Slice.len ts)
    (fun i (acc : Std.Usize) ↦ acc.val = ((Ts.take i).map Table.nConstraints).sum) _ ?_ ?_
    0#usize 0#usize (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : Ts.length ≤ i.val := by rw [← hl]; simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len ts) hi
    obtain ⟨t, htv, htg⟩ := Library.slice_index ts i (by simpa using hi)
    obtain ⟨T, hT, hrep⟩ := forall₂_at ht htg
    obtain ⟨n, hn, hnv⟩ := hrep.n_constraints
    have hstep : ((Ts.take (i.val + 1)).map Table.nConstraints).sum =
        ((Ts.take i.val).map Table.nConstraints).sum + T.nConstraints := by
      rw [List.map_take, List.map_take]
      exact sum_take_succ _ _ _ (by simp [hT])
    have hle := sum_take_le (Ts.map Table.nConstraints) (i.val + 1)
    rw [← List.map_take] at hle
    obtain ⟨acc', hadd, hacc'⟩ := Multilinear.usize_add acc n (by omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq htv _).trans ((bind_of_eq hn _).trans
        ((bind_of_eq hadd _).trans rfl)))
    · rw [hacc', hi', hstep, hinv, hnv]

theorem N_TREES_val : bus.N_TREES.val = nTrees := by
  unfold bus.N_TREES
  rfl

/-- **`n_xi_powers`**: one power per constraint, then one per bus tree. -/
theorem n_xi_powers_spec (ts : Slice layout.Table) (Ts : List Table)
    (ht : List.Forall₂ TableRep ts.val Ts)
    (hsum : (Ts.map Table.nConstraints).sum + nTrees ≤ Usize.max) :
    ∃ n, bus.n_xi_powers ts = ok n ∧ n.val = (Ts.map Table.nConstraints).sum + nTrees := by
  obtain ⟨b, hb, hbv⟩ := xi_form_base_spec ts Ts ht (by omega)
  obtain ⟨n, hn, hnv⟩ := Multilinear.usize_add b bus.N_TREES (by rw [N_TREES_val]; omega)
  unfold bus.n_xi_powers
  rust_steps [hb]
  exact ⟨n, hn, by rw [hnv, hbv, N_TREES_val]⟩

/-- **`xi_offsets`**: each table's range of powers starts after the constraints of the tables
before it. -/
theorem xi_offsets_spec (ts : Slice layout.Table) (Ts : List Table)
    (ht : List.Forall₂ TableRep ts.val Ts) (hsum : (Ts.map Table.nConstraints).sum ≤ Usize.max) :
    ∃ v, bus.xi_offsets ts = ok v ∧
      v.val.map (·.val) =
        (List.range Ts.length).map fun i ↦ ((Ts.take i).map Table.nConstraints).sum := by
  have hl : ts.val.length = Ts.length := ht.length_eq
  unfold bus.xi_offsets bus.xi_offsets_loop
  rust_steps [Library.slice_len ts, Whir.with_capacity_ok Std.Usize (Slice.len ts)]
  refine Loops.range_loop _ (Slice.len ts)
    (fun i (acc : Std.Usize × alloc.vec.Vec Std.Usize) ↦
      acc.1.val = ((Ts.take i).map Table.nConstraints).sum ∧
      acc.2.val.map (·.val) =
        (List.range i).map fun i ↦ ((Ts.take i).map Table.nConstraints).sum) _ ?_ ?_
    0#usize (0#usize, Slice.new Std.Usize) (by scalar_tac) (by simp)
  · rintro i ⟨start, acc⟩ hi ⟨-, hinv⟩
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : i.val = Ts.length := by rw [← hl]; simpa using hi
      rw [hinv, hi2]
  · rintro i ⟨start, acc⟩ hi ⟨hstart, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len ts) hi
    obtain ⟨t, htv, htg⟩ := Library.slice_index ts i (by simpa using hi)
    obtain ⟨T, hT, hrep⟩ := forall₂_at ht htg
    obtain ⟨n, hn, hnv⟩ := hrep.n_constraints
    have hstep : ((Ts.take (i.val + 1)).map Table.nConstraints).sum =
        ((Ts.take i.val).map Table.nConstraints).sum + T.nConstraints := by
      rw [List.map_take, List.map_take]
      exact sum_take_succ _ _ _ (by simp [hT])
    have hle := sum_take_le (Ts.map Table.nConstraints) (i.val + 1)
    rw [← List.map_take] at hle
    obtain ⟨start', hadd, hstart'⟩ := Multilinear.usize_add start n (by simp only at hstart; omega)
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simpa using this
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc start (by
      have := ts.property
      have hi3 : i.val < ts.val.length := by simpa using hi
      simp only [Slice.length, hacc]; omega)
    refine ⟨i', (start', acc'), hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hpush _).trans ((bind_of_eq htv _).trans
        ((bind_of_eq hn _).trans ((bind_of_eq hadd _).trans rfl))))
    · simp only at hstart ⊢
      rw [hstart', hi', hstep, hstart, hnv]
    · simp only at hstart ⊢
      rw [hacc', hi', List.range_succ, List.map_append, List.map_append, hinv]
      simp [hstart]

/-! ## The sumcheck's helpers -/

/-- `largest`: the statement's `foldl max 0`. -/
theorem largest_spec (heights : Slice Std.Usize) :
    ∃ n, bus.largest heights = ok n ∧ n.val = (heights.val.map (·.val)).foldl max 0 := by
  unfold bus.largest bus.largest_loop
  rust_steps [Library.slice_len heights]
  refine Loops.range_loop _ (Slice.len heights)
    (fun i (acc : Std.Usize) ↦ acc.val = ((heights.val.take i).map (·.val)).foldl max 0) _ ?_ ?_
    0#usize 0#usize (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : heights.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len heights) hi
    obtain ⟨x, hx, hxg⟩ := Library.slice_index heights i (by simpa using hi)
    have hstep : ((heights.val.take (i.val + 1)).map (·.val)).foldl max 0 = max acc.val x.val := by
      rw [List.take_add_one, hxg, List.map_append, List.foldl_append, ← hinv]
      rfl
    by_cases hgt : x > acc
    · refine ⟨i', x, hi', ?_, ?_⟩
      · refine (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ?_)
        simp only [hgt, ↓reduceIte]
      · have : acc.val < x.val := by scalar_tac
        rw [hi', hstep]; omega
    · refine ⟨i', acc, hi', ?_, ?_⟩
      · refine (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ?_)
        simp only [hgt, ↓reduceIte]
      · have : x.val ≤ acc.val := by scalar_tac
        rw [hi', hstep]; omega

/-- `reversed`: the values, last first. -/
theorem reversed_spec (values : Slice field.E) :
    ∃ v, bus.reversed values = ok v ∧ v.val = values.val.reverse := by
  unfold bus.reversed bus.reversed_loop
  rust_steps [Library.slice_len values, Whir.with_capacity_ok field.E (Slice.len values)]
  refine Loops.range_loop _ (Slice.len values)
    (fun i (acc : alloc.vec.Vec field.E) ↦ acc.val = values.val.reverse.take i) _ ?_ ?_
    0#usize (Slice.new field.E) (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : values.val.reverse.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len values) hi
    have hi2 : i.val < values.val.length := by simpa using hi
    obtain ⟨i2, h2, h2v⟩ := Multilinear.usize_sub (Slice.len values) 1#usize (by
      simp only [Slice.len_val, Slice.length]; scalar_tac)
    obtain ⟨i3, h3, h3v⟩ := Multilinear.usize_sub i2 i (by
      rw [h2v]; simp only [Slice.len_val, Slice.length]; scalar_tac)
    have h3v' : i3.val = values.val.length - 1 - i.val := by
      rw [h3v, h2v]; simp
    obtain ⟨x, hx, hxg⟩ := Library.slice_index values i3 (by
      simp only [Slice.length]; omega)
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp only [List.length_take, List.length_reverse] at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc x (by
      have := values.property
      simp only [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.slice_len values) _).trans
        ((bind_of_eq h2 _).trans ((bind_of_eq h3 _).trans ((bind_of_eq hx _).trans
        ((bind_of_eq hpush _).trans rfl)))))
    · rw [hacc', hinv, hi', List.take_add_one, List.getElem?_reverse (by omega), ← h3v', hxg]
      rfl

/-- `table_weights`' inner loop: every table's weight times the variable's factor for its
height. -/
theorem table_weights_inner (heights : Slice Std.Usize) (weights : alloc.vec.Vec field.E)
    (var : Std.Usize) (challenge equality : field.E)
    (hlen : weights.length = heights.length) :
    ∃ v, bus.table_weights_loop0_loop0 { start := 0#usize, «end» := Slice.len heights } heights
        weights var challenge equality = ok v ∧
      toEs v = List.zipWith (fun weight height ↦
          weight * if var.val < height then toE equality else toE challenge)
        (toEs weights) (heights.val.map (·.val)) := by
  have hlen' : weights.val.length = heights.val.length := hlen
  unfold bus.table_weights_loop0_loop0
  refine Loops.range_loop _ (Slice.len heights)
    (fun i (acc : alloc.vec.Vec field.E) ↦ toEs acc =
      (List.zipWith (fun weight height ↦
          weight * if var.val < height then toE equality else toE challenge)
        (toEs weights) (heights.val.map (·.val))).take i ++ (toEs weights).drop i) _ ?_ ?_
    0#usize weights (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : heights.val.length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le (by simp [toEs]; omega),
        List.drop_of_length_le (by simp [toEs]; omega), List.append_nil]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len heights) hi
    have hi2 : i.val < heights.val.length := by simpa using hi
    have hacc : acc.val.length = weights.val.length := by
      have := congrArg List.length hinv
      simp only [toEs, List.length_map, List.length_append, List.length_take, List.length_zipWith,
        List.length_drop] at this
      omega
    obtain ⟨e, back, hmut, heg, hback⟩ := Library.vec_index_mut acc i (by
      simp only [Slice.length]; omega)
    obtain ⟨x, hx, hxg⟩ := Library.slice_index heights i (by simpa using hi)
    have hew : weights.val[i.val]? = some e := by
      have := congrArg (fun l ↦ l[i.val]?) hinv
      simp only [toEs, List.getElem?_map, heg, Option.map_some] at this
      rw [Library.getElem?_take_drop _ _ _ _ (by simp; omega) le_rfl, List.getElem?_map] at this
      obtain ⟨w, hw⟩ : ∃ w, weights.val[i.val]? = some w :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hw] at this ⊢
      simp only [Option.map_some, Option.some.injEq] at this
      rw [toE_inj.mp this]
    have hfin : ∀ (f e1 : field.E), toE e1 = toE e * toE f →
        (if var.val < x.val then toE equality else toE challenge) = toE f →
        toEs (back e1) =
          (List.zipWith (fun weight height ↦
              weight * if var.val < height then toE equality else toE challenge)
            (toEs weights) (heights.val.map (·.val))).take i'.val ++
            (toEs weights).drop i'.val := by
      intro f e1 he1 hf
      simp only [toEs] at hinv ⊢
      rw [hback, List.map_set, hinv, hi']
      refine Library.set_take_drop _ _ _ _ ?_ (by simp; omega)
      simp [List.getElem?_zipWith, hew, hxg, he1]
      rw [← hf]
      split <;> rfl
    by_cases hgt : x > var
    · obtain ⟨e1, he1, he1v⟩ := E.mul_assign_spec e equality
      refine ⟨i', back e1, hi', ?_, hfin equality e1 he1v (ite_eq_left (by scalar_tac))⟩
      refine (bind_of_eq hnext _).trans ((bind_of_eq hmut _).trans ((bind_of_eq hx _).trans ?_))
      simp only [hgt, ↓reduceIte]
      exact (bind_of_eq he1 _).trans rfl
    · obtain ⟨e1, he1, he1v⟩ := E.mul_assign_spec e challenge
      refine ⟨i', back e1, hi', ?_, hfin challenge e1 he1v (ite_eq_right (by scalar_tac))⟩
      refine (bind_of_eq hnext _).trans ((bind_of_eq hmut _).trans ((bind_of_eq hx _).trans ?_))
      simp only [hgt, ↓reduceIte]
      exact (bind_of_eq he1 _).trans rfl

/-- The statement's fold over the first `v + 1` variables: the first `v`, then variable `v`. -/
theorem zipIdx_take_succ {α : Type} (l : List α) (v : ℕ) (x : α) (h : l[v]? = some x) :
    (l.take (v + 1)).zipIdx = (l.take v).zipIdx ++ [(x, v)] := by
  have hv : v < l.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [List.take_add_one, h, List.zipIdx_append]
  simp [Nat.min_eq_left hv.le]

/-- **`table_weights`**: the statement's `tableWeights`. The Rust indexes the equality point by
every variable of the point, and holds a weight per table, indexed by every height. -/
theorem table_weights_spec (point equality_point : Slice field.E) (heights : Slice Std.Usize)
    (n : Std.Usize) (hn : heights.length = n.val) (heq : point.length ≤ equality_point.length) :
    ∃ v, bus.table_weights point equality_point heights n = ok v ∧
      toEs v = tableWeights (heights.val.map (·.val)) (equality_point.val.map toE)
        (point.val.map toE) := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨w0, hw0, hw0v⟩ := Library.from_elem field.E.Insts.CoreCloneClone Multilinear.E.clone_eq
    one n
  have hn' : heights.val.length = n.val := hn
  have heq' : point.val.length ≤ equality_point.val.length := heq
  unfold bus.table_weights bus.table_weights_loop0
  rust_steps [hone, hw0, Library.slice_len point]
  let F : List E → E × ℕ → List E := fun weights p ↦
    List.zipWith (fun weight height ↦ weight *
        if p.2 < height then 1 + (equality_point.val.map toE).getD p.2 0 + p.1 else p.1)
      weights (heights.val.map (·.val))
  have hF : ∀ (l : List (E × ℕ)) (w : List E), w.length = heights.val.length →
      (l.foldl F w).length = heights.val.length := by
    intro l
    induction l with
    | nil => intro w hw; exact hw
    | cons p rest ih => intro w hw; exact ih _ (by simp [F, hw])
  refine Loops.range_loop _ (Slice.len point)
    (fun v (acc : alloc.vec.Vec field.E) ↦ toEs acc =
      (((point.val.map toE).take v).zipIdx).foldl F ((heights.val.map (·.val)).map fun _ ↦ 1))
    _ ?_ ?_ 0#usize w0 (by scalar_tac) (by
      have h0 : ((point.val.map toE).take (0#usize).val).zipIdx = [] := rfl
      show List.map toE w0.val = _
      rw [h0, List.foldl_nil, List.map_map, hw0v, List.map_replicate, honev, ← hn']
      exact List.map_const'.symm)
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : (point.val.map toE).length ≤ i.val := by simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
      rfl
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len point) hi
    have hi2 : i.val < point.val.length := by simpa using hi
    obtain ⟨c, hc, hcg⟩ := Library.slice_index point i hi2
    obtain ⟨q, hq, hqg⟩ := Library.slice_index equality_point i (by
      simp only [Slice.length]; omega)
    obtain ⟨e2, he2, he2v⟩ := E.add_spec one q
    obtain ⟨eq, heqq, heqv⟩ := E.add_spec e2 c
    have hacc : acc.length = heights.length := by
      have := congrArg List.length hinv
      rw [hF _ _ (by simp)] at this
      simpa [toEs] using this
    obtain ⟨acc', hin, hacc'⟩ := table_weights_inner heights acc i c eq hacc
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans ((bind_of_eq hq _).trans
        ((bind_of_eq he2 _).trans ((bind_of_eq heqq _).trans
        ((bind_of_eq (Library.slice_len heights) _).trans ((bind_of_eq hin _).trans rfl))))))
    · rw [hacc', hi', zipIdx_take_succ _ _ (toE c) (by simp [hcg]), List.foldl_append, ← hinv]
      simp [F, heqv, he2v, honev, hqg]

/-- The reads of the statement's `tableTerms`: each table's evaluations, with its point. -/
def readRows (point : List E) : List (Table × ℕ) → VerifierProgram (List (List E × List E))
  | [] => return []
  | (table, height) :: rest => do
    let evaluations ← VerifierProgram.readScalars table.width
    let rows ← readRows point rest
    return (point.take height, evaluations) :: rows

/-- The sum of the statement's `tableTerms`, from the evaluations it read. -/
def terminalOf (constraintPowers formPowers : List E) :
    List ((Table × List Form × E) × List E) → ℕ → E → E
  | [], _, final => final
  | ((table, forms, weight), evaluations) :: rest, cursor, final =>
    terminalOf constraintPowers formPowers rest (cursor + table.nConstraints)
      (final + weight * (dot ((constraintPowers.drop cursor).take table.nConstraints)
          (table.constraints evaluations) +
        dot formPowers (forms.map (·.evaluate (evaluations.getD · 0)))))

theorem readRows_cons (point : List E) (table : Table) (height : ℕ) (rest : List (Table × ℕ)) :
    readRows point ((table, height) :: rest) =
      (VerifierProgram.readScalars table.width >>= fun evaluations ↦
        readRows point rest >>= fun rows ↦ .ret ((point.take height, evaluations) :: rows)) := rfl

/-- The statement's `tableTerms` is its reads (`readRows`), then its sum over what they read
(`terminalOf`). -/
theorem runV_tableTerms (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (s : VerifierProgramState),
      runV (tableTerms constraintPowers formPowers point rows cursor final) s =
        (runV (readRows point (rows.map fun r ↦ (r.1, r.2.1))) s).map fun p ↦
          ((terminalOf constraintPowers formPowers
            ((rows.map fun r ↦ (r.1, r.2.2.1, r.2.2.2)).zip (p.1.map (·.2))) cursor final, p.1),
            p.2) := by
  intro rows
  induction rows with
  | nil => intro cursor final s; rfl
  | cons r rest ih =>
    obtain ⟨table, height, forms, weight⟩ := r
    intro cursor final s
    have hstmt : tableTerms constraintPowers formPowers point
        ((table, height, forms, weight) :: rest) cursor final =
        (VerifierProgram.readScalars table.width >>= fun evaluations ↦
          tableTerms constraintPowers formPowers point rest (cursor + table.nConstraints)
            (final + weight * (dot ((constraintPowers.drop cursor).take table.nConstraints)
                (table.constraints evaluations) +
              dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))) >>= fun p ↦
          .ret (p.1, (point.take height, evaluations) :: p.2)) := rfl
    have hmap : (((table, height, forms, weight) :: rest).map fun r ↦ (r.1, r.2.1)) =
        (table, height) :: rest.map fun r ↦ (r.1, r.2.1) := rfl
    rw [hstmt, hmap, readRows_cons, runV_bind, runV_bind]
    cases hread : runV (VerifierProgram.readScalars table.width) s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, runV_bind, ih]
      cases hrest : runV (readRows point (rest.map fun r ↦ (r.1, r.2.1))) r.2 with
      | none => rfl
      | some q => rfl

/-- Each row the statement's `readRows` reads has its table's width. -/
theorem runV_readRows_length (point : List E) :
    ∀ (tables : List (Table × ℕ)) {s s' : VerifierProgramState} {rows : List (List E × List E)},
      runV (readRows point tables) s = some (rows, s') →
        rows.map (·.2.length) = tables.map (·.1.width)
  | [], s, s', rows, h => by
    rw [show readRows point [] = .ret [] from rfl, runV_ret] at h
    cases h; rfl
  | (table, height) :: rest, s, s', rows, h => by
    rw [readRows_cons, runV_bind] at h
    cases hread : runV (VerifierProgram.readScalars table.width) s with
    | none => rw [hread] at h; cases h
    | some r =>
      obtain ⟨ev, s1⟩ := r
      rw [hread, Option.bind_some, runV_bind] at h
      cases hrest : runV (readRows point rest) s1 with
      | none => rw [hrest] at h; cases h
      | some q =>
        obtain ⟨rows', s2⟩ := q
        rw [hrest, Option.bind_some, runV_ret] at h
        cases h
        rw [List.map_cons, List.map_cons, runV_readRows_length point rest hrest,
          Whir.runV_readScalars_length _ hread]

/-- **`read_table_rows`' loop**, from table `i` with `acc` the rows read: the statement's reads
of the tables left. -/
theorem read_table_rows_loop_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (ts : Slice layout.Table) (heights : Slice Std.Usize) (point : Slice field.E)
    (Ts : List Table) (ht : List.Forall₂ TableRep ts.val Ts)
    (hlen : heights.length = ts.length) (hh : ∀ x ∈ heights.val, x.val ≤ point.length)
    (e : Std.Usize) (he : e.val = ts.length) (n : ℕ) :
    ∀ (i : Std.Usize) (t : transcript.Transcript)
      (acc : alloc.vec.Vec (alloc.vec.Vec field.E × alloc.vec.Vec field.E)),
      e.val - i.val = n → i.val ≤ e.val → acc.length = i.val → Transcript.WF t →
      t.sponge.ground = none →
      ∃ r t', bus.read_table_rows_loop { start := i, «end» := e } ts heights point t acc =
          ok (r, t') ∧ Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
        match r with
        | .Ok v => ∃ rows, runV (readRows (point.val.map toE)
              ((Ts.zip (heights.val.map (·.val))).drop i.val)) (toVState roots t) =
              some (rows, toVState roots t') ∧ toTableRows v = toTableRows acc ++ rows
        | .Err _ => runV (readRows (point.val.map toE)
            ((Ts.zip (heights.val.map (·.val))).drop i.val)) (toVState roots t) = none := by
  have hl : ts.val.length = Ts.length := ht.length_eq
  have hlen' : heights.val.length = ts.val.length := hlen
  have he' : e.val = ts.val.length := he
  induction n with
  | zero =>
    intro i t acc hn hle hacc hwf hg
    have hb : bus.read_table_rows_loop.body ts heights point { start := i, «end» := e } t acc =
        ok (.done (.Ok acc, t)) := by
      unfold bus.read_table_rows_loop.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge i e (by omega)) _).trans rfl
    refine ⟨.Ok acc, t, ?_, hwf, rfl, hg, [], ?_, by simp⟩
    · unfold bus.read_table_rows_loop
      rw [loop.eq_def]
      exact (bind_of_eq hb _).trans rfl
    · rw [List.drop_of_length_le (by simp; omega)]
      rfl
  | succ n ih =>
    intro i t acc hn hle hacc hwf hg
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e (by omega)
    obtain ⟨hgt, hhgt, hhgtg⟩ := Library.slice_index heights i (by
      simp only [Slice.length]; omega)
    have hhgtle : hgt.val ≤ point.length := hh hgt (List.mem_of_getElem? hhgtg)
    obtain ⟨s, hs, hsv⟩ := Whir.slice_index_to point hgt hhgtle
    obtain ⟨tp, htp, htpv⟩ := Library.to_vec field.E.Insts.CoreCloneClone Multilinear.E.clone_eq s
    obtain ⟨t0, ht0, ht0g⟩ := Library.slice_index ts i (by simp only [Slice.length]; omega)
    obtain ⟨T, hT, hrep⟩ := forall₂_at ht ht0g
    obtain ⟨r, t2, hr, hwf2, hc2, hg2, hagree⟩ :=
      Transcript.next_scalars_spec roots t (Slice.len t0.columns) hwf hg
    have hwidth : (Slice.len t0.columns).val = T.width := by
      rw [← hrep.width]; simp [Slice.length]
    rw [hwidth] at hagree
    have hdrop : (Ts.zip (heights.val.map (·.val))).drop i.val =
        (T, hgt.val) :: (Ts.zip (heights.val.map (·.val))).drop i'.val := by
      rw [hi', List.drop_eq_getElem_cons (by simp; omega)]
      congr 1
      have hz : (Ts.zip (heights.val.map (·.val)))[i.val]? = some (T, hgt.val) := by
        simp [List.getElem?_zip_eq_some, hT, hhgtg]
      rw [List.getElem?_eq_getElem (by simp; omega)] at hz
      exact Option.some.inj hz
    cases r with
    | Ok val =>
      obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc (tp, val) (by
        have := ts.property
        simp only [Slice.length] at hacc ⊢; omega)
      obtain ⟨r', t', hloop, hwf', hc', hg', hres⟩ := ih i' t2 acc' (by omega) (by omega) (by
        simp only [Slice.length, hacc'] at hacc ⊢
        simp; omega) hwf2 hg2
      have hrun : runV (VerifierProgram.readScalars T.width) (toVState roots t) =
          some (toEs val, toVState roots t2) := hagree
      have hb : bus.read_table_rows_loop.body ts heights point { start := i, «end» := e } t acc =
          ok (.cont ({ start := i', «end» := e }, t2, acc')) := by
        unfold bus.read_table_rows_loop.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hhgt _).trans ((bind_of_eq hs _).trans
          ((bind_of_eq htp _).trans ((bind_of_eq ht0 _).trans
          ((bind_of_eq (Library.vec_len t0.columns) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_ok val) _).trans ((bind_of_eq hpush _).trans rfl))))))))
      refine ⟨r', t', ?_, hwf', hc'.trans hc2, hg', ?_⟩
      · unfold bus.read_table_rows_loop at hloop ⊢
        rw [loop.eq_def]
        exact (bind_of_eq hb _).trans hloop
      · cases r' with
        | Ok v =>
          obtain ⟨rows, hrows, hv⟩ := hres
          refine ⟨((point.val.map toE).take hgt.val, toEs val) :: rows, ?_, ?_⟩
          · rw [hdrop, readRows_cons, Whir.runV_some_bind hrun, Whir.runV_some_bind hrows, runV_ret]
          · rw [hv]
            simp [toTableRows, hacc', toEs, htpv, hsv]
        | Err err =>
          show _ = none
          rw [hdrop, readRows_cons, Whir.runV_some_bind hrun, Whir.runV_none_bind hres]
    | Err err =>
      have hrun : runV (VerifierProgram.readScalars T.width) (toVState roots t) = none := hagree
      have hb : bus.read_table_rows_loop.body ts heights point { start := i, «end» := e } t acc =
          ok (.done (.Err err, t2)) := by
        unfold bus.read_table_rows_loop.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hhgt _).trans ((bind_of_eq hs _).trans
          ((bind_of_eq htp _).trans ((bind_of_eq ht0 _).trans
          ((bind_of_eq (Library.vec_len t0.columns) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))))))))
      refine ⟨.Err err, t2, ?_, hwf2, hc2, hg2, ?_⟩
      · unfold bus.read_table_rows_loop
        rw [loop.eq_def]
        exact (bind_of_eq hb _).trans rfl
      · show _ = none
        rw [hdrop, readRows_cons, Whir.runV_none_bind hrun]

/-- **`read_table_rows`** runs the statement's reads of the tables' evaluations (`readRows`):
each table's point, the sumcheck's cut to its height, and its row. -/
theorem read_table_rows_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (ts : Slice layout.Table) (heights : Slice Std.Usize) (point : Slice field.E)
    (t : transcript.Transcript) (Ts : List Table) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (ht : List.Forall₂ TableRep ts.val Ts)
    (hlen : heights.length = ts.length) (hh : ∀ x ∈ heights.val, x.val ≤ point.length) :
    ∃ r t', bus.read_table_rows ts heights point t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toTableRows roots r t'
        (runV (readRows (point.val.map toE) (Ts.zip (heights.val.map (·.val))))
          (toVState roots t)) := by
  obtain ⟨e, he, hev⟩ := Whir.Queries.usize_min (Slice.len ts) (Slice.len heights)
  have hev' : e.val = ts.length := by
    rw [hev]; simp only [Slice.len_val]; omega
  obtain ⟨r, t', hloop, hwf', hc', hg', hres⟩ := read_table_rows_loop_spec roots ts heights point
    Ts ht hlen hh e hev' _ 0#usize t (Slice.new _) rfl (by scalar_tac) (by simp) h hg
  refine ⟨r, t', ?_, hwf', hc', hg', ?_⟩
  · unfold bus.read_table_rows
    exact (bind_of_eq (Library.slice_len ts) _).trans
      ((bind_of_eq (Whir.with_capacity_ok _ _) _).trans
      ((bind_of_eq (Library.slice_len heights) _).trans ((bind_of_eq he _).trans hloop)))
  · cases r with
    | Ok v =>
      obtain ⟨rows, hrows, hv⟩ := hres
      show _ = some _
      rw [show (0#usize).val = 0 from rfl, List.drop_zero] at hrows
      rw [hrows, hv]
      simp [toTableRows]
    | Err err => exact hres

/-- `forms_at`: each form at a row it is defined over. -/
theorem forms_at_spec (forms : Slice layout.Form) (evaluations : Slice field.E) (width : ℕ)
    (Fs : List Form) (hF : List.Forall₂ (FormRep width) forms.val Fs)
    (hw : width ≤ evaluations.length) :
    ∃ v, bus.forms_at forms evaluations = ok v ∧
      toEs v = Fs.map (·.evaluate (rowOf evaluations)) := by
  have hl : forms.val.length = Fs.length := hF.length_eq
  unfold bus.forms_at bus.forms_at_loop
  rust_steps [Library.slice_len forms, Whir.with_capacity_ok field.E (Slice.len forms)]
  refine Loops.range_loop _ (Slice.len forms)
    (fun i (acc : alloc.vec.Vec field.E) ↦
      toEs acc = (Fs.take i).map (·.evaluate (rowOf evaluations))) _ ?_ ?_
    0#usize (Slice.new field.E) (by scalar_tac) (by simp [toEs])
  · intro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · have hi2 : Fs.length ≤ i.val := by rw [← hl]; simpa using hi.ge
      rw [hinv, List.take_of_length_le hi2]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len forms) hi
    have hi2 : i.val < forms.val.length := by simpa using hi
    obtain ⟨f, hf, hfg⟩ := Library.slice_index forms i hi2
    obtain ⟨F, hFg, hrep⟩ := forall₂_at hF hfg
    obtain ⟨x, hx, hxv⟩ := hrep evaluations hw
    have hacc : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simp only [toEs, List.length_map, List.length_take] at this
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc x (by
      have := forms.property
      simp only [Slice.length, hacc]; omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hf _).trans ((bind_of_eq hx _).trans
        ((bind_of_eq hpush _).trans rfl)))
    · simp only [toEs] at hinv ⊢
      rw [hacc', List.map_append, hinv, hi', List.take_add_one, hFg]
      simp [hxv]

/-- The statement's tables have as many constraints on every row: `Table.nConstraints`, which the
statement reads off the zero row. -/
theorem tables_constraints_length :
    ∀ T ∈ tables, ∀ row : List E, (T.constraints row).length = T.nConstraints := by
  intro T hT row
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Table.nConstraints, jumpConstraints, List.length_cons, List.length_nil]

/-- The statement's sum over rows then more rows: over the first, then over the others from the
cursor and the sum the first leave. -/
theorem terminalOf_append (cp fp : List E) :
    ∀ (l l' : List ((Table × List Form × E) × List E)) (cursor : ℕ) (final : E),
      terminalOf cp fp (l ++ l') cursor final =
        terminalOf cp fp l' (cursor + (l.map (·.1.1.nConstraints)).sum)
          (terminalOf cp fp l cursor final)
  | [], l', cursor, final => rfl
  | ((table, forms, weight), evaluations) :: rest, l', cursor, final => by
    rw [List.cons_append, terminalOf, terminalOf, terminalOf_append cp fp rest, List.map_cons,
      List.sum_cons, Nat.add_assoc]

/-- **`table_terminal`**: the statement's sum (`terminalOf`) over the rows read. The Rust slices
each table's range of constraint powers (they must cover every table's constraints), asserts it as
long as the table's constraints and the form powers as many as a table's forms (`dot`), and
evaluates the forms on the table's row. -/
theorem table_terminal_spec (ts : Slice layout.Table)
    (rows : Slice (alloc.vec.Vec field.E × alloc.vec.Vec field.E))
    (bus_forms : Slice (alloc.vec.Vec layout.Form)) (weights constraint_powers form_powers :
      Slice field.E) (Fs : List (List Form))
    (ht : List.Forall₂ TableRep ts.val tables) (hF : FormsRep bus_forms.val Fs)
    (hrows : rows.length = ts.length) (hweights : weights.length = ts.length)
    (hwidth : ∀ i row, rows.val[i]? = some row → row.2.length = (tables.getD i default).width)
    (htrees : ∀ f ∈ bus_forms.val, f.length = form_powers.length)
    (hpowers : (tables.map Table.nConstraints).sum ≤ constraint_powers.length) :
    ∃ e, bus.table_terminal ts rows bus_forms weights constraint_powers form_powers = ok e ∧
      toE e = terminalOf (constraint_powers.val.map toE) (form_powers.val.map toE)
        ((tables.zip (Fs.zip (weights.val.map toE))).zip (rows.val.map fun row ↦ toEs row.2))
        0 0 := by
  have hl : ts.val.length = tables.length := ht.length_eq
  have hrows' : rows.val.length = ts.val.length := hrows
  have hweights' : weights.val.length = ts.val.length := hweights
  have hFl := hF.length
  have hFl' := hF.length'
  have hpowers' : (tables.map Table.nConstraints).sum ≤ constraint_powers.val.length := hpowers
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨i2, hi2, hi2v⟩ := Whir.Queries.usize_min (Slice.len ts) (Slice.len rows)
  obtain ⟨i4, hi4, hi4v⟩ := Whir.Queries.usize_min i2 (Slice.len bus_forms)
  obtain ⟨i6, hi6, hi6v⟩ := Whir.Queries.usize_min i4 (Slice.len weights)
  have hi6v' : i6.val = ts.val.length := by
    rw [hi6v, hi4v, hi2v]; simp only [Slice.len_val, Slice.length]; omega
  unfold bus.table_terminal bus.table_terminal_loop
  rust_steps [hzero, Library.slice_len ts, Library.slice_len rows, hi2,
    Library.slice_len bus_forms, hi4, Library.slice_len weights, hi6]
  set CP := constraint_powers.val.map toE with hCP
  set FP := form_powers.val.map toE with hFP
  set L := (tables.zip (Fs.zip (weights.val.map toE))).zip (rows.val.map fun row ↦ toEs row.2)
    with hL
  have hLl : L.length = tables.length := by simp [hL]; omega
  have hLt : L.map (·.1.1) = tables := by
    have hfst : (fun x : (Table × List Form × E) × List E ↦ x.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [hL, hfst, ← List.map_map, List.map_fst_zip (by simp; omega),
      List.map_fst_zip (by simp; omega)]
  refine Loops.range_loop _ i6
    (fun i (acc : field.E × Std.Usize) ↦ toE acc.1 = terminalOf CP FP (L.take i) 0 0 ∧
      acc.2.val = ((tables.take i).map Table.nConstraints).sum) _ ?_ ?_
    0#usize (zero, 0#usize) (by scalar_tac) (by simp [terminalOf, hzerov])
  · rintro i ⟨terminal, cursor⟩ hi ⟨hinv, -⟩
    refine ⟨terminal, ?_, ?_⟩
    · exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl
    · rw [hinv, List.take_of_length_le (by omega)]
  · rintro i ⟨terminal, cursor⟩ hi ⟨hinv, hcur⟩
    simp only at hinv hcur
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i i6 hi
    obtain ⟨t, htv, htg⟩ := Library.slice_index ts i (by simp only [Slice.length]; omega)
    obtain ⟨T, hT, hrep⟩ := forall₂_at ht htg
    have hTmem : T ∈ tables := List.mem_of_getElem? hT
    obtain ⟨n, hn, hnv⟩ := hrep.n_constraints
    have hstep : ((tables.take (i.val + 1)).map Table.nConstraints).sum =
        ((tables.take i.val).map Table.nConstraints).sum + T.nConstraints := by
      rw [List.take_add_one, hT]
      simp
    have hle := sum_take_le (tables.map Table.nConstraints) (i.val + 1)
    rw [← List.map_take] at hle
    have hcpl := constraint_powers.property
    obtain ⟨i1, hadd, hi1v⟩ := Multilinear.usize_add cursor n (by scalar_tac)
    obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.slice_index_range constraint_powers cursor i1
      (by omega) (by simp only [Slice.length]; omega)
    obtain ⟨⟨p, v⟩, hrow, hrowg⟩ := Library.slice_index rows i (by
      simp only [Slice.length]; omega)
    have hvw : v.length = T.width := by
      have := hwidth i.val (p, v) hrowg
      rwa [List.getD_eq_getElem?_getD, hT] at this
    obtain ⟨v1, hv1, hv1v⟩ := hrep.constraints v hvw
    have hsl : s.val.length = T.nConstraints := by
      rw [hsv]; simp only [List.slice, List.length_take, List.length_drop]; omega
    obtain ⟨summand, hsum, hsumv⟩ := Multilinear.dot_spec s v1 (by
      have := congrArg List.length hv1v
      rw [List.length_map, tables_constraints_length T hTmem] at this
      simp only [Slice.length]; omega)
    obtain ⟨v2, hv2, hv2g⟩ := Library.slice_index bus_forms i (by
      simp only [Slice.length]; omega)
    obtain ⟨F, hFg⟩ : ∃ F, Fs[i.val]? = some F := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hFrep := hF.rows i.val v2 F hv2g hFg
    rw [List.getD_eq_getElem?_getD, hT] at hFrep
    obtain ⟨fv, hfv, hfvv⟩ := forms_at_spec v2 v T.width F hFrep hvw.ge
    obtain ⟨w, hw, hwg⟩ := Library.slice_index weights i (by simp only [Slice.length]; omega)
    obtain ⟨e1, he1, he1v⟩ := Multilinear.dot_spec form_powers fv (by
      have h1 := congrArg List.length hfvv
      have h2 := hFrep.length_eq
      have h3 := htrees v2 (List.mem_of_getElem? hv2g)
      simp only [toEs, List.length_map] at h1
      simp only [Slice.length] at h3 ⊢; omega)
    obtain ⟨e2, he2, he2v⟩ := E.add_spec summand e1
    obtain ⟨e3, he3, he3v⟩ := E.mul_spec w e2
    obtain ⟨terminal', hta, htav⟩ := E.add_assign_spec terminal e3
    have hLg : L[i.val]? = some ((T, F, toE w), toEs v) := by
      simp [hL, List.getElem?_zip_eq_some, hT, hFg, hwg, hrowg]
    refine ⟨i', (terminal', i1), hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq htv _).trans ((bind_of_eq hn _).trans
        ((bind_of_eq hadd _).trans ((bind_of_eq hs _).trans ((bind_of_eq hrow _).trans
        ((bind_of_eq (Library.vec_deref v) _).trans ((bind_of_eq hv1 _).trans
        ((bind_of_eq (Library.vec_deref v1) _).trans ((bind_of_eq hsum _).trans
        ((bind_of_eq hv2 _).trans ((bind_of_eq (Library.vec_deref v2) _).trans
        ((bind_of_eq (Library.vec_deref v) _).trans ((bind_of_eq hfv _).trans
        ((bind_of_eq hw _).trans ((bind_of_eq (Library.vec_deref fv) _).trans
        ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq he3 _).trans
        ((bind_of_eq hta _).trans rfl)))))))))))))))))))
    · have hfvv' : fv.val.map toE = F.map (·.evaluate (rowOf v)) := hfvv
      have hsumL : ((L.take i.val).map (·.1.1.nConstraints)).sum = cursor.val := by
        rw [hcur, ← hLt, List.map_take, List.map_take, List.map_map]
        rfl
      simp only
      rw [hi', List.take_add_one, hLg, Option.toList_some, terminalOf_append, hsumL, terminalOf,
        terminalOf, ← hinv, htav, he3v, he2v, hsumv, he1v, hsv, hv1v, hfvv', Nat.zero_add]
      simp only [List.slice, List.map_take, List.map_drop, hi1v, hnv, Nat.add_sub_cancel_left]
      rfl
    · simp only
      rw [hi1v, hi', hstep, hcur, hnv]

/-! ## The table sumcheck -/

/-- The statement's `tableWeights` gives a weight per height. -/
theorem tableWeights_length (heights : List ℕ) (equalityPoint point : List E) :
    (tableWeights heights equalityPoint point).length = heights.length := by
  unfold tableWeights
  generalize hinit : (heights.map fun _ ↦ (1 : E)) = init
  have hlen : init.length = heights.length := by rw [← hinit, List.length_map]
  clear hinit
  induction point.zipIdx generalizing init with
  | nil => exact hlen
  | cons p rest ih => exact ih _ (by simp [hlen])

theorem foldl_max_le (b : ℕ) : ∀ (l : List ℕ) (init : ℕ), init ≤ b → (∀ x ∈ l, x ≤ b) →
    l.foldl max init ≤ b
  | [], init, h, _ => h
  | x :: l, init, h, hl => foldl_max_le b l _ (max_le h (hl x (by simp)))
      fun y hy ↦ hl y (by simp [hy])

theorem le_foldl_max : ∀ (l : List ℕ) (init : ℕ),
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init
  | [], init => ⟨le_rfl, by simp⟩
  | y :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max init y)
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- Four lists as long as each other, zipped: the first two of each entry. -/
theorem zip4_map_fst {α β γ δ : Type} (a : List α) (b : List β) (c : List γ) (d : List δ)
    (hb : b.length = a.length) (hc : c.length = a.length) (hd : d.length = a.length) :
    (List.zip a (List.zip b (List.zip c d))).map (fun r ↦ (r.1, r.2.1)) = a.zip b := by
  induction a generalizing b c d with
  | nil => simp
  | cons x a ih =>
    cases b <;> cases c <;> cases d <;> simp_all

/-- Four lists as long as each other, zipped: all but the second of each entry. -/
theorem zip4_map_snd {α β γ δ : Type} (a : List α) (b : List β) (c : List γ) (d : List δ)
    (hb : b.length = a.length) (hc : c.length = a.length) (hd : d.length = a.length) :
    (List.zip a (List.zip b (List.zip c d))).map (fun r ↦ (r.1, r.2.2.1, r.2.2.2)) =
      a.zip (c.zip d) := by
  induction a generalizing b c d with
  | nil => simp
  | cons x a ih =>
    cases b <;> cases c <;> cases d <;> simp_all

/-- **`table_sumcheck`**, checked, runs the statement's `tableSumcheck`, for tables standing for
the statement's and forms standing for `Fs`. The Rust reads a row per table with a height where
the statement reads one per table with a height, forms and a weight, so there is a height and a
row of forms per table (`hheights`, `FormsRep`); the form powers are as many as a table's forms
(`htrees`) and the constraint powers cover the constraints (`hpowers`), `dot`'s assertions; and
the equality point has a coordinate per round (`hequality`), which the Rust indexes. -/
theorem table_sumcheck_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (ts : Slice layout.Table) (heights : Slice Std.Usize)
    (bus_forms : Slice (alloc.vec.Vec layout.Form))
    (constraint_powers form_powers equality_point : Slice field.E) (target : field.E)
    (t : transcript.Transcript) (Fs : List (List Form)) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hc : t.checked = true)
    (ht : List.Forall₂ TableRep ts.val tables) (hF : FormsRep bus_forms.val Fs)
    (hheights : heights.length = ts.length)
    (htrees : ∀ f ∈ bus_forms.val, f.length = form_powers.length)
    (hpowers : (tables.map Table.nConstraints).sum ≤ constraint_powers.length)
    (hequality : ∀ x ∈ heights.val, x.val ≤ equality_point.length) :
    ∃ r t', bus.table_sumcheck ts heights bus_forms constraint_powers form_powers equality_point
        target t = ok (r, t') ∧ Transcript.WF t' ∧ t'.checked = t.checked ∧
      t'.sponge.ground = none ∧
      Agrees toTableRows roots r t'
        (runV (tableSumcheck (heights.val.map (·.val)) Fs (constraint_powers.val.map toE)
          (form_powers.val.map toE) (equality_point.val.map toE) (toE target))
          (toVState roots t)) := by
  have hl : ts.val.length = tables.length := ht.length_eq
  have hheights' : heights.val.length = ts.val.length := hheights
  set H := heights.val.map (·.val) with hH
  set CP := constraint_powers.val.map toE with hCP
  set FP := form_powers.val.map toE with hFP
  set EP := equality_point.val.map toE with hEP
  have hHl : H.length = tables.length := by simp [hH]; omega
  have hstmt : tableSumcheck H Fs CP FP EP (toE target) =
      (sumcheck (toE target) 4 (List.replicate (H.foldl max 0) none) >>= fun p ↦
        tableTerms CP FP p.1.reverse
          (List.zip tables (List.zip H (List.zip Fs (tableWeights H EP p.1.reverse)))) 0 0 >>=
        fun q ↦ VerifierProgram.require (q.1 = p.2) >>= fun _ ↦ .ret q.2) := rfl
  obtain ⟨n, hn, hnv⟩ := largest_spec heights
  obtain ⟨nones, hnones, hnonesv⟩ := Library.from_elem
    (core.option.Option.Insts.CoreCloneClone field.E.Insts.CoreCloneClone) Whir.option_clone
    core.option.Option.None n
  obtain ⟨r, t2, hr, hwf2, hc2, hg2, hagree⟩ := Transcript.sumcheck_spec roots t target 4#usize
    nones h hg (by
      intro e he
      rw [hnonesv] at he
      rw [List.eq_of_mem_replicate he]
      decide)
  have hnm : nones.val.map (Option.map toE) = List.replicate (H.foldl max 0) none := by
    rw [hnonesv, hnv]; simp [hH]
  rw [hnm, show (4#usize).val = 4 from rfl] at hagree
  unfold bus.table_sumcheck
  cases r with
  | Err err =>
    have hrun : runV (sumcheck (toE target) 4 (List.replicate (H.foldl max 0) none))
        (toVState roots t) = none := hagree
    refine ⟨.Err err, t2, ?_, hwf2, hc2, hg2, ?_⟩
    · exact (bind_of_eq hn _).trans ((bind_of_eq hnones _).trans
        ((bind_of_eq (Library.vec_deref nones) _).trans ((bind_of_eq hr _).trans
        ((bind_of_eq (Multilinear.branch_err err) _).trans
        ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl)))))
    · show _ = none
      rw [hstmt, Whir.runV_none_bind hrun]
  | Ok val =>
    obtain ⟨challenges, claim⟩ := val
    have hrun : runV (sumcheck (toE target) 4 (List.replicate (H.foldl max 0) none))
        (toVState roots t) = some ((toEs challenges, toE claim), toVState roots t2) := hagree
    have hchl : challenges.val.length = H.foldl max 0 := by
      have := Whir.runV_sumcheck_length 4 _ _ hrun
      simpa [toEs] using this
    obtain ⟨point, hpoint, hpointv⟩ := reversed_spec challenges
    have hpl : point.val.length = H.foldl max 0 := by rw [hpointv, List.length_reverse, hchl]
    have hP : point.val.map toE = (toEs challenges).reverse := by
      rw [hpointv, List.map_reverse]; rfl
    obtain ⟨weights, hweights, hweightsv⟩ := table_weights_spec point equality_point heights
      (Slice.len ts) (by simpa using hheights) (by
        show point.val.length ≤ equality_point.val.length
        rw [hpl]
        refine foldl_max_le _ _ _ (Nat.zero_le _) fun x hx ↦ ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hequality y hy)
    rw [hP] at hweightsv
    obtain ⟨r1, t3, hr1, hwf3, hc3, hg3, hagree3⟩ := read_table_rows_spec roots ts heights point
      t2 tables hwf2 hg2 ht hheights (by
        intro x hx
        show x.val ≤ point.val.length
        rw [hpl]
        exact (le_foldl_max H 0).2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [hP] at hagree3
    set W := tableWeights H EP (toEs challenges).reverse with hW
    have hWl : W.length = tables.length := by rw [hW, tableWeights_length, hHl]
    have hrunT : runV (tableSumcheck H Fs CP FP EP (toE target)) (toVState roots t) =
        (((runV (readRows (toEs challenges).reverse (tables.zip H)) (toVState roots t2)).map
          fun p ↦ ((terminalOf CP FP ((tables.zip (Fs.zip W)).zip (p.1.map (·.2))) 0 0, p.1),
            p.2)).bind fun q ↦
          runV (VerifierProgram.require (q.1.1 = toE claim) >>= fun _ ↦ .ret q.1.2) q.2) := by
      rw [hstmt, Whir.runV_some_bind hrun, runV_bind, runV_tableTerms,
        zip4_map_fst _ _ _ _ hHl hF.length' hWl, zip4_map_snd _ _ _ _ hHl hF.length' hWl]
    cases r1 with
    | Err err =>
      have hrun3 : runV (readRows (toEs challenges).reverse (tables.zip H))
          (toVState roots t2) = none := hagree3
      refine ⟨.Err err, t3, ?_, hwf3, hc3.trans hc2, hg3, ?_⟩
      · exact (bind_of_eq hn _).trans ((bind_of_eq hnones _).trans
          ((bind_of_eq (Library.vec_deref nones) _).trans ((bind_of_eq hr _).trans
          ((bind_of_eq (Multilinear.branch_ok (challenges, claim)) _).trans
          ((bind_of_eq (Library.vec_deref challenges) _).trans ((bind_of_eq hpoint _).trans
          ((bind_of_eq (Library.vec_deref point) _).trans
          ((bind_of_eq (Library.slice_len ts) _).trans
          ((bind_of_eq hweights _).trans ((bind_of_eq hr1 _).trans
          ((bind_of_eq (Multilinear.branch_err err) _).trans
          ((bind_of_eq (Multilinear.from_residual_err _ err) _).trans rfl))))))))))))
      · show _ = none
        rw [hrunT, hrun3]
        rfl
    | Ok val1 =>
      have hrun3 : runV (readRows (toEs challenges).reverse (tables.zip H))
          (toVState roots t2) = some (toTableRows val1, toVState roots t3) := hagree3
      have hwidths : val1.val.map (fun row ↦ row.2.length) = tables.map Table.width := by
        have := runV_readRows_length _ _ hrun3
        have hfst : (fun x : Table × ℕ ↦ x.1.width) = Table.width ∘ Prod.fst := rfl
        rw [hfst, ← List.map_map, List.map_fst_zip (by omega)] at this
        simpa [toTableRows, toEs, Function.comp_def, Slice.length] using this
      have hc3' : t3.checked = true := (hc3.trans hc2).trans hc
      obtain ⟨terminal, hterminal, hterminalv⟩ := table_terminal_spec ts val1 bus_forms weights
        constraint_powers form_powers Fs ht hF (by
          have := congrArg List.length hwidths
          simp only [List.length_map] at this
          simp only [Slice.length]; omega) (by
          have := congrArg List.length hweightsv
          simp only [toEs, List.length_map] at this
          simp only [Slice.length]; omega) (by
          intro i row hrow
          have := congrArg (fun l ↦ l[i]?) hwidths
          simp only [List.getElem?_map, hrow, Option.map_some] at this
          rw [List.getD_eq_getElem?_getD]
          cases hT : tables[i]? with
          | none => rw [hT] at this; cases this
          | some T =>
            rw [hT] at this
            exact Option.some.inj this) htrees hpowers
      have hterminalv' : toE terminal =
          terminalOf CP FP ((tables.zip (Fs.zip W)).zip ((toTableRows val1).map (·.2))) 0 0 := by
        rw [hterminalv, show weights.val.map toE = W from hweightsv]
        simp only [toTableRows, List.map_map, Function.comp_def]
        rfl
      by_cases heq : toE terminal = toE claim
      · refine ⟨.Ok val1, t3, ?_, hwf3, hc3.trans hc2, hg3, ?_⟩
        · exact (bind_of_eq hn _).trans ((bind_of_eq hnones _).trans
            ((bind_of_eq (Library.vec_deref nones) _).trans ((bind_of_eq hr _).trans
            ((bind_of_eq (Multilinear.branch_ok (challenges, claim)) _).trans
            ((bind_of_eq (Library.vec_deref challenges) _).trans ((bind_of_eq hpoint _).trans
            ((bind_of_eq (Library.vec_deref point) _).trans
            ((bind_of_eq (Library.slice_len ts) _).trans
            ((bind_of_eq hweights _).trans ((bind_of_eq hr1 _).trans
            ((bind_of_eq (Multilinear.branch_ok val1) _).trans
            ((bind_of_eq ((Transcript.checked_spec t3).trans (congrArg ok hc3')) _).trans
            ((bind_of_eq (Library.vec_deref val1) _).trans
            ((bind_of_eq (Library.vec_deref weights) _).trans
            ((bind_of_eq hterminal _).trans ((bind_of_eq (E.eq_spec terminal claim) _).trans
            ((bind_of_eq (Multilinear.require_true _ _ (decide_eq_true heq)) _).trans
            ((bind_of_eq (Multilinear.branch_ok ()) _).trans rfl))))))))))))))))))
        · show _ = some _
          rw [hrunT, hrun3, Option.map_some, Option.bind_some,
            Whir.runV_require_bind_pos (hterminalv'.symm.trans heq), runV_ret]
      · refine ⟨.Err .TableSumcheckTerminal, t3, ?_, hwf3, hc3.trans hc2, hg3, ?_⟩
        · exact (bind_of_eq hn _).trans ((bind_of_eq hnones _).trans
            ((bind_of_eq (Library.vec_deref nones) _).trans ((bind_of_eq hr _).trans
            ((bind_of_eq (Multilinear.branch_ok (challenges, claim)) _).trans
            ((bind_of_eq (Library.vec_deref challenges) _).trans ((bind_of_eq hpoint _).trans
            ((bind_of_eq (Library.vec_deref point) _).trans
            ((bind_of_eq (Library.slice_len ts) _).trans
            ((bind_of_eq hweights _).trans ((bind_of_eq hr1 _).trans
            ((bind_of_eq (Multilinear.branch_ok val1) _).trans
            ((bind_of_eq ((Transcript.checked_spec t3).trans (congrArg ok hc3')) _).trans
            ((bind_of_eq (Library.vec_deref val1) _).trans
            ((bind_of_eq (Library.vec_deref weights) _).trans
            ((bind_of_eq hterminal _).trans ((bind_of_eq (E.eq_spec terminal claim) _).trans
            ((bind_of_eq (Multilinear.require_false _ _ (decide_eq_false heq)) _).trans
            ((bind_of_eq (Multilinear.branch_err _) _).trans
            ((bind_of_eq (Multilinear.from_residual_err _ _) _).trans rfl)))))))))))))))))))
        · show _ = none
          rw [hrunT, hrun3, Option.map_some, Option.bind_some,
            Whir.runV_require_bind_neg (fun hq ↦ heq (hterminalv'.trans hq))]

end VerifierProofs.Bus
