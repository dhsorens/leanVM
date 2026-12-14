import VerifierProofs.Bus.Forms

/-!
# The bus's initial forms: `vec![vec![Form::default(); N_TREES]; tables.len()]`

`Form::clone` is not the identity in the extraction (a `Form` is a `BTreeMap`, whose `clone` is
opaque), so `vec![x; n]` and `Vec::clone` are taken up to a relation the element's `clone`
respects (`from_elem_rel`, `vec_clone_rel`). With `FormOps.clone` the relation is "evaluates the
same", and the initial forms stand for the statement's empty forms (`initial_forms_spec`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bus

/-! ## Cloning up to a relation -/

/-- A `mapM` of a function whose results are related to its arguments: related lists. -/
theorem mapM_rel {T : Type} (f : T → RustM T) (P : T → T → Prop)
    (hf : ∀ x, ∃ y, f x = ok y ∧ P x y) (l : List T) :
    ∃ l', List.mapM f l = ok l' ∧ List.Forall₂ P l l' := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨y, hy, hP⟩ := hf x
    obtain ⟨l', hl', hPl⟩ := ih
    refine ⟨y :: l', ?_, .cons hP hPl⟩
    rw [List.mapM_cons, hy, hl']
    simp [Functor.map]

/-- An entry of a list related to another is related to one of its entries. -/
theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') {y : β} (hy : y ∈ l') : ∃ x ∈ l, P x y := by
  induction h with
  | nil => cases hy
  | cons hP _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hP⟩
    · obtain ⟨x, hx, hPx⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hPx⟩

/-- `vec![x; n]`, for a `Clone` whose result is related to its argument: `n` entries, each `x` or
related to it. -/
theorem from_elem_rel {T : Type} (inst : core.clone.Clone T) (P : T → T → Prop)
    (hc : ∀ x, ∃ y, inst.clone x = ok y ∧ P x y) (x : T) (n : Std.Usize) :
    ∃ r : Slice T, alloc.vec.from_elem inst x n = ok (r : alloc.vec.Vec T) ∧
      r.val.length = n.val ∧ ∀ y ∈ r.val, y = x ∨ P x y := by
  obtain ⟨l', hl', hP⟩ := mapM_rel inst.clone P hc (List.replicate (n.val - 1) x)
  have hlen : l'.length = n.val - 1 := by simpa using hP.length_eq.symm
  simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create]
  by_cases h0 : n.val = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨Slice.new T, Aeneas.Std.bind_ok _ _, by simp, by simp⟩
  · simp only [h0, ↓reduceIte]
    have h2 : (l' ++ [x]).length ≤ Usize.max := by
      have := n.hBounds
      simp only [List.length_append, hlen, List.length_cons, List.length_nil]
      scalar_tac
    refine ⟨Slice.from (l' ++ [x]) h2, ?_, ?_, ?_⟩
    · split
      · rename_i cloned heq
        rw [hl', RustM.match.ok] at heq
        cases heq
        simp only [h2, ↓reduceDIte]
        exact Aeneas.Std.bind_ok _ _
      · rename_i heq; rw [hl', RustM.match.ok] at heq; cases heq
      · rename_i heq; rw [hl', RustM.match.ok] at heq; cases heq
    · rw [Keccak256Proofs.slice_from_val]
      simp only [List.length_append, hlen, List.length_cons, List.length_nil]
      omega
    · intro y hy
      rw [Keccak256Proofs.slice_from_val] at hy
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨x', hx', hPx⟩ := forall₂_mem_right hP h
        rw [List.eq_of_mem_replicate hx'] at hPx
        exact .inr hPx
      · exact .inl (by simpa using h)

/-- `Vec::clone`'s loop, for a `Clone` whose result is related to its argument. -/
theorem vec_clone_loop_rel {T : Type} (inst : core.clone.Clone T) (P : T → T → Prop)
    (hc : ∀ x, ∃ y, inst.clone x = ok y ∧ P x y) :
    ∀ (l : List T) (iter acc : Slice T), iter.val = l →
      acc.val.length + l.length ≤ Usize.max →
      ∃ r : Slice T, alloc.vec.Vec.Insts.CoreCloneClone.clone_loop inst iter acc = ok r ∧
        ∃ l', r.val = acc.val ++ l' ∧ List.Forall₂ P l l' := by
  intro l
  induction l with
  | nil =>
    intro iter acc hl _
    refine ⟨acc, ?_, [], by simp, .nil⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    exact (bind_of_eq (Transcript.Reads.iter_next_nil iter hl) _).trans rfl
  | cons x l ih =>
    intro iter acc hl hlen
    obtain ⟨iter', hnext, hl'⟩ := Transcript.Reads.iter_next_cons iter x l hl
    obtain ⟨y, hy, hP⟩ := hc x
    obtain ⟨acc1, hpush', hacc1⟩ := Transcript.Reads.seq_push_eq acc y (by
      simp only [List.length_cons] at hlen
      omega)
    obtain ⟨r, hr, l', hrv, hPl⟩ := ih iter' acc1 hl' (by
      rw [hacc1]
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega)
    refine ⟨r, ?_, y :: l', by rw [hrv, hacc1, List.append_assoc]; rfl, .cons hP hPl⟩
    refine (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) ?_).trans hr
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    exact (bind_of_eq hnext _).trans ((bind_of_eq hy _).trans ((bind_of_eq hpush' _).trans rfl))

/-- `Vec::clone`, for a `Clone` whose result is related to its argument: a vector related entry
by entry. -/
theorem vec_clone_rel {T : Type} (inst : core.clone.Clone T) (P : T → T → Prop)
    (hc : ∀ x, ∃ y, inst.clone x = ok y ∧ P x y) (v : alloc.vec.Vec T) :
    ∃ r : alloc.vec.Vec T, alloc.vec.Vec.Insts.CoreCloneClone.clone inst v = ok r ∧
      List.Forall₂ P v.val r.val := by
  obtain ⟨r, hr, l', hrv, hP⟩ := vec_clone_loop_rel inst P hc v.val v (Slice.new T) rfl (by
    have := v.property
    simpa using this)
  refine ⟨r, ?_, by simpa [hrv] using hP⟩
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  exact (bind_of_eq (v := Slice.new T) rfl _).trans
    ((bind_of_eq (Transcript.Reads.vec_deref_eq v) _).trans
    ((bind_of_eq (Transcript.Reads.slice_iter_eq v) _).trans ((bind_of_eq hr _).trans rfl)))

/-! ## The initial forms -/

/-- **The bus's initial forms**, `vec![vec![Form::default(); N_TREES]; n]` for `n` the tables'
count: a row of three forms per table, each standing for the statement's empty form. -/
theorem initial_forms_spec (ops : FormOps) (n : Std.Usize) (hn : n.val = tables.length) :
    ∃ (f : layout.Form) (row forms : Slice _),
      layout.Form.Insts.CoreDefaultDefault.default = ok f ∧
      alloc.vec.from_elem layout.Form.Insts.CoreCloneClone f bus.N_TREES =
        ok (row : alloc.vec.Vec layout.Form) ∧
      alloc.vec.from_elem (alloc.vec.Vec.Insts.CoreCloneClone layout.Form.Insts.CoreCloneClone)
        (row : alloc.vec.Vec layout.Form) n =
        ok (forms : alloc.vec.Vec (alloc.vec.Vec layout.Form)) ∧
      FormsRep forms.val (tables.map fun _ ↦ [{}, {}, {}]) ∧
      ∀ r ∈ forms.val, r.val.length = 3 := by
  -- "evaluates the same", which `Form::clone` respects
  let P : layout.Form → layout.Form → Prop := fun f f' ↦
    ∀ evaluations, layout.Form.evaluate f' evaluations = layout.Form.evaluate f evaluations
  have hP : ∀ {f f' : layout.Form} {width : ℕ} {F : Form}, P f f' → FormRep width f F →
      FormRep width f' F := fun h hf evaluations he ↦ by rw [h]; exact hf evaluations he
  obtain ⟨f, hf, hempty⟩ := FormRep.default ops
  obtain ⟨row, hrow, hrowl, hrowv⟩ := from_elem_rel layout.Form.Insts.CoreCloneClone P
    ops.clone f bus.N_TREES
  have hrowl' : row.val.length = 3 := by
    rw [hrowl]
    unfold bus.N_TREES
    rfl
  have hrowrep : ∀ g ∈ row.val, ∀ width, FormRep width g {} := fun g hg width ↦ by
    rcases hrowv g hg with rfl | h
    · exact hempty width
    · exact hP h (hempty width)
  obtain ⟨forms, hforms, hformsl, hformsv⟩ := from_elem_rel
    (alloc.vec.Vec.Insts.CoreCloneClone layout.Form.Insts.CoreCloneClone)
    (fun v v' ↦ List.Forall₂ P v.val v'.val)
    (vec_clone_rel layout.Form.Insts.CoreCloneClone P ops.clone) row n
  have hrows : ∀ r ∈ forms.val, r.val.length = 3 ∧ ∀ g ∈ r.val, ∀ width, FormRep width g {} := by
    intro r hr
    rcases hformsv r hr with rfl | h
    · exact ⟨hrowl', hrowrep⟩
    · refine ⟨h.length_eq.symm.trans hrowl', fun g hg width ↦ ?_⟩
      obtain ⟨g0, hg0, hPg⟩ := forall₂_mem_right h hg
      exact hP hPg (hrowrep g0 hg0 width)
  refine ⟨f, row, forms, hf, hrow, hforms, ⟨hformsl.trans hn, by simp, ?_⟩,
    fun r hr ↦ (hrows r hr).1⟩
  intro i r F hr hF
  obtain ⟨hl, hrep⟩ := hrows r (List.mem_of_getElem? hr)
  have hF' : F = [{}, {}, {}] := by
    rw [List.getElem?_map] at hF
    cases hT : tables[i]? with
    | none => rw [hT] at hF; cases hF
    | some T => rw [hT] at hF; exact (Option.some.inj hF).symm
  subst hF'
  match hv : r.val, hl with
  | [a, b, c], _ =>
    have ha := hrep a (by rw [hv]; simp)
    have hb := hrep b (by rw [hv]; simp)
    have hc := hrep c (by rw [hv]; simp)
    exact .cons (ha _) (.cons (hb _) (.cons (hc _) .nil))

end VerifierProofs.Bus
