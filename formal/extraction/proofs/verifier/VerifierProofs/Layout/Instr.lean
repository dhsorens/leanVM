import VerifierProofs.Layout.Iter

/-!
# The instruction tables' flushes

`flushes_arith`, `flushes_set`, `flushes_deref` and `flushes_jump` give the statement's
`flushesArith`, `flushesSet`, `flushesDeref` and `flushesJump`. Each is a chain of the builders of
`Flush.lean` over constant columns, which the statement names by their position in the table's
column list.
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

/-! ## Constants -/

theorem ARITH_HEAD_COLS_eq : layout.ARITH_HEAD_COLS =
    (0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 11#usize, 12#usize, 13#usize, 14#usize) := by
  unfold layout.ARITH_HEAD_COLS; rfl

theorem ARITH_VA_COLS_eq :
    layout.ARITH_VA_COLS = Array.make 3#usize [5#usize, 6#usize, 7#usize] := by
  unfold layout.ARITH_VA_COLS; rfl

theorem ARITH_VB_COLS_eq :
    layout.ARITH_VB_COLS = Array.make 3#usize [8#usize, 9#usize, 10#usize] := by
  unfold layout.ARITH_VB_COLS; rfl

theorem TOWER_LANE_0_eq : layout.TOWER_LANE_0 =
    Array.make 3#usize [(0#usize, 0#usize), (1#usize, 2#usize), (2#usize, 1#usize)] := by
  unfold layout.TOWER_LANE_0; rfl

theorem TOWER_LANE_1_eq : layout.TOWER_LANE_1 = Array.make 5#usize [(0#usize, 1#usize),
    (1#usize, 0#usize), (1#usize, 2#usize), (2#usize, 1#usize), (2#usize, 2#usize)] := by
  unfold layout.TOWER_LANE_1; rfl

theorem TOWER_LANE_2_eq : layout.TOWER_LANE_2 = Array.make 4#usize [(0#usize, 2#usize),
    (1#usize, 1#usize), (2#usize, 0#usize), (2#usize, 2#usize)] := by
  unfold layout.TOWER_LANE_2; rfl

/-- Reading an array of columns: the column at the index, which is one of the array's. -/
theorem cols_index {N : Std.Usize} (a : Array Std.Usize N) (i : Std.Usize)
    (h : i.val < a.val.length) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val.getD i.val default ∧ x ∈ a.val := by
  obtain ⟨x, hx, hxv⟩ := Layout.array_index a i h
  exact ⟨x, hx, by simp [List.getD_eq_getElem?_getD, hxv], List.mem_of_getElem? hxv⟩

/-- An array whose item at each index stands for `g` of the index: the list of the `g i`. -/
theorem forall₂_range {T U : Type} [Inhabited T] {R : T → U → Prop} {l : List T} {n : ℕ}
    (g : ℕ → U) (hl : l.length = n) (h : ∀ i < n, R l[i]! (g i)) :
    List.Forall₂ R l ((List.range n).map g) := by
  refine List.forall₂_iff_get.2 ⟨by simp [hl], fun i h1 h2 ↦ ?_⟩
  have := h i (by omega)
  simpa [getElem!_pos, h1] using this

/-! ## `lane_products` -/

/-- **`lane_products`**: the sum of the lane's products `va_j · vb_k`. -/
theorem lane_products_spec {width : ℕ} (lane : Slice (Std.Usize × Std.Usize))
    (va vb : Array Std.Usize 3#usize) (hlane : ∀ p ∈ lane.val, p.1.val < 3 ∧ p.2.val < 3)
    (hva : ∀ x ∈ va.val, x.val < width) (hvb : ∀ x ∈ vb.val, x.val < width) :
    ∃ f, layout.lane_products lane va vb = ok f ∧
      FormRep width f (Form.sum (lane.val.map fun p ↦
        Form.prod (va.val.getD p.1.val default).val (vb.val.getD p.2.val default).val)) := by
  obtain ⟨z, hz, hzr⟩ := default_rep width
  unfold layout.lane_products
  rust_steps [hz, Library.slice_len lane]
  unfold layout.lane_products_loop
  refine Loops.range_loop _ (Slice.len lane)
    (fun i (c : layout.Form) ↦ FormRep width c (((lane.val.take i).map fun p ↦
      Form.prod (va.val.getD p.1.val default).val (vb.val.getD p.2.val default).val).foldl
        Form.add {})) _ ?_ ?_ 0#usize z (by scalar_tac) hzr
  · intro i c hi hinv
    refine ⟨c, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa using hi.ge)] at hinv
  · intro i c hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len lane) hi
    have hi_lt : i.val < lane.val.length := by simpa using hi
    obtain ⟨⟨j, k⟩, hp, hpv⟩ := Library.slice_index lane i hi_lt
    obtain ⟨hj, hk⟩ := hlane _ (List.mem_of_getElem? hpv)
    obtain ⟨x, hx, hxv, hxm⟩ := cols_index va j (by simpa using hj)
    obtain ⟨y, hy, hyv, hym⟩ := cols_index vb k (by simpa using hk)
    obtain ⟨f, hf, hfr⟩ := prod_spec x y 0#u64 width (hva x hxm) (hvb y hym)
    obtain ⟨c1, hc1, hc1r⟩ := add_rep hinv hfr
    refine ⟨i', c1, hi', ?_, ?_⟩
    · show layout.lane_products_loop.body lane va vb _ c = _
      unfold layout.lane_products_loop.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hp _).trans ((bind_of_eq hx _).trans
        ((bind_of_eq hy _).trans ((bind_of_eq hf _).trans ((bind_of_eq hc1 _).trans rfl)))))
    · rw [hi', List.take_add_one, hpv, List.map_append, List.foldl_append, hxv, hyv] at *
      exact hc1r

/-! ## `flushes_arith` -/

/-- The limbs' sums: `va_i + vb_i` at each `i`. -/
theorem arith_sums_spec {width : ℕ} (va vb : Array Std.Usize 3#usize)
    (hva : ∀ x ∈ va.val, x.val < width) (hvb : ∀ x ∈ vb.val, x.val < width) :
    ∃ a : Array layout.Form 3#usize, core.array.from_fn 3#usize
        layout.flushes_arith.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm (va, vb) = ok a ∧
      List.Forall₂ (FormRep width) a.val ((List.range 3).map fun i ↦
        (Form.col (va.val.getD i default).val).add (Form.col (vb.val.getD i default).val)) := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.from_fn_pred 3#usize
    layout.flushes_arith.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm (va, vb)
    (fun i r ↦ FormRep width r
      ((Form.col (va.val.getD i default).val).add (Form.col (vb.val.getD i default).val))) (by
      intro i hi
      obtain ⟨x, hx, hxv, hxm⟩ := cols_index va i (by simpa using hi)
      obtain ⟨y, hy, hyv, hym⟩ := cols_index vb i (by simpa using hi)
      obtain ⟨f, hf, hfr⟩ := col_spec x width (hva x hxm)
      obtain ⟨f1, hf1, hf1r⟩ := col_spec y width (hvb y hym)
      obtain ⟨f2, hf2, hf2r⟩ := add_rep hfr hf1r
      refine ⟨f2, ?_, by rw [← hxv, ← hyv]; exact hf2r⟩
      show layout.flushes_arith.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut
        (va, vb) i = _
      unfold layout.flushes_arith.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut
      exact (bind_of_eq hx _).trans ((bind_of_eq hf _).trans ((bind_of_eq hy _).trans
        ((bind_of_eq hf1 _).trans ((bind_of_eq hf2 _).trans rfl)))))
  exact ⟨a, ha, forall₂_range _ a.property hav⟩

/-- **`flushes_arith`**: the statement's `flushesArith`. -/
theorem flushes_arith_spec (opcode : Std.Usize) (multiply : Bool) :
    ∃ f, layout.flushes_arith opcode multiply = ok f ∧
      FlushesRep 15 5 f (flushesArith opcode.val multiply) := by
  obtain ⟨fl, hfl, hflr⟩ := flushes_default 15
  obtain ⟨fl1, hfl1, hfl1r⟩ := state_step_spec hflr (by omega) 0#usize 1#usize (by decide)
    (by decide)
  obtain ⟨f, hf, hfr⟩ := col_spec 2#usize 15 (by decide)
  obtain ⟨f1, hf1, hf1r⟩ := col_spec 3#usize 15 (by decide)
  obtain ⟨f2, hf2, hf2r⟩ := col_spec 4#usize 15 (by decide)
  obtain ⟨e, f3, he, hf3, hf3r⟩ := zero_rep 15
  obtain ⟨ret, hret, hretv⟩ := array_vec
    (Array.make 5#usize [f, f1, f2, f3, f3] : Array layout.Form 5#usize)
  replace hretv : ret.val = [f, f1, f2, f3, f3] := hretv
  obtain ⟨fl2, hfl2, hfl2r⟩ := bytecode_spec hfl1r (by omega) 0#usize 14#usize opcode
    (by decide) (by decide) ret (Operands := [_, _, _, _, _])
    (by rw [hretv]; exact .cons hfr (.cons hf1r (.cons hf2r (.cons hf3r (.cons hf3r .nil)))))
    (by rw [hretv]; simp)
  have hva : ∀ x ∈ (Array.make 3#usize [5#usize, 6#usize, 7#usize] :
      Array Std.Usize 3#usize).val, x.val < 15 := by
    simp [Array.make]
  have hvb : ∀ x ∈ (Array.make 3#usize [8#usize, 9#usize, 10#usize] :
      Array Std.Usize 3#usize).val, x.val < 15 := by
    simp [Array.make]
  obtain ⟨f5, hf5, hf5r⟩ := prod_spec 1#usize 2#usize 0#u64 15 (by decide) (by decide)
  obtain ⟨fl3, hfl3, hfl3r⟩ := memory_cols_spec hfl2r (by omega) hf5r 11#usize (by decide)
    (Array.make 3#usize [5#usize, 6#usize, 7#usize] : Array Std.Usize 3#usize).to_slice
    (by simp) (by simp [Array.make])
  obtain ⟨f6, hf6, hf6r⟩ := prod_spec 1#usize 3#usize 0#u64 15 (by decide) (by decide)
  obtain ⟨fl4, hfl4, hfl4r⟩ := memory_cols_spec hfl3r (by omega) hf6r 12#usize (by decide)
    (Array.make 3#usize [8#usize, 9#usize, 10#usize] : Array Std.Usize 3#usize).to_slice
    (by simp) (by simp [Array.make])
  obtain ⟨f7, hf7, hf7r⟩ := prod_spec 1#usize 4#usize 0#u64 15 (by decide) (by decide)
  unfold layout.flushes_arith
  simp only [ARITH_HEAD_COLS_eq, ARITH_VA_COLS_eq, ARITH_VB_COLS_eq, TOWER_LANE_0_eq,
    TOWER_LANE_1_eq, TOWER_LANE_2_eq]
  rust_steps [hfl, hfl1, hf, hf1, hf2, he, hf3, hf3, lift_eq _, hret, hfl2, hf5,
    (rfl : core.array.Array.as_slice _ = ok _), hfl3, hf6,
    (rfl : core.array.Array.as_slice _ = ok _), hfl4]
  cases multiply
  · obtain ⟨a, ha, har⟩ := arith_sums_spec _ _ hva hvb
    obtain ⟨r, hr, hrr⟩ := memory_spec hfl4r (by omega) hf7r 13#usize (by decide) a har
    exact ⟨r, (bind_of_eq ha _).trans ((bind_of_eq hf7 _).trans hr), hrr⟩
  · obtain ⟨g0, hg0, hg0r⟩ := lane_products_spec (width := 15)
      (Array.make 3#usize [(0#usize, 0#usize), (1#usize, 2#usize), (2#usize, 1#usize)] :
        Array (Std.Usize × Std.Usize) 3#usize).to_slice _ _ (by simp [Array.make]) hva hvb
    obtain ⟨g1, hg1, hg1r⟩ := lane_products_spec (width := 15)
      (Array.make 5#usize [(0#usize, 1#usize), (1#usize, 0#usize), (1#usize, 2#usize),
        (2#usize, 1#usize), (2#usize, 2#usize)] :
        Array (Std.Usize × Std.Usize) 5#usize).to_slice _ _ (by simp [Array.make]) hva hvb
    obtain ⟨g2, hg2, hg2r⟩ := lane_products_spec (width := 15)
      (Array.make 4#usize [(0#usize, 2#usize), (1#usize, 1#usize), (2#usize, 0#usize),
        (2#usize, 2#usize)] :
        Array (Std.Usize × Std.Usize) 4#usize).to_slice _ _ (by simp [Array.make]) hva hvb
    have hg : List.Forall₂ (FormRep 15)
        (Array.make 3#usize [g0, g1, g2] : Array layout.Form 3#usize).val [_, _, _] :=
      .cons hg0r (.cons hg1r (.cons hg2r .nil))
    obtain ⟨r, hr, hrr⟩ := memory_spec hfl4r (by omega) hf7r 13#usize (by decide) _ hg
    refine ⟨r, ?_, hrr⟩
    refine (bind_of_eq (v := (Array.make 3#usize [g0, g1, g2] : Array layout.Form 3#usize))
      ?_ _).trans ((bind_of_eq hf7 _).trans hr)
    exact (bind_of_eq (rfl : core.array.Array.as_slice _ = ok _) _).trans
      ((bind_of_eq hg0 _).trans ((bind_of_eq (rfl : core.array.Array.as_slice _ = ok _) _).trans
      ((bind_of_eq hg1 _).trans ((bind_of_eq (rfl : core.array.Array.as_slice _ = ok _) _).trans
      ((bind_of_eq hg2 _).trans rfl)))))

/-! ## `flushes_set` -/

theorem SET_HEAD_COLS_eq :
    layout.SET_HEAD_COLS = (0#usize, 1#usize, 2#usize, 6#usize, 7#usize) := by
  unfold layout.SET_HEAD_COLS; rfl

theorem SET_K_COLS_eq : layout.SET_K_COLS = Array.make 3#usize [3#usize, 4#usize, 5#usize] := by
  unfold layout.SET_K_COLS; rfl

theorem OP_SET_eq : layout.OP_SET = 2#usize := by unfold layout.OP_SET; rfl

/-- Reading a known item of an array. -/
theorem cols_at {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize) (x : T)
    (h : a.val[i.val]? = some x) : Array.index_usize a i = ok x := by
  obtain ⟨y, hy, hyv⟩ := Layout.array_index a i (by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at h
    cases h)
  rw [h] at hyv
  cases hyv
  exact hy

/-- **`flushes_set`**: the statement's `flushesSet`. -/
theorem flushes_set_spec :
    ∃ f, layout.flushes_set = ok f ∧ FlushesRep 8 3 f flushesSet := by
  obtain ⟨fl, hfl, hflr⟩ := flushes_default 8
  obtain ⟨fl1, hfl1, hfl1r⟩ := state_step_spec hflr (by omega) 0#usize 1#usize (by decide)
    (by decide)
  obtain ⟨f, hf, hfr⟩ := col_spec 2#usize 8 (by decide)
  obtain ⟨f1, hf1, hf1r⟩ := col_spec 3#usize 8 (by decide)
  obtain ⟨f2, hf2, hf2r⟩ := col_spec 4#usize 8 (by decide)
  obtain ⟨f3, hf3, hf3r⟩ := col_spec 5#usize 8 (by decide)
  obtain ⟨e, f4, he, hf4, hf4r⟩ := zero_rep 8
  obtain ⟨ret, hret, hretv⟩ := array_vec
    (Array.make 5#usize [f, f1, f2, f3, f4] : Array layout.Form 5#usize)
  replace hretv : ret.val = [f, f1, f2, f3, f4] := hretv
  obtain ⟨fl2, hfl2, hfl2r⟩ := bytecode_spec hfl1r (by omega) 0#usize 7#usize 2#usize
    (by decide) (by decide) ret (Operands := [_, _, _, _, _])
    (by rw [hretv]; exact .cons hfr (.cons hf1r (.cons hf2r (.cons hf3r (.cons hf4r .nil)))))
    (by rw [hretv]; simp)
  obtain ⟨f5, hf5, hf5r⟩ := prod_spec 1#usize 2#usize 0#u64 8 (by decide) (by decide)
  obtain ⟨fl3, hfl3, hfl3r⟩ := memory_cols_spec hfl2r (by omega) hf5r 6#usize (by decide)
    (Array.make 3#usize [3#usize, 4#usize, 5#usize] : Array Std.Usize 3#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  unfold layout.flushes_set
  simp only [SET_HEAD_COLS_eq, SET_K_COLS_eq, OP_SET_eq]
  rust_steps [hfl, hfl1, hf, cols_at _ 0#usize 3#usize rfl, hf1, cols_at _ 1#usize 4#usize rfl,
    hf2, cols_at _ 2#usize 5#usize rfl, hf3, he, hf4, lift_eq _, hret, hfl2, hf5,
    (rfl : core.array.Array.as_slice _ = ok _)]
  exact ⟨fl3, hfl3, hfl3r⟩

/-! ## `flushes_deref` -/

theorem DEREF_HEAD_COLS_eq : layout.DEREF_HEAD_COLS =
    (0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize) := by
  unfold layout.DEREF_HEAD_COLS; rfl

theorem DEREF_COUNT_COLS_eq :
    layout.DEREF_COUNT_COLS = (11#usize, 12#usize, 13#usize, 14#usize) := by
  unfold layout.DEREF_COUNT_COLS; rfl

theorem DEREF_V3_COLS_eq :
    layout.DEREF_V3_COLS = Array.make 3#usize [8#usize, 9#usize, 10#usize] := by
  unfold layout.DEREF_V3_COLS; rfl

theorem OP_DEREF_eq : layout.OP_DEREF = 3#usize := by unfold layout.OP_DEREF; rfl

/-- A lane of the local word and its two gated copies. -/
theorem gated_spec (lane : Std.Usize) (h : lane.val < 15) :
    ∃ a : Array layout.Form 3#usize,
      layout.flushes_deref.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayForm3.call
        (5#usize, 6#usize) lane = ok a ∧
      List.Forall₂ (FormRep 15) a.val
        [Form.col lane.val, Form.prod 5 lane.val, Form.prod 6 lane.val] := by
  obtain ⟨f, hf, hfr⟩ := col_spec lane 15 h
  obtain ⟨f1, hf1, hf1r⟩ := prod_spec 5#usize lane 0#u64 15 (by decide) h
  obtain ⟨f2, hf2, hf2r⟩ := prod_spec 6#usize lane 0#u64 15 (by decide) h
  have hrep : List.Forall₂ (FormRep 15)
      (Array.make 3#usize [f, f1, f2] : Array layout.Form 3#usize).val
      [Form.col lane.val, Form.prod 5 lane.val, Form.prod 6 lane.val] :=
    .cons hfr (.cons hf1r (.cons hf2r .nil))
  refine ⟨_, ?_, hrep⟩
  unfold layout.flushes_deref.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayForm3.call
  exact (bind_of_eq hf _).trans ((bind_of_eq hf1 _).trans ((bind_of_eq hf2 _).trans rfl))

/-- **`Form::sum`** of an array of forms. -/
theorem array_sum_spec {width : ℕ} {N : Std.Usize} (a : Array layout.Form N) {L : List Form}
    (h : List.Forall₂ (FormRep width) a.val L) :
    ∃ f, layout.Form.sum
        (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter layout.Form N) a = ok f ∧
      FormRep width f (Form.sum L) := by
  obtain ⟨it, hit, hy⟩ := yields_array a
  exact form_sum_spec _ a hit hy h

/-- **`flushes_deref`**: the statement's `flushesDeref`. -/
theorem flushes_deref_spec :
    ∃ f, layout.flushes_deref = ok f ∧ FlushesRep 15 5 f flushesDeref := by
  obtain ⟨a, ha, har⟩ := gated_spec 8#usize (by decide)
  obtain ⟨ii, hii, hiiy⟩ := yields_array a
  obtain ⟨f, hf, hfr⟩ := prod_spec 5#usize 0#usize 2#u64 15 (by decide) (by decide)
  obtain ⟨f1, hf1, hf1r⟩ := prod_spec 6#usize 1#usize 0#u64 15 (by decide) (by decide)
  obtain ⟨jj, hjj, hjjy⟩ := yields_array
    (Array.make 2#usize [f, f1] : Array layout.Form 2#usize)
  obtain ⟨c, hc, hcy⟩ := chain_spec _
    (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter layout.Form 2#usize) hiiy hjj
    hjjy
  obtain ⟨f2, hf2, hf2r⟩ := form_sum_spec (width := 15)
    (core.iter.traits.collect.IntoIterator.Blanket
      (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator layout.Form 3#usize)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator layout.Form 2#usize)))
    c rfl hcy (List.rel_append har (.cons hfr (.cons hf1r .nil)))
  obtain ⟨a1, ha1, ha1r⟩ := gated_spec 9#usize (by decide)
  obtain ⟨f3, hf3, hf3r⟩ := array_sum_spec a1 ha1r
  obtain ⟨a2, ha2, ha2r⟩ := gated_spec 10#usize (by decide)
  obtain ⟨f4, hf4, hf4r⟩ := array_sum_spec a2 ha2r
  obtain ⟨fl, hfl, hflr⟩ := flushes_default 15
  obtain ⟨fl1, hfl1, hfl1r⟩ := state_step_spec hflr (by omega) 0#usize 1#usize (by decide)
    (by decide)
  obtain ⟨f5, hf5, hf5r⟩ := col_spec 2#usize 15 (by decide)
  obtain ⟨f6, hf6, hf6r⟩ := col_spec 3#usize 15 (by decide)
  obtain ⟨f7, hf7, hf7r⟩ := col_spec 4#usize 15 (by decide)
  obtain ⟨f8, hf8, hf8r⟩ := col_spec 5#usize 15 (by decide)
  obtain ⟨f9, hf9, hf9r⟩ := col_spec 6#usize 15 (by decide)
  obtain ⟨ret, hret, hretv⟩ := array_vec
    (Array.make 5#usize [f5, f6, f7, f8, f9] : Array layout.Form 5#usize)
  replace hretv : ret.val = [f5, f6, f7, f8, f9] := hretv
  obtain ⟨fl2, hfl2, hfl2r⟩ := bytecode_spec hfl1r (by omega) 0#usize 14#usize 3#usize
    (by decide) (by decide) ret (Operands := [_, _, _, _, _])
    (by rw [hretv]; exact .cons hf5r (.cons hf6r (.cons hf7r (.cons hf8r (.cons hf9r .nil)))))
    (by rw [hretv]; simp)
  obtain ⟨f10, hf10, hf10r⟩ := prod_spec 1#usize 2#usize 0#u64 15 (by decide) (by decide)
  obtain ⟨fl3, hfl3, hfl3r⟩ := memory_cols_spec hfl2r (by omega) hf10r 11#usize (by decide)
    (Array.make 1#usize [7#usize] : Array Std.Usize 1#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  obtain ⟨f11, hf11, hf11r⟩ := prod_spec 7#usize 3#usize 0#u64 15 (by decide) (by decide)
  have hstore : List.Forall₂ (FormRep 15)
      (Array.make 3#usize [f2, f3, f4] : Array layout.Form 3#usize).val [_, _, _] :=
    .cons hf2r (.cons hf3r (.cons hf4r .nil))
  obtain ⟨fl4, hfl4, hfl4r⟩ := memory_spec hfl3r (by omega) hf11r 12#usize (by decide) _ hstore
  obtain ⟨f12, hf12, hf12r⟩ := prod_spec 1#usize 4#usize 0#u64 15 (by decide) (by decide)
  obtain ⟨fl5, hfl5, hfl5r⟩ := memory_cols_spec hfl4r (by omega) hf12r 13#usize (by decide)
    (Array.make 3#usize [8#usize, 9#usize, 10#usize] : Array Std.Usize 3#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  unfold layout.flushes_deref
  simp only [DEREF_HEAD_COLS_eq, DEREF_COUNT_COLS_eq, DEREF_V3_COLS_eq, OP_DEREF_eq]
  rust_steps [cols_at _ 0#usize 8#usize rfl, ha, hii, hf, hf1, hc, hf2,
    cols_at _ 1#usize 9#usize rfl, ha1, hf3, cols_at _ 2#usize 10#usize rfl, ha2, hf4, hfl, hfl1,
    hf5, hf6, hf7, hf8, hf9, lift_eq _, hret, hfl2, hf10,
    (rfl : core.array.Array.as_slice _ = ok _), hfl3, hf11, hfl4, hf12,
    (rfl : core.array.Array.as_slice _ = ok _)]
  exact ⟨fl5, hfl5, hfl5r⟩

/-! ## `flushes_jump` -/

theorem JUMP_HEAD_COLS_eq : layout.JUMP_HEAD_COLS =
    (0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize, 13#usize) := by
  unfold layout.JUMP_HEAD_COLS; rfl

theorem JUMP_COUNT_COLS_eq :
    layout.JUMP_COUNT_COLS = (8#usize, 9#usize, 10#usize, 11#usize) := by
  unfold layout.JUMP_COUNT_COLS; rfl

theorem OP_JUMP_eq : layout.OP_JUMP = 4#usize := by unfold layout.OP_JUMP; rfl

/-- **`flushes_jump`**: the statement's `flushesJump`. -/
theorem flushes_jump_spec :
    ∃ f, layout.flushes_jump = ok f ∧ FlushesRep 14 5 f flushesJump := by
  obtain ⟨fl, hfl, hflr⟩ := flushes_default 14
  obtain ⟨f, hf, hfr⟩ := prod_spec 13#usize 6#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨f1, hf1, hf1r⟩ := prod_spec 13#usize 0#usize 1#u64 14 (by decide) (by decide)
  obtain ⟨f2, hf2, hf2r⟩ := add_rep hfr hf1r
  obtain ⟨f3, hf3, hf3r⟩ := col_pow_spec 0#usize 1#u64 14 (by decide)
  obtain ⟨f4, hf4, hf4r⟩ := add_rep hf2r hf3r
  obtain ⟨f5, hf5, hf5r⟩ := prod_spec 13#usize 7#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨f6, hf6, hf6r⟩ := prod_spec 13#usize 1#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨f7, hf7, hf7r⟩ := add_rep hf5r hf6r
  obtain ⟨f8, hf8, hf8r⟩ := col_spec 1#usize 14 (by decide)
  obtain ⟨f9, hf9, hf9r⟩ := add_rep hf7r hf8r
  obtain ⟨fl1, hfl1, hfl1r⟩ := state_derived_spec hflr (by omega) 0#usize 1#usize (by decide)
    (by decide) hf4r hf9r
  obtain ⟨f10, hf10, hf10r⟩ := col_spec 2#usize 14 (by decide)
  obtain ⟨f11, hf11, hf11r⟩ := col_spec 3#usize 14 (by decide)
  obtain ⟨f12, hf12, hf12r⟩ := col_spec 4#usize 14 (by decide)
  obtain ⟨e, f13, he, hf13, hf13r⟩ := zero_rep 14
  obtain ⟨ret, hret, hretv⟩ := array_vec
    (Array.make 5#usize [f10, f11, f12, f13, f13] : Array layout.Form 5#usize)
  replace hretv : ret.val = [f10, f11, f12, f13, f13] := hretv
  obtain ⟨fl2, hfl2, hfl2r⟩ := bytecode_spec hfl1r (by omega) 0#usize 11#usize 4#usize
    (by decide) (by decide) ret (Operands := [_, _, _, _, _])
    (by
      rw [hretv]
      exact .cons hf10r (.cons hf11r (.cons hf12r (.cons hf13r (.cons hf13r .nil)))))
    (by rw [hretv]; simp)
  obtain ⟨f15, hf15, hf15r⟩ := prod_spec 1#usize 2#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨fl3, hfl3, hfl3r⟩ := memory_cols_spec hfl2r (by omega) hf15r 8#usize (by decide)
    (Array.make 1#usize [5#usize] : Array Std.Usize 1#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  obtain ⟨f16, hf16, hf16r⟩ := prod_spec 1#usize 3#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨fl4, hfl4, hfl4r⟩ := memory_cols_spec hfl3r (by omega) hf16r 9#usize (by decide)
    (Array.make 1#usize [6#usize] : Array Std.Usize 1#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  obtain ⟨f17, hf17, hf17r⟩ := prod_spec 1#usize 4#usize 0#u64 14 (by decide) (by decide)
  obtain ⟨fl5, hfl5, hfl5r⟩ := memory_cols_spec hfl4r (by omega) hf17r 10#usize (by decide)
    (Array.make 1#usize [7#usize] : Array Std.Usize 1#usize).to_slice
    (by simp [Array.make]) (by simp [Array.make])
  unfold layout.flushes_jump
  simp only [JUMP_HEAD_COLS_eq, JUMP_COUNT_COLS_eq, OP_JUMP_eq]
  rust_steps [hfl, hf, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hfl1, hf10, hf11, hf12, he,
    hf13, hf13, lift_eq _, hret, hfl2, hf15, (rfl : core.array.Array.as_slice _ = ok _), hfl3,
    hf16, (rfl : core.array.Array.as_slice _ = ok _), hfl4, hf17,
    (rfl : core.array.Array.as_slice _ = ok _)]
  exact ⟨fl5, hfl5, hfl5r⟩

end VerifierProofs.Layout
