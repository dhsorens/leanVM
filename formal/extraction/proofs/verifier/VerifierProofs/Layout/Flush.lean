import VerifierProofs.Layout.Form
import VerifierProofs.Bus.Layout

/-!
# The flushes' builders

`Flushes::pair`, `state_derived`, `state_step`, `counted`, `bytecode`, `memory`, `memory_if_any`
and `memory_cols` against the statement's `Flushes.pair` to `Flushes.memoryCols`: each adds to
flushes that stand for the statement's (`FlushesRep`) the pair of tuples the statement's adds.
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

instance : Inhabited layout.Form := ⟨⟨⟨[]⟩⟩⟩

/-! ## Forms -/

/-- `Form::default()`: the statement's empty form. -/
theorem default_rep (width : ℕ) :
    ∃ f, layout.Form.Insts.CoreDefaultDefault.default = ok f ∧ FormRep width f {} := by
  obtain ⟨f, hf, h⟩ := Bus.FormRep.default form_ops
  exact ⟨f, hf, h width⟩

/-- `constant(c)`: the statement's `Form.const`. -/
theorem constant_rep (width : ℕ) (c : field.E) :
    ∃ f, layout.constant c = ok f ∧ FormRep width f (Form.const (toE c)) := by
  obtain ⟨f, hf, h⟩ := Bus.FormRep.constant form_ops c
  exact ⟨f, hf, h width⟩

/-- `constant(E::ZERO)`: the statement's `Form.const 0`. -/
theorem zero_rep (width : ℕ) :
    ∃ e f, field.E.ZERO = ok e ∧ layout.constant e = ok f ∧ FormRep width f (Form.const 0) := by
  obtain ⟨e, he, hev⟩ := E.ZERO_spec
  obtain ⟨f, hf, hrep⟩ := constant_rep width e
  exact ⟨e, f, he, hf, hev ▸ hrep⟩

/-- `a + b` on forms: the statement's `Form.add`. -/
theorem add_rep {width : ℕ} {a b : layout.Form} {A B : Form} (ha : FormRep width a A)
    (hb : FormRep width b B) :
    ∃ c, layout.Form.Insts.CoreOpsArithAddFormForm.add a b = ok c ∧
      FormRep width c (A.add B) := by
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨c, hc, hrep⟩ := Bus.FormRep.add_scaled form_ops one ha hb
  rw [honev] at hrep
  exact ⟨c, (bind_of_eq hone _).trans hc, hrep⟩

theorem lift_eq {α : Type} (x : α) : (lift x : RustM α) = ok x := rfl

/-- A `usize` as a `u64`: the same value. -/
theorem usize_as_u64 (x : Std.Usize) :
    ∃ y : Std.U64, lift (UScalar.cast .U64 x) = ok y ∧ y.val = x.val := by
  refine ⟨UScalar.cast .U64 x, rfl, ?_⟩
  have hx : x.val < 2 ^ System.Platform.numBits := x.hBounds
  have hle : (2 : ℕ) ^ System.Platform.numBits ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> omega)
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

/-- `[a, b, …].to_vec()` of an array's slice: the array's items. -/
theorem array_vec {T : Type} {N : Std.Usize} (a : Array T N) :
    ∃ v : alloc.vec.Vec T, alloc.slice.Slice.into_vec a.to_slice = ok v ∧ v.val = a.val :=
  ⟨a.to_slice, Whir.into_vec_ok _, by simp⟩

/-! ## Flushes -/

/-- **Rust flushes stand for the statement's**, over rows of at least `width` columns: `n`
pairs of tuples, each form standing for the statement's. -/
structure FlushesRep (width n : ℕ) (f : layout.Flushes) (F : Flushes) : Prop where
  push : TuplesRep width f.push.val F.push
  pull : TuplesRep width f.pull.val F.pull
  pushes : F.push.length = n
  pulls : F.pull.length = n

/-- `Flushes::default()`: the statement's empty flushes. -/
theorem flushes_default (width : ℕ) :
    ∃ f, layout.Flushes.Insts.CoreDefaultDefault.default = ok f ∧ FlushesRep width 0 f {} := by
  obtain ⟨v, hv, hvv⟩ := Loops.vec_new (alloc.vec.Vec layout.Form)
  have hv' : alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec layout.Form) = ok v := hv
  refine ⟨{ push := v, pull := v }, (bind_of_eq hv' _).trans rfl, ?_, ?_, rfl, rfl⟩
  · show List.Forall₂ _ v.val []
    rw [hvv]
    exact .nil
  · show List.Forall₂ _ v.val []
    rw [hvv]
    exact .nil

/-- **`Flushes::pair`**: the statement's `Flushes.pair`. -/
theorem pair_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes} (h : FlushesRep width n f F)
    (hn : n < 1000) {push pull : alloc.vec.Vec layout.Form} {Push Pull : List Form}
    (hpush : List.Forall₂ (FormRep width) push.val Push)
    (hpull : List.Forall₂ (FormRep width) pull.val Pull) :
    ∃ f', layout.Flushes.pair f push pull = ok f' ∧
      FlushesRep width (n + 1) f' (F.pair Push Pull) := by
  have hmax : 1000 ≤ Usize.max := by scalar_tac
  have hlpush : f.push.val.length = n := (List.Forall₂.length_eq h.push).trans h.pushes
  have hlpull : f.pull.val.length = n := (List.Forall₂.length_eq h.pull).trans h.pulls
  obtain ⟨v, hv, hvv⟩ := Loops.vec_push f.push push (by
    show f.push.val.length < _
    omega)
  obtain ⟨v1, hv1, hv1v⟩ := Loops.vec_push f.pull pull (by
    show f.pull.val.length < _
    omega)
  refine ⟨{ push := v, pull := v1 }, (bind_of_eq hv _).trans ((bind_of_eq hv1 _).trans rfl),
    ?_, ?_, ?_, ?_⟩
  · show List.Forall₂ _ v.val (F.push ++ [Push])
    rw [hvv]
    exact List.rel_append h.push (.cons hpush .nil)
  · show List.Forall₂ _ v1.val (F.pull ++ [Pull])
    rw [hv1v]
    exact List.rel_append h.pull (.cons hpull .nil)
  · show (F.push ++ [Push]).length = n + 1
    rw [List.length_append, h.pushes]
    rfl
  · show (F.pull ++ [Pull]).length = n + 1
    rw [List.length_append, h.pulls]
    rfl

/-- **`Flushes::state_derived`**: the statement's `Flushes.stateDerived`. -/
theorem state_derived_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) (pc fp : Std.Usize) (hpc : pc.val < width)
    (hfp : fp.val < width) {npc nfp : layout.Form} {Npc Nfp : Form}
    (hnpc : FormRep width npc Npc) (hnfp : FormRep width nfp Nfp) :
    ∃ f', layout.Flushes.state_derived f pc fp npc nfp = ok f' ∧
      FlushesRep width (n + 1) f' (F.stateDerived pc.val fp.val Npc Nfp) := by
  obtain ⟨e, he, hev⟩ := Bus.SEP_STATE_spec
  obtain ⟨c, hc, hcr⟩ := constant_rep width e
  rw [hev] at hcr
  obtain ⟨cpc, hcpc, hcpcr⟩ := col_spec pc width hpc
  obtain ⟨cfp, hcfp, hcfpr⟩ := col_spec fp width hfp
  obtain ⟨push, hpush, hpushv⟩ := array_vec (Array.make 3#usize [c, npc, nfp] :
    Array layout.Form 3#usize)
  obtain ⟨pull, hpull, hpullv⟩ := array_vec (Array.make 3#usize [c, cpc, cfp] :
    Array layout.Form 3#usize)
  unfold layout.Flushes.state_derived
  rust_steps [he, hc, lift_eq _, hpush, hc, hcpc, hcfp, lift_eq _, hpull]
  exact pair_spec h hn (hpushv ▸ .cons hcr (.cons hnpc (.cons hnfp .nil)))
    (hpullv ▸ .cons hcr (.cons hcpcr (.cons hcfpr .nil)))

/-- **`Flushes::state_step`**: the statement's `Flushes.stateStep`. -/
theorem state_step_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) (pc fp : Std.Usize) (hpc : pc.val < width)
    (hfp : fp.val < width) :
    ∃ f', layout.Flushes.state_step f pc fp = ok f' ∧
      FlushesRep width (n + 1) f' (F.stateStep pc.val fp.val) := by
  obtain ⟨npc, hnpc, hnpcr⟩ := col_pow_spec pc 1#u64 width hpc
  obtain ⟨nfp, hnfp, hnfpr⟩ := col_spec fp width hfp
  unfold layout.Flushes.state_step
  rust_steps [hnpc, hnfp]
  exact state_derived_spec h hn pc fp hpc hfp hnpcr hnfpr

/-- One side of `Flushes::counted`: the prefix, the form given, the suffix. -/
theorem counted_side (pre : Array layout.Form 2#usize) (suffix : Slice layout.Form)
    (x : layout.Form) (hlen : suffix.val.length < 1000) :
    ∃ v, layout.Flushes.counted.closure.Insts.CoreOpsFunctionFnTupleFormVecForm.call
        (pre, suffix) x = ok v ∧ v.val = pre.val ++ [x] ++ suffix.val := by
  have hmax : 2000 ≤ Usize.max := by scalar_tac
  have hpre : pre.val.length = 2 := pre.property
  obtain ⟨side, hside, hsidev⟩ := Library.to_vec layout.Form.Insts.CoreCloneClone clone_spec
    pre.to_slice
  have hsidev' : side.val = pre.val := by simpa using hsidev
  obtain ⟨side1, hside1, hside1v⟩ := Loops.vec_push side x (by
    show side.val.length < _
    rw [hsidev']
    omega)
  obtain ⟨r, hr, hrv⟩ := Library.extend_from_slice layout.Form.Insts.CoreCloneClone clone_spec
    side1 suffix (by
      show side1.val.length + suffix.val.length ≤ _
      rw [hside1v, List.length_append, hsidev', hpre]
      simp only [List.length_cons, List.length_nil]
      omega)
  exact ⟨r, (bind_of_eq (v := pre.to_slice) rfl _).trans ((bind_of_eq hside _).trans
    ((bind_of_eq hside1 _).trans hr)), by rw [hrv, hside1v, hsidev']⟩

/-- **`Flushes::counted`**: the statement's `Flushes.counted`. -/
theorem counted_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) (pre : Array layout.Form 2#usize)
    {Pre : List Form} (hpre : List.Forall₂ (FormRep width) pre.val Pre) {counter : layout.Form}
    {Counter : Form} (hcounter : FormRep width counter Counter) (count : Std.Usize)
    (hcount : count.val < width) (suffix : Slice layout.Form) {Suffix : List Form}
    (hsuffix : List.Forall₂ (FormRep width) suffix.val Suffix) (hlen : suffix.val.length < 1000) :
    ∃ f', layout.Flushes.counted f pre counter count suffix = ok f' ∧
      FlushesRep width (n + 1) f' (F.counted Pre Counter count.val Suffix) := by
  obtain ⟨v, hv, hvv⟩ := counted_side pre suffix counter hlen
  obtain ⟨c, hc, hcr⟩ := col_spec count width hcount
  obtain ⟨v1, hv1, hv1v⟩ := counted_side pre suffix c hlen
  unfold layout.Flushes.counted
  rust_steps [hv, hc, hv1]
  refine pair_spec h hn ?_ ?_
  · rw [hvv]
    exact List.rel_append (List.rel_append hpre (.cons hcounter .nil)) hsuffix
  · rw [hv1v]
    exact List.rel_append (List.rel_append hpre (.cons hcr .nil)) hsuffix

/-- **`Flushes::bytecode`**: the statement's `Flushes.bytecode`. -/
theorem bytecode_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) (pc count opcode : Std.Usize)
    (hpc : pc.val < width) (hcount : count.val < width) (operands : alloc.vec.Vec layout.Form)
    {Operands : List Form} (hoperands : List.Forall₂ (FormRep width) operands.val Operands)
    (hlen : operands.val.length < 900) :
    ∃ f', layout.Flushes.bytecode f pc count opcode operands = ok f' ∧
      FlushesRep width (n + 1) f'
        (F.bytecode pc.val count.val opcode.val Operands) := by
  have hmax : 1000 ≤ Usize.max := by scalar_tac
  obtain ⟨op, hop, hcast⟩ := usize_as_u64 opcode
  obtain ⟨g, hg, hgv⟩ := gpow_spec op
  rw [hcast] at hgv
  obtain ⟨cg, hcg, hcgr⟩ := constant_rep width g
  rw [hgv] at hcgr
  obtain ⟨ret, hret, hretv⟩ := array_vec (Array.make 1#usize [cg] : Array layout.Form 1#usize)
  replace hretv : ret.val = [cg] := hretv
  obtain ⟨ret1, hret1, hret1v⟩ := Library.extend_from_slice layout.Form.Insts.CoreCloneClone
    clone_spec ret operands (by
      show ret.val.length + operands.val.length ≤ _
      rw [hretv]
      simp only [List.length_cons, List.length_nil]
      omega)
  obtain ⟨e1, he1, he1v⟩ := Bus.SEP_BYTECODE_spec
  obtain ⟨f1, hf1, hf1r⟩ := constant_rep width e1
  rw [he1v] at hf1r
  obtain ⟨f2, hf2, hf2r⟩ := col_spec pc width hpc
  obtain ⟨f3, hf3, hf3r⟩ := col_pow_spec count 1#u64 width hcount
  unfold layout.Flushes.bytecode
  rust_steps [hop, hg, hcg, lift_eq _, hret, Library.vec_deref operands, hret1, he1, hf1,
    hf2, hf3, Library.vec_deref ret1]
  refine counted_spec h hn _ (Pre := [Form.const sepBytecode, Form.col pc.val]) ?_ hf3r
    count hcount ret1 ?_ ?_
  · exact .cons hf1r (.cons hf2r .nil)
  · rw [hret1v, hretv]
    exact .cons hcgr hoperands
  · rw [hret1v, hretv]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **`Flushes::memory`**: the statement's `Flushes.memory`. -/
theorem memory_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) {address : layout.Form} {Address : Form}
    (haddress : FormRep width address Address) (count : Std.Usize) (hcount : count.val < width)
    (values : Array layout.Form 3#usize) {Values : List Form}
    (hvalues : List.Forall₂ (FormRep width) values.val Values) :
    ∃ f', layout.Flushes.memory f address count values = ok f' ∧
      FlushesRep width (n + 1) f' (F.memory Address count.val Values) := by
  obtain ⟨e, he, hev⟩ := Bus.SEP_MEM_spec
  obtain ⟨c, hc, hcr⟩ := constant_rep width e
  rw [hev] at hcr
  obtain ⟨f1, hf1, hf1r⟩ := col_pow_spec count 1#u64 width hcount
  unfold layout.Flushes.memory
  rust_steps [he, hc, hf1, (rfl : core.array.Array.as_slice values = ok values.to_slice)]
  refine counted_spec h hn _ (Pre := [Form.const sepMem, Address]) ?_ hf1r count hcount
    values.to_slice (by simpa using hvalues) ?_
  · exact .cons hcr (.cons haddress .nil)
  · simp only [Array.val_to_slice]
    scalar_tac

/-! ## `memory_if_any` -/

/-- The two terms a flag adds to `memoryIfAny`'s counter. -/
def ifAnyTerms (count flag : ℕ) : List Form := [Form.prod flag count 1, Form.prod flag count]

/-- **`memory_if_any`'s loop**: each flag's two products, added in order. -/
theorem memory_if_any_loop_spec {width : ℕ} (flags : Slice Std.Usize) (count : Std.Usize)
    (hcount : count.val < width) (hflags : ∀ x ∈ flags.val, x.val < width) {counter : layout.Form}
    {Counter : Form} (h : FormRep width counter Counter) :
    ∃ c, layout.Flushes.memory_if_any_loop { start := 0#usize, «end» := Slice.len flags } flags
        count counter = ok c ∧
      FormRep width c (((flags.val.map (·.val)).flatMap (ifAnyTerms count.val)).foldl Form.add
        Counter) := by
  unfold layout.Flushes.memory_if_any_loop
  refine Loops.range_loop _ (Slice.len flags)
    (fun i (c : layout.Form) ↦ FormRep width c
      ((((flags.val.map (·.val)).take i).flatMap (ifAnyTerms count.val)).foldl Form.add Counter))
    _ ?_ ?_ 0#usize counter (by scalar_tac) h
  · intro i c hi hinv
    refine ⟨c, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa using hi.ge)] at hinv
  · intro i c hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len flags) hi
    have hi_lt : i.val < flags.val.length := by simpa using hi
    obtain ⟨x, hx, hxv⟩ := Library.slice_index flags i hi_lt
    have hxw : x.val < width := hflags x (List.mem_of_getElem? hxv)
    obtain ⟨f, hf, hfr⟩ := prod_spec x count 1#u64 width hxw hcount
    obtain ⟨c1, hc1, hc1r⟩ := add_rep hinv hfr
    obtain ⟨f1, hf1, hf1r⟩ := prod_spec x count 0#u64 width hxw hcount
    obtain ⟨c2, hc2, hc2r⟩ := add_rep hc1r hf1r
    refine ⟨i', c2, hi', ?_, ?_⟩
    · show layout.Flushes.memory_if_any_loop.body flags count _ c = _
      unfold layout.Flushes.memory_if_any_loop.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq hf _).trans
        ((bind_of_eq hc1 _).trans ((bind_of_eq hf1 _).trans ((bind_of_eq hc2 _).trans rfl)))))
    · have hget : (flags.val.map (·.val))[i.val]? = some x.val := by
        rw [List.getElem?_map, hxv]
        rfl
      rw [hi', List.take_add_one, hget, List.flatMap_append, List.foldl_append]
      exact hc2r

/-- **`Flushes::memory_if_any`**: the statement's `Flushes.memoryIfAny`. -/
theorem memory_if_any_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) (flags : Slice Std.Usize)
    (hflags : ∀ x ∈ flags.val, x.val < width) {address : layout.Form} {Address : Form}
    (haddress : FormRep width address Address) (count : Std.Usize) (hcount : count.val < width)
    (values : Array layout.Form 3#usize) {Values : List Form}
    (hvalues : List.Forall₂ (FormRep width) values.val Values) :
    ∃ f', layout.Flushes.memory_if_any f flags address count values = ok f' ∧
      FlushesRep width (n + 1) f'
        (F.memoryIfAny (flags.val.map (·.val)) Address count.val Values) := by
  obtain ⟨z, hz, hzr⟩ := default_rep width
  obtain ⟨f1, hf1, hf1r⟩ := col_spec count width hcount
  obtain ⟨counter, hcounter, hcounterr⟩ := add_rep hzr hf1r
  obtain ⟨counter1, hcounter1, hcounter1r⟩ :=
    memory_if_any_loop_spec flags count hcount hflags hcounterr
  obtain ⟨e, he, hev⟩ := Bus.SEP_MEM_spec
  obtain ⟨c, hc, hcr⟩ := constant_rep width e
  rw [hev] at hcr
  unfold layout.Flushes.memory_if_any
  rust_steps [hz, hf1, hcounter, Library.slice_len flags, hcounter1, he, hc,
    (rfl : core.array.Array.as_slice values = ok values.to_slice)]
  refine counted_spec h hn _ (Pre := [Form.const sepMem, Address]) ?_ hcounter1r count hcount
    values.to_slice (by simpa using hvalues) ?_
  · exact .cons hcr (.cons haddress .nil)
  · simp only [Array.val_to_slice]
    scalar_tac

/-! ## `memory_cols` -/

/-- `s.get(i)`: the item at `i`, if the slice holds one. -/
theorem slice_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i =
      ok s.val[i.val]? := by
  simp only [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index, Aeneas.Std.bind_ok]
  by_cases h : i.val < s.val.length
  · obtain ⟨x, hx, hxv⟩ := Library.slice_index s i h
    have hxi : s.val[i.val] = x := by simpa [List.getElem?_eq_getElem h] using hxv
    simp [h, hx, hxi]
  · simp [h]

theorem map_or_none {T U F : Type} (inst : core.ops.function.FnOnce F T U) (d : U) (f : F) :
    core.option.Option.map_or inst none d f = ok d := rfl

theorem map_or_some {T U F : Type} (inst : core.ops.function.FnOnce F T U) (t : T) (d : U)
    (f : F) : core.option.Option.map_or inst (some t) d f = inst.call_once f t := rfl

/-- The statement's values of `memoryCols`: the columns, then zeros up to three limbs. -/
def colsValues (columns : List ℕ) : List Form :=
  columns.map (Form.col ·) ++ List.replicate (3 - columns.length) (Form.const 0)

theorem colsValues_getD (columns : List ℕ) (i : ℕ) (hi : i < 3) :
    (colsValues columns).getD i default =
      match columns[i]? with
      | some x => Form.col x
      | none => Form.const 0 := by
  rcases lt_or_ge i columns.length with h | h
  · simp [colsValues, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · have h3 : i - columns.length < 3 - columns.length := by omega
    simp [colsValues, List.getD_eq_getElem?_getD, List.getElem?_append_right, h,
      h3]

/-- **`Flushes::memory_cols`**: the statement's `Flushes.memoryCols`. -/
theorem memory_cols_spec {width n : ℕ} {f : layout.Flushes} {F : Flushes}
    (h : FlushesRep width n f F) (hn : n < 1000) {address : layout.Form} {Address : Form}
    (haddress : FormRep width address Address) (count : Std.Usize) (hcount : count.val < width)
    (columns : Slice Std.Usize) (hcolumns : ∀ x ∈ columns.val, x.val < width)
    (hlen : columns.val.length ≤ 3) :
    ∃ f', layout.Flushes.memory_cols f address count columns = ok f' ∧
      FlushesRep width (n + 1) f'
        (F.memoryCols Address count.val (columns.val.map (·.val))) := by
  obtain ⟨values, hvalues, hvaluesv⟩ := Keccak256Proofs.from_fn_pred 3#usize
    layout.Flushes.memory_cols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm columns
    (fun i r ↦ FormRep width r ((colsValues (columns.val.map (·.val))).getD i default)) (by
      intro i hi
      obtain ⟨e, z, he, hz, hzr⟩ := zero_rep width
      show ∃ r, layout.Flushes.memory_cols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut
        columns i = ok (r, columns) ∧ _
      unfold layout.Flushes.memory_cols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut
      cases hget : columns.val[i.val]? with
      | none =>
        refine ⟨z, (bind_of_eq (slice_get columns i) _).trans ((bind_of_eq he _).trans
          ((bind_of_eq hz _).trans (by
            rw [hget]
            exact (bind_of_eq (map_or_none _ z ()) _).trans rfl))), ?_⟩
        rw [colsValues_getD _ _ hi, List.getElem?_map, hget]
        exact hzr
      | some x =>
        obtain ⟨c, hc, hcr⟩ := col_spec x width (hcolumns x (List.mem_of_getElem? hget))
        refine ⟨c, (bind_of_eq (slice_get columns i) _).trans ((bind_of_eq he _).trans
          ((bind_of_eq hz _).trans (by
            rw [hget]
            exact (bind_of_eq ((map_or_some _ x z ()).trans hc) _).trans rfl))), ?_⟩
        rw [colsValues_getD _ _ hi, List.getElem?_map, hget]
        exact hcr)
  unfold layout.Flushes.memory_cols
  rust_steps [hvalues]
  refine memory_spec h hn haddress count hcount values (Values := colsValues _) ?_
  have hvl : values.val.length = 3 := values.property
  have hcl : (colsValues (columns.val.map (·.val))).length = 3 := by
    simp only [colsValues, List.length_append, List.length_map, List.length_replicate]
    omega
  refine List.forall₂_iff_get.2 ⟨hvl.trans hcl.symm, fun i h1 h2 ↦ ?_⟩
  have := hvaluesv i (by show i < 3; omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1,
    getElem!_pos, h1] using this

end VerifierProofs.Layout
