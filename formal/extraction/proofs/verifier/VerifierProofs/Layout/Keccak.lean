import VerifierProofs.Layout.KeccakLimbs

/-!
# The `KECCAK` table's flushes

`flushes_keccak` gives the statement's `flushesKeccak`: the state step, the bytecode read, the
thirteen cells read, the value slots' four and the thirteen written, from the limbs of
`Layout/KeccakLimbs.lean`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq spec_of_exists)
open Keccak256Proofs.Permutation (exists_of_spec)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep)
open VerifierProofs.Library

/-! ## A cell's limb -/

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A Rust form stands for every statement's form of the same value. -/
theorem rep_congr {f : layout.Form} {A B : Form} (h : FormRep 128 f A)
    (heq : ∀ column, A.evaluate column = B.evaluate column) : FormRep 128 f B := by
  intro evaluations hw
  obtain ⟨e, he, hev⟩ := h evaluations hw
  exact ⟨e, he, hev.trans (heq _)⟩

theorem evaluate_add (A B : Form) (column : ℕ → E) :
    (A.add B).evaluate column = A.evaluate column + B.evaluate column := by
  rw [Form.add, Bus.evaluate_addScaled]
  ring

/-- The statement's `layoutLimb`, over the two layouts' columns with the missing one filled. -/
def limbForm (a b : Option ℕ) (flag : ℕ) : Form :=
  if a = b then
    match a with
    | none => Form.const 0
    | some a => Form.col a
  else
    Form.sum ((match a with
      | some a => [Form.col a, Form.prod flag a]
      | none => []) ++
      (match b with
      | some b => [Form.prod flag b]
      | none => []))

/-- **`layout_limb`** with no missing column. -/
theorem limb_core (a b : Option Std.Usize) (flag : Std.Usize) (hflag : flag.val < 128)
    (ha : ∀ x, a = some x → x.val < 128) (hb : ∀ x, b = some x → x.val < 128) :
    ∃ f, layout.layout_limb a b flag none = ok f ∧
      FormRep 128 f (limbForm (optVal a) (optVal b) flag.val) := by
  have hor : ∀ o : Option Std.Usize, core.option.Option.or o none = ok o := fun o ↦ by
    cases o <;> rfl
  obtain ⟨z, hz, hzr⟩ := default_rep 128
  unfold layout.layout_limb
  refine Library.bind_exists (hor a) (Library.bind_exists (hor b) ?_)
  cases a with
  | none =>
    cases b with
    | none =>
      obtain ⟨e, f, he, hf, hfr⟩ := zero_rep 128
      refine Library.bind_exists (v := true) rfl ?_
      simp only [↓reduceIte]
      exact Library.bind_exists he (Library.bind_exists hf ⟨f, rfl, hfr⟩)
    | some y =>
      obtain ⟨f, hf, hfr⟩ := prod_spec flag y 0#u64 128 hflag (hb y rfl)
      obtain ⟨s, hs, hsr⟩ := add_rep hzr hfr
      refine Library.bind_exists (v := false) rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Library.bind_exists hz (Library.bind_exists (v := z) rfl
        (Library.bind_exists hf ⟨s, hs, hsr⟩))
  | some x =>
    obtain ⟨f1, hf1, hf1r⟩ := col_spec x 128 (ha x rfl)
    obtain ⟨s1, hs1, hs1r⟩ := add_rep hzr hf1r
    obtain ⟨f2, hf2, hf2r⟩ := prod_spec flag x 0#u64 128 hflag (ha x rfl)
    obtain ⟨s2, hs2, hs2r⟩ := add_rep hs1r hf2r
    have hsum1 : (do
        let f ← layout.col x 0#u64
        let sum2 ← layout.Form.Insts.CoreOpsArithAddFormForm.add z f
        let f1 ← layout.prod flag x 0#u64
        layout.Form.Insts.CoreOpsArithAddFormForm.add sum2 f1) = ok s2 :=
      (bind_of_eq hf1 _).trans ((bind_of_eq hs1 _).trans ((bind_of_eq hf2 _).trans hs2))
    cases b with
    | none =>
      refine Library.bind_exists (v := false) rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Library.bind_exists hz (Library.bind_exists hsum1 ⟨s2, rfl, hs2r⟩)
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨e, f, he, hf, hfr⟩ := zero_rep 128
        refine Library.bind_exists (v := true) (by
          show ok (x == x) = _
          simp) ?_
        simp only [↓reduceIte]
        refine Library.bind_exists he (Library.bind_exists hf ⟨f1, hf1, ?_⟩)
        simpa [limbForm, optVal] using hf1r
      · obtain ⟨f3, hf3, hf3r⟩ := prod_spec flag y 0#u64 128 hflag (hb y rfl)
        obtain ⟨s3, hs3, hs3r⟩ := add_rep hs2r hf3r
        have hv : x.val ≠ y.val := fun h ↦ hxy ((UScalar.eq_equiv x y).2 h)
        refine Library.bind_exists (v := false) (by
          show ok (x == y) = _
          simp [hxy]) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Library.bind_exists hz (Library.bind_exists hsum1
          (Library.bind_exists hf3 ⟨s3, hs3, ?_⟩))
        have hform : limbForm (optVal (some x)) (optVal (some y)) flag.val =
            Form.sum [Form.col x.val, Form.prod flag.val x.val, Form.prod flag.val y.val] := by
          simp [limbForm, optVal, hv]
        rw [hform]
        exact hs3r

/-- **`layout_limb`**: the statement's `layoutLimb`. -/
theorem layout_limb_spec (even odd missing : Option Std.Usize) (flag : Std.Usize)
    (hflag : flag.val < 128) (heven : ∀ x, even = some x → x.val < 128)
    (hodd : ∀ x, odd = some x → x.val < 128) (hmissing : ∀ x, missing = some x → x.val < 128) :
    ∃ f, layout.layout_limb even odd flag missing = ok f ∧
      FormRep 128 f (layoutLimb (optVal even) (optVal odd) flag.val (optVal missing)) := by
  have hfill : layout.layout_limb even odd flag missing =
      layout.layout_limb (even.orElse fun _ ↦ missing) (odd.orElse fun _ ↦ missing) flag none := by
    unfold layout.layout_limb
    cases even <;> cases odd <;> cases missing <;> rfl
  have hval : ∀ o : Option Std.Usize, optVal (o.orElse fun _ ↦ missing) =
      (optVal o).orElse fun _ ↦ optVal missing := fun o ↦ by cases o <;> rfl
  obtain ⟨f, hf, hfr⟩ := limb_core (even.orElse fun _ ↦ missing) (odd.orElse fun _ ↦ missing)
    flag hflag
    (fun x hx ↦ by
      cases even with
      | none => exact hmissing x hx
      | some y => exact heven x hx)
    (fun x hx ↦ by
      cases odd with
      | none => exact hmissing x hx
      | some y => exact hodd x hx)
  rw [hval, hval] at hfr
  exact ⟨f, hfill.trans hf, hfr⟩

/-- A lane of the input, as a local column. -/
theorem lane_in_spec (e : Option Std.Usize) (he : ∀ x, e = some x → x.val ≤ 25) :
    ∃ o, layout.flushes_keccak.closure_6.closure.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsize.call
        () e = ok o ∧ optVal o = (optVal e).map (16 + ·) := by
  unfold layout.flushes_keccak.closure_6.closure.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsize.call
  cases e with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    obtain ⟨r, hr, hrv⟩ := Multilinear.usize_add 16#usize x (by
      have := he x rfl
      scalar_tac)
    have h1 : layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnTupleUsizeUsize.call () x =
        ok r := by
      unfold layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
      rw [KECCAK_IN_eq]
      exact hr
    have h2 : layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
        () x = ok (r, ()) := by
      unfold layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
      exact (bind_of_eq h1 _).trans rfl
    have h3 : layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
        () x = ok r := by
      unfold layout.flushes_keccak.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
      exact (bind_of_eq h2 _).trans rfl
    exact ⟨some r, (bind_of_eq h3 _).trans rfl, congrArg some hrv⟩

/-- A lane of the output, as a local column. -/
theorem lane_out_spec (e : Option Std.Usize) (he : ∀ x, e = some x → x.val ≤ 25) :
    ∃ o, layout.flushes_keccak.closure_10.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsize.call
        () e = ok o ∧ optVal o = (optVal e).map (41 + ·) := by
  unfold layout.flushes_keccak.closure_10.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsize.call
  cases e with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    obtain ⟨r, hr, hrv⟩ := Multilinear.usize_add 41#usize x (by
      have := he x rfl
      scalar_tac)
    have h1 : layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnTupleUsizeUsize.call () x =
        ok r := by
      unfold layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
      exact (bind_of_eq KECCAK_OUT_eq _).trans hr
    have h2 : layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
        () x = ok (r, ()) := by
      unfold layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
      exact (bind_of_eq h1 _).trans rfl
    have h3 : layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
        () x = ok r := by
      unfold layout.flushes_keccak.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
      exact (bind_of_eq h2 _).trans rfl
    exact ⟨some r, (bind_of_eq h3 _).trans rfl, congrArg some hrv⟩

theorem optVal_lt {o : Option Std.Usize} {base : ℕ} {e : Option Std.Usize}
    (ho : optVal o = (optVal e).map (base + ·)) (hbase : base ≤ 100)
    (he : ∀ x, e = some x → x.val ≤ 25) : ∀ x, o = some x → x.val < 128 := by
  intro x hx
  subst hx
  cases e with
  | none => cases ho
  | some y =>
    have h : x.val = base + y.val := Option.some_inj.mp ho
    have := he y rfl
    omega

theorem limbTerms_lt : ∀ cell < 13, ∀ high : Bool, ∀ t ∈ keccakLimbTerms cell high, t < 128 := by
  decide +kernel

/-- The statement's limb of a cell read: its lanes, and under `val` the value's column. -/
def inLimb (even odd : Option ℕ) (cell : ℕ) (high : Bool) : Form :=
  Form.sum (layoutLimb (even.map (16 + ·)) (odd.map (16 + ·)) 76 (some 14) ::
    (keccakLimbTerms cell high).toList.map (Form.prod 80 ·))

/-- **The limb of a cell read.** -/
theorem in_limb_spec (cell : Std.Usize) (hcell : cell.val < 13) (e o : Option Std.Usize)
    (he : ∀ x, e = some x → x.val ≤ 25) (ho : ∀ x, o = some x → x.val ≤ 25) (high : Bool) :
    ∃ f, layout.flushes_keccak.closure_6.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsizeBoolForm.call
        ((), cell, 80#usize, 76#usize, 14#usize) (e, o, high) = ok f ∧
      FormRep 128 f (inLimb (optVal e) (optVal o) cell.val high) := by
  obtain ⟨o1, ho1, ho1v⟩ := limb_terms_spec cell high hcell
  obtain ⟨z, hz, hzr⟩ := default_rep 128
  obtain ⟨o2, ho2, ho2v⟩ := lane_in_spec e he
  obtain ⟨o3, ho3, ho3v⟩ := lane_in_spec o ho
  obtain ⟨f, hf, hfr⟩ := layout_limb_spec o2 o3 (some 14#usize) 76#usize (by decide)
    (optVal_lt ho2v (by omega) he) (optVal_lt ho3v (by omega) ho) (fun x hx ↦ by
      obtain rfl := Option.some_inj.mp hx
      decide)
  rw [ho2v, ho3v] at hfr
  replace hfr : FormRep 128 f (layoutLimb ((optVal e).map (16 + ·)) ((optVal o).map (16 + ·)) 76
      (some 14)) := hfr
  unfold layout.flushes_keccak.closure_6.Insts.CoreOpsFunctionFnTupleOptionUsizeOptionUsizeBoolForm.call
  refine Library.bind_exists ho1 ?_
  cases o1 with
  | none =>
    obtain ⟨r, hr, hrr⟩ := add_rep hfr hzr
    have hnone : keccakLimbTerms cell.val high = none := ho1v.symm
    refine Library.bind_exists (v := none) rfl (Library.bind_exists hz
      (Library.bind_exists ho2 (Library.bind_exists ho3 (Library.bind_exists hf ⟨r, hr, ?_⟩))))
    refine rep_congr hrr fun column ↦ ?_
    rw [inLimb, hnone]
    show _ = (Form.add {} _).evaluate column
    rw [evaluate_add, evaluate_add, Bus.evaluate_empty]
    ring
  | some t =>
    have hsome : keccakLimbTerms cell.val high = some t.val := ho1v.symm
    obtain ⟨term, hterm, htermr⟩ := prod_spec 80#usize t 0#u64 128 (by decide)
      (limbTerms_lt cell.val hcell high t.val (by rw [hsome]; rfl))
    replace htermr : FormRep 128 term (Form.prod 80 t.val) := htermr
    obtain ⟨s1, hs1, hs1r⟩ := add_rep hzr htermr
    obtain ⟨r, hr, hrr⟩ := add_rep hfr hs1r
    refine Library.bind_exists (v := some term) ((bind_of_eq (v := term) hterm _).trans rfl)
      (Library.bind_exists hz (Library.bind_exists hs1 (Library.bind_exists ho2
      (Library.bind_exists ho3 (Library.bind_exists hf ⟨r, hr, ?_⟩)))))
    refine rep_congr hrr fun column ↦ ?_
    rw [inLimb, hsome]
    show _ = (Form.add (Form.add {} _) _).evaluate column
    rw [evaluate_add, evaluate_add, evaluate_add, evaluate_add, Bus.evaluate_empty]
    ring

/-! ## The cells read -/

/-- The statement's address of a cell read: the four addressed ones, the tail run, `b8`, the
cap run. -/
def addressForm (cell : ℕ) : Form :=
  if cell < 4 then Form.prod 1 ([4, 5, 6, 7].getD cell 0)
  else if cell < 8 then Form.prod 1 8 (cell - 4)
  else if cell = 8 then Form.prod 1 9
  else Form.prod 1 10 (cell - 9)

theorem MESSAGE_COLS_eq : layout.KECCAK_MESSAGE_COLS =
    Array.make 4#usize [4#usize, 5#usize, 6#usize, 7#usize] := by
  unfold layout.KECCAK_MESSAGE_COLS
  rfl

/-- **The address of a cell read.** -/
theorem address_spec (cell : Std.Usize) (hcell : cell.val < 13) :
    ∃ f, layout.flushes_keccak.closure_5.Insts.CoreOpsFunctionFnTupleUsizeForm.call
        (1#usize, layout.KECCAK_MESSAGE_COLS, 8#usize, 9#usize, 10#usize) cell = ok f ∧
      FormRep 128 f (addressForm cell.val) := by
  unfold layout.flushes_keccak.closure_5.Insts.CoreOpsFunctionFnTupleUsizeForm.call addressForm
  have h0 : 0#usize ≤ cell := by scalar_tac
  by_cases h4 : cell < 4#usize
  · have h4' : cell.val < 4 := by scalar_tac
    obtain ⟨x, hx, hxv⟩ := Layout.array_index layout.KECCAK_MESSAGE_COLS cell (by
      rw [MESSAGE_COLS_eq]
      exact h4')
    have hcols : ∀ i < 4, ∀ y, (Array.make 4#usize [4#usize, 5#usize, 6#usize, 7#usize] :
        Array Std.Usize 4#usize).val[i]? = some y → y.val = [4, 5, 6, 7].getD i 0 ∧ y.val < 128 := by
      intro i hi y hy
      interval_cases i <;> obtain rfl := Option.some_inj.mp hy <;> exact ⟨rfl, by decide⟩
    rw [MESSAGE_COLS_eq] at hxv
    obtain ⟨hxval, hxw⟩ := hcols cell.val h4' x hxv
    obtain ⟨f, hf, hfr⟩ := prod_spec 1#usize x 0#u64 128 (by decide) hxw
    simp only [h0, h4, h4', ↓reduceIte]
    refine ⟨f, (bind_of_eq hx _).trans hf, ?_⟩
    rw [← hxval]
    exact hfr
  · have h4' : ¬ cell.val < 4 := by scalar_tac
    have h4le : 4#usize ≤ cell := by scalar_tac
    by_cases h8 : cell < 8#usize
    · have h8' : cell.val < 8 := by scalar_tac
      obtain ⟨i4, hi4, hi4v⟩ := usize_as_u64 cell
      obtain ⟨i5, hi5, hi5v⟩ := exists_of_spec
        (show (i4 - 4#u64) ⦃ r => r.val = i4.val - 4 ⦄ by step*)
      obtain ⟨f, hf, hfr⟩ := prod_spec 1#usize 8#usize i5 128 (by decide) (by decide)
      simp only [h0, h4, h4', h4le, h8, h8', ↓reduceIte]
      refine ⟨f, (bind_of_eq hi4 _).trans ((bind_of_eq hi5 _).trans hf), ?_⟩
      rw [show cell.val - 4 = i5.val by omega]
      exact hfr
    · have h8' : ¬ cell.val < 8 := by scalar_tac
      simp only [h0, h4, h4', h4le, h8, h8', ↓reduceIte]
      split
      · next h =>
        obtain ⟨f, hf, hfr⟩ := prod_spec 1#usize 9#usize 0#u64 128 (by decide) (by decide)
        simp only [h, ↓reduceIte]
        exact ⟨f, hf, hfr⟩
      · next h =>
        have hR : layout.KECCAK_READS = 9#usize := by unfold layout.KECCAK_READS; rfl
        obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_sub cell 9#usize (by scalar_tac)
        obtain ⟨i5, hi5, hi5v⟩ := usize_as_u64 i4
        obtain ⟨f, hf, hfr⟩ := prod_spec 1#usize 10#usize i5 128 (by decide) (by decide)
        have h9 : ¬ cell.val = 8 := fun h' ↦ h h'
        simp only [h9, ↓reduceIte, hR]
        refine ⟨f, (bind_of_eq hi4 _).trans ((bind_of_eq hi5 _).trans hf), ?_⟩
        rw [show cell.val - 9 = i5.val by rw [hi5v, hi4v]; rfl]
        exact hfr

theorem lanes_le : ∀ c < 13, ∀ odd : Bool,
    (∀ x ∈ (cellLanes odd c).1, x ≤ 25) ∧ ∀ x ∈ (cellLanes odd c).2, x ≤ 25 := by
  decide +kernel

theorem optVal_le {o : Option Std.Usize} {L : Option ℕ} (h : optVal o = L)
    (hL : ∀ x ∈ L, x ≤ 25) : ∀ x, o = some x → x.val ≤ 25 := by
  intro x hx
  subst hx
  exact hL _ (by rw [← h]; rfl)

/-- **A loop that adds a flush per index**: the statement's fold over the indices. -/
theorem flush_loop
    (body : core.ops.range.Range Std.Usize × layout.Flushes →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × layout.Flushes) layout.Flushes))
    (e : Std.Usize) (step : Flushes → ℕ → Flushes)
    (hdone : ∀ (i : Std.Usize) fl, e.val ≤ i.val →
      body ({ start := i, «end» := e }, fl) = ok (.done fl))
    (hbody : ∀ (i : Std.Usize) fl m F', i.val < e.val → m < 900 → FlushesRep 128 m fl F' →
      ∃ (i' : Std.Usize) (fl' : layout.Flushes), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, fl) = ok (.cont ({ start := i', «end» := e }, fl')) ∧
        FlushesRep 128 (m + 1) fl' (step F' i.val))
    {n : ℕ} {f : layout.Flushes} {F : Flushes} (h : FlushesRep 128 n f F)
    (hn : n + e.val < 900) :
    ∃ r, loop body ({ start := 0#usize, «end» := e }, f) = ok r ∧
      FlushesRep 128 (n + e.val) r ((List.range e.val).foldl step F) := by
  refine Loops.range_loop body e
    (fun i fl ↦ FlushesRep 128 (n + i) fl ((List.range i).foldl step F))
    _ ?_ ?_ 0#usize f (by scalar_tac) h
  · intro i fl hi hinv
    exact ⟨fl, hdone i fl (by omega), by rwa [hi] at hinv⟩
  · intro i fl hi hinv
    obtain ⟨i', fl', hi', hb, hr⟩ := hbody i fl _ _ hi (by omega) hinv
    refine ⟨i', fl', hi', hb, ?_⟩
    rw [hi', List.range_succ, List.foldl_append]
    exact hr

/-- The statement's flush of a cell read. -/
def readStep (f : Flushes) (cell : ℕ) : Flushes :=
  f.memory (addressForm cell) (97 + cell)
    [inLimb (cellLanes false cell).1 (cellLanes true cell).1 cell false,
      inLimb (cellLanes false cell).2 (cellLanes true cell).2 cell true, Form.const 0]

/-- **The thirteen cells read.** -/
theorem read_loop_spec (even odd : Array (Option Std.Usize × Option Std.Usize) 13#usize)
    (heven : ∀ c < 13, (optVal even.val[c]!.1, optVal even.val[c]!.2) = cellLanes false c)
    (hodd : ∀ c < 13, (optVal odd.val[c]!.1, optVal odd.val[c]!.2) = cellLanes true c)
    {n : ℕ} {f : layout.Flushes} {F : Flushes} (h : FlushesRep 128 n f F) (hn : n + 13 < 900) :
    ∃ r, layout.flushes_keccak_loop0 { start := 0#usize, «end» := 13#usize } 1#usize 14#usize
        layout.KECCAK_MESSAGE_COLS 8#usize 9#usize 10#usize 76#usize 80#usize f even odd = ok r ∧
      FlushesRep 128 (n + 13) r ((List.range 13).foldl readStep F) := by
  unfold layout.flushes_keccak_loop0
  refine flush_loop _ 13#usize readStep ?_ ?_ h hn
  · intro i fl hi
    show layout.flushes_keccak_loop0.body _ _ _ _ _ _ _ _ _ _ _ fl = _
    unfold layout.flushes_keccak_loop0.body
    exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi) _).trans rfl
  · intro cell fl m F' hcell hm hfl
    replace hcell : cell.val < 13 := hcell
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt cell 13#usize hcell
    obtain ⟨⟨o1, o2⟩, hev, hevv⟩ := Layout.array_index even cell (by
      rw [even.property]
      exact hcell)
    obtain ⟨⟨o3, o4⟩, hod, hodv⟩ := Layout.array_index odd cell (by
      rw [odd.property]
      exact hcell)
    have he := heven cell.val hcell
    have ho := hodd cell.val hcell
    rw [show even.val[cell.val]! = (o1, o2) by
      rw [List.getElem!_eq_getElem?_getD, hevv]
      rfl] at he
    rw [show odd.val[cell.val]! = (o3, o4) by
      rw [List.getElem!_eq_getElem?_getD, hodv]
      rfl] at ho
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨ho1, ho2⟩ := Prod.mk.inj ho
    replace he1 : optVal o1 = (cellLanes false cell.val).1 := he1
    replace he2 : optVal o2 = (cellLanes false cell.val).2 := he2
    replace ho1 : optVal o3 = (cellLanes true cell.val).1 := ho1
    replace ho2 : optVal o4 = (cellLanes true cell.val).2 := ho2
    have hle := lanes_le cell.val hcell false
    have hlo := lanes_le cell.val hcell true
    obtain ⟨f, hf, hfr⟩ := in_limb_spec cell hcell o1 o3 (optVal_le he1 hle.1)
      (optVal_le ho1 hlo.1) false
    obtain ⟨f1, hf1, hf1r⟩ := in_limb_spec cell hcell o2 o4 (optVal_le he2 hle.2)
      (optVal_le ho2 hlo.2) true
    rw [he1, ho1] at hfr
    rw [he2, ho2] at hf1r
    obtain ⟨e, f2, he, hf2, hf2r⟩ := zero_rep 128
    obtain ⟨f3, hf3, hf3r⟩ := address_spec cell hcell
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add 97#usize cell (by scalar_tac)
    have hvals : List.Forall₂ (FormRep 128)
        (Array.make 3#usize [f, f1, f2] : Array layout.Form 3#usize).val [_, _, _] :=
      .cons hfr (.cons hf1r (.cons hf2r .nil))
    obtain ⟨fl1, hfl1, hfl1r⟩ := memory_spec hfl (by omega) hf3r i1 (by
        rw [hi1v]
        show 97 + cell.val < 128
        omega) _ hvals
    refine ⟨i', fl1, hi', ?_, ?_⟩
    · show layout.flushes_keccak_loop0.body _ _ _ _ _ _ _ _ _ _ _ fl = _
      unfold layout.flushes_keccak_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hev _).trans ((bind_of_eq hod _).trans
        ((bind_of_eq hf _).trans ((bind_of_eq hf1 _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hf2 _).trans ((bind_of_eq hf3 _).trans ((bind_of_eq KECCAK_CNT_eq _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq hfl1 _).trans rfl))))))))))
    · rw [show i1.val = 97 + cell.val from hi1v] at hfl1r
      exact hfl1r

/-! ## The value slots -/

/-- The bytes a value slot's cell `k` holds in its limb `j`: from `slotFrom`, up to `slotTo`. -/
def slotFrom (k j : ℕ) : ℕ := 40 + 18 * (k / 2) + 16 * (k % 2) + 8 * j

/-- The end of a limb's bytes: eight on, or the end of the value. -/
def colTo (start stop : ℕ) : ℕ := if start + 8 < stop then start + 8 else stop

def slotTo (k j : ℕ) : ℕ := colTo (slotFrom k j) (58 + 18 * (k / 2))

/-- A run of bytes `value_column` has a column for: empty, a lane, or one of the value's runs. -/
def RunOk (start stop : ℕ) : Prop :=
  start < stop → ¬ (start % 8 = 0 ∧ stop = start + 8) → (start, stop) ∈ KeccakGkr.valueRuns

instance (start stop : ℕ) : Decidable (RunOk start stop) := by
  unfold RunOk
  infer_instance

/-- A slot cell's row of the table: the columns of its limbs are the statement's
`keccakSlotLimbs`. -/
def SlotRow (k : ℕ) : Prop :=
  RunOk (slotFrom k 0) (slotTo k 0) ∧ RunOk (slotFrom k 1) (slotTo k 1) ∧
  (valueCol (slotFrom k 0) (slotTo k 0)).isSome = true ∧
  (valueCol (slotFrom k 0) (slotTo k 0)).getD 0 < 128 ∧
  ((valueCol (slotFrom k 0) (slotTo k 0)).getD 0, valueCol (slotFrom k 1) (slotTo k 1)) =
    keccakSlotLimbs k ∧
  (valueCol (slotFrom k 1) (slotTo k 1)).getD 0 < 128

instance (k : ℕ) : Decidable (SlotRow k) := by
  unfold SlotRow
  infer_instance

/-- Every slot cell's row holds. -/
theorem slot_table : ∀ k < 4, SlotRow k := by
  decide +kernel

/-- The column of a limb of a slot's cell. -/
theorem slot_col_spec (start stop j : Std.Usize) (hstart : start.val ≤ 100)
    (hstop : stop.val ≤ 100) (hj : j.val ≤ 1)
    (hr : start.val + 8 * j.val < colTo (start.val + 8 * j.val) stop.val →
      ¬ ((start.val + 8 * j.val) % 8 = 0 ∧
        colTo (start.val + 8 * j.val) stop.val = start.val + 8 * j.val + 8) →
      (start.val + 8 * j.val, colTo (start.val + 8 * j.val) stop.val) ∈ KeccakGkr.valueRuns) :
    ∃ o, layout.keccak_slot_limbs.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call
        (start, stop) j = ok o ∧
      optVal o = valueCol (start.val + 8 * j.val) (colTo (start.val + 8 * j.val) stop.val) := by
  obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_mul 8#usize j (by scalar_tac)
  obtain ⟨fr, hfr, hfrv⟩ := Multilinear.usize_add start i2 (by scalar_tac)
  replace hfrv : fr.val = start.val + 8 * j.val := by rw [hfrv, hi2v]; rfl
  obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_add fr 8#usize (by scalar_tac)
  replace hi3v : i3.val = fr.val + 8 := hi3v
  rw [← hfrv] at hr ⊢
  unfold layout.keccak_slot_limbs.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call
  by_cases h : i3 < stop
  · have h' : fr.val + 8 < stop.val := by scalar_tac
    have hto : colTo fr.val stop.val = i3.val := by
      simp only [colTo, h', ↓reduceIte]
      exact hi3v.symm
    rw [hto] at hr ⊢
    obtain ⟨o, ho, hov⟩ := exists_of_spec (value_column_spec fr i3 ⟨by omega, by omega⟩ hr)
    refine ⟨o, (bind_of_eq hi2 _).trans ((bind_of_eq hfr _).trans ((bind_of_eq hi3 _).trans ?_)),
      hov⟩
    simp only [h, ↓reduceIte]
    exact ho
  · have h' : ¬ fr.val + 8 < stop.val := by scalar_tac
    have hto : colTo fr.val stop.val = stop.val := by
      simp only [colTo, h', ↓reduceIte]
    rw [hto] at hr ⊢
    obtain ⟨o, ho, hov⟩ := exists_of_spec (value_column_spec fr stop ⟨by omega, by omega⟩ hr)
    refine ⟨o, (bind_of_eq hi2 _).trans ((bind_of_eq hfr _).trans ((bind_of_eq hi3 _).trans ?_)),
      hov⟩
    simp only [h, ↓reduceIte]
    exact ho

/-- **`keccak_slot_limbs`**: the statement's `keccakSlotLimbs`. -/
theorem slot_limbs_spec (k : Std.Usize) (hk : k.val < 4) :
    ∃ (a : Array (Option Std.Usize) 2#usize) (lo : Std.Usize) (hi : Option Std.Usize),
      layout.keccak_slot_limbs k = ok a ∧ a.val = [some lo, hi] ∧
      (lo.val, optVal hi) = keccakSlotLimbs k.val ∧ lo.val < 128 ∧
      ∀ x, hi = some x → x.val < 128 := by
  obtain ⟨hrun0, hrun1, hsome, hlo', hpair, hhi⟩ := slot_table k.val hk
  obtain ⟨i, hi, hiv⟩ := exists_of_spec (show (k / 2#usize) ⦃ i => i.val = k.val / 2 ⦄ by step*)
  obtain ⟨i1, hi1, hi1v⟩ := Layout.array_index
    (Array.make 2#usize [40#usize, 58#usize] : Array Std.Usize 2#usize) i (by
      show i.val < 2
      omega)
  have hi1val : i1.val = 40 + 18 * (k.val / 2) := by
    have hcases : ∀ n < 2, ∀ y, ([40#usize, 58#usize] : List Std.Usize)[n]? = some y →
        y.val = 40 + 18 * n := by
      intro n hn y hy
      interval_cases n <;> obtain rfl := Option.some_inj.mp hy <;> rfl
    rw [← hiv]
    exact hcases i.val (by omega) i1 hi1v
  obtain ⟨i2, hi2, hi2v⟩ := exists_of_spec
    (show (k % 2#usize) ⦃ r => r.val = k.val % 2 ⦄ by step*)
  obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_mul 16#usize i2 (by scalar_tac)
  obtain ⟨start, hstart, hstartv⟩ := Multilinear.usize_add i1 i3 (by scalar_tac)
  obtain ⟨stop, hstop, hstopv⟩ := exists_of_spec
    (show (i1 + keccak.VALUE_BYTES) ⦃ r => r.val = i1.val + 18 ⦄ by
      unfold keccak.VALUE_BYTES
      step*)
  have hstartval : start.val = 40 + 18 * (k.val / 2) + 16 * (k.val % 2) := by
    rw [hstartv, hi1val, hi3v, hi2v]
    rfl
  have hstopval : stop.val = 58 + 18 * (k.val / 2) := by omega
  have hfrom : ∀ j, start.val + 8 * j = slotFrom k.val j := fun j ↦ by rw [hstartval]; rfl
  have hto : ∀ j, colTo (start.val + 8 * j) stop.val = slotTo k.val j := fun j ↦ by
    rw [hfrom, hstopval]
    rfl
  obtain ⟨o, ho, hov⟩ := slot_col_spec start stop 0#usize (by omega) (by omega) (by decide) (by
    rw [show (0#usize : Std.Usize).val = 0 from rfl, hto, hfrom]
    exact hrun0)
  obtain ⟨o1, ho1, ho1v⟩ := slot_col_spec start stop 1#usize (by omega) (by omega) (by decide) (by
    rw [show (1#usize : Std.Usize).val = 1 from rfl, hto, hfrom]
    exact hrun1)
  rw [show (0#usize : Std.Usize).val = 0 from rfl, hto, hfrom] at hov
  rw [show (1#usize : Std.Usize).val = 1 from rfl, hto, hfrom] at ho1v
  cases o with
  | none =>
    rw [← hov] at hsome
    cases hsome
  | some lo =>
    rw [← hov] at hlo' hpair
    rw [← ho1v] at hpair hhi
    refine ⟨Array.make 2#usize [some lo, o1], lo, o1, ?_, rfl, ?_, hlo', ?_⟩
    · unfold layout.keccak_slot_limbs
      exact (bind_of_eq VALUE_AT_eq _).trans ((bind_of_eq hi _).trans ((bind_of_eq hi1 _).trans
        ((bind_of_eq hi2 _).trans ((bind_of_eq hi3 _).trans ((bind_of_eq hstart _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq hstop _).trans ((bind_of_eq ho _).trans
        ((bind_of_eq ho1 _).trans rfl)))))))))
    · exact hpair
    · intro x hx
      subst hx
      exact hhi

theorem VALUE_COLS_eq : layout.KECCAK_VALUE_COLS = Array.make 2#usize [12#usize, 13#usize] := by
  unfold layout.KECCAK_VALUE_COLS
  rfl

/-- The statement's flush of a value slot's cell. -/
def slotStep (f : Flushes) (k : ℕ) : Flushes :=
  f.memory (Form.prod 1 ([12, 13].getD (k / 2) 0) (k % 2)) (97 + 13 + k)
    [Form.prod 80 (keccakSlotLimbs k).1,
      match (keccakSlotLimbs k).2 with
      | some hi => Form.prod 80 hi
      | none => Form.const 0, Form.const 0]

/-- **The value slots' four cells.** -/
theorem slot_loop_spec {n : ℕ} {f : layout.Flushes} {F : Flushes} (h : FlushesRep 128 n f F)
    (hn : n + 4 < 900) :
    ∃ r, layout.flushes_keccak_loop1 13#usize { start := 0#usize, «end» := 4#usize } 1#usize
        layout.KECCAK_VALUE_COLS 80#usize f = ok r ∧
      FlushesRep 128 (n + 4) r ((List.range 4).foldl slotStep F) := by
  unfold layout.flushes_keccak_loop1
  refine flush_loop _ 4#usize slotStep ?_ ?_ h hn
  · intro i fl hi
    show layout.flushes_keccak_loop1.body _ _ _ _ _ fl = _
    unfold layout.flushes_keccak_loop1.body
    exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi) _).trans rfl
  · intro k fl m F' hk hm hfl
    replace hk : k.val < 4 := hk
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt k 4#usize hk
    obtain ⟨a, lo, hi, ha, hav, hpair, hlow, hhiw⟩ := slot_limbs_spec k hk
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpair
    obtain ⟨e, z, he, hz, hzr⟩ := zero_rep 128
    obtain ⟨plo, hplo, hplor⟩ := prod_spec 80#usize lo 0#u64 128 (by decide) hlow
    obtain ⟨phi, hphi, hphir⟩ : ∃ phi, core.option.Option.map_or
        layout.flushes_keccak.closure_8.Insts.CoreOpsFunctionFnOnceTupleUsizeForm hi z 80#usize =
          ok phi ∧
        FormRep 128 phi (match optVal hi with
          | some hi => Form.prod 80 hi
          | none => Form.const 0) := by
      cases hi with
      | none => exact ⟨z, rfl, hzr⟩
      | some x => exact prod_spec 80#usize x 0#u64 128 (by decide) (hhiw x rfl)
    obtain ⟨i1, hi1, hi1v⟩ := exists_of_spec
      (show (k / 2#usize) ⦃ i => i.val = k.val / 2 ⦄ by step*)
    obtain ⟨i2, hi2, hi2v⟩ := Layout.array_index layout.KECCAK_VALUE_COLS i1 (by
      rw [VALUE_COLS_eq]
      show i1.val < 2
      omega)
    have hcases : ∀ n < 2, ∀ y, ([12#usize, 13#usize] : List Std.Usize)[n]? = some y →
        y.val = [12, 13].getD n 0 ∧ y.val < 128 := by
      intro n hn y hy
      interval_cases n <;> obtain rfl := Option.some_inj.mp hy <;> exact ⟨rfl, by decide⟩
    rw [VALUE_COLS_eq] at hi2v
    obtain ⟨hi2val, hi2w⟩ := hcases i1.val (by omega) i2 hi2v
    obtain ⟨i3, hi3, hi3v⟩ := exists_of_spec
      (show (k % 2#usize) ⦃ r => r.val = k.val % 2 ⦄ by step*)
    obtain ⟨i4, hi4, hi4v⟩ := usize_as_u64 i3
    obtain ⟨address, haddress, haddressr⟩ := prod_spec 1#usize i2 i4 128 (by decide) hi2w
    have hi6 : 97#usize + 13#usize = ok 110#usize := KeccakGkr.usize_ok_of_val _ (by step*)
    obtain ⟨i7, hi7, hi7v⟩ := Multilinear.usize_add 110#usize k (by scalar_tac)
    have hvals : List.Forall₂ (FormRep 128)
        (Array.make 3#usize [plo, phi, z] : Array layout.Form 3#usize).val [_, _, _] :=
      .cons hplor (.cons hphir (.cons hzr .nil))
    obtain ⟨fl1, hfl1, hfl1r⟩ := memory_spec hfl (by omega) haddressr i7 (by
        rw [hi7v]
        show 110 + k.val < 128
        omega) _ hvals
    refine ⟨i', fl1, hi', ?_, ?_⟩
    · show layout.flushes_keccak_loop1.body _ _ _ _ _ fl = _
      unfold layout.flushes_keccak_loop1.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq ha _).trans
        ((bind_of_eq (cols_at a 0#usize (some lo) (by rw [hav]; rfl)) _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hz _).trans
        ((bind_of_eq (v := plo) hplo _).trans
        ((bind_of_eq (cols_at a 1#usize hi (by rw [hav]; rfl)) _).trans ((bind_of_eq hz _).trans
        ((bind_of_eq hphi _).trans ((bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans
        ((bind_of_eq hi3 _).trans ((bind_of_eq hi4 _).trans ((bind_of_eq haddress _).trans
        ((bind_of_eq KECCAK_CNT_eq _).trans ((bind_of_eq hi6 _).trans ((bind_of_eq hi7 _).trans
        ((bind_of_eq hz _).trans ((bind_of_eq hfl1 _).trans rfl))))))))))))))))))
    · rw [hi2val, hi1v, hi4v, hi3v, show i7.val = 97 + 13 + k.val from hi7v, hp1, hp2] at hfl1r
      exact hfl1r

/-! ## The cells written -/

/-- The statement's limb of a cell written: its lanes of the output. -/
def outLimb (even odd : Option ℕ) : Form :=
  layoutLimb (even.map (41 + ·)) (odd.map (41 + ·)) 77 none

/-- The flags of the placed writes. -/
def placeFlags : List ℕ := (List.range 8).map fun j ↦ 76 + (5 + j)

/-- The statement's flush of a cell written. -/
def writeStep (f : Flushes) (cell : ℕ) : Flushes :=
  if cell = 0 then
    f.memory (Form.prod 1 11 cell) (114 + cell)
      [placedForm placeFlags 0 (outLimb (cellLanes false cell).1 (cellLanes true cell).1),
        placedForm placeFlags 1 (outLimb (cellLanes false cell).2 (cellLanes true cell).2),
        Form.const 0]
  else if cell = 1 then
    f.memoryIfAny [78, 79] (Form.prod 1 11 cell) (114 + cell)
      [placedForm placeFlags 2 (outLimb (cellLanes false cell).1 (cellLanes true cell).1),
        placedForm placeFlags 3 (outLimb (cellLanes false cell).2 (cellLanes true cell).2),
        Form.const 0]
  else
    f.memoryIfAny [79] (Form.prod 1 11 cell) (114 + cell)
      [outLimb (cellLanes false cell).1 (cellLanes true cell).1,
        outLimb (cellLanes false cell).2 (cellLanes true cell).2, Form.const 0]

/-- **The thirteen cells written.** -/
theorem write_loop_spec (even odd : Array (Option Std.Usize × Option Std.Usize) 13#usize)
    (heven : ∀ c < 13, (optVal even.val[c]!.1, optVal even.val[c]!.2) = cellLanes false c)
    (hodd : ∀ c < 13, (optVal odd.val[c]!.1, optVal odd.val[c]!.2) = cellLanes true c)
    (place : Array Std.Usize 8#usize) (hplace : place.val.map (·.val) = placeFlags)
    {n : ℕ} {f : layout.Flushes} {F : Flushes} (h : FlushesRep 128 n f F) (hn : n + 13 < 900) :
    ∃ r, layout.flushes_keccak_loop2 { start := 0#usize, «end» := 13#usize } 1#usize 11#usize
        77#usize 78#usize 79#usize place f even odd 114#usize = ok r ∧
      FlushesRep 128 (n + 13) r ((List.range 13).foldl writeStep F) := by
  unfold layout.flushes_keccak_loop2
  refine flush_loop _ 13#usize writeStep ?_ ?_ h hn
  · intro i fl hi
    show layout.flushes_keccak_loop2.body _ _ _ _ _ _ _ _ _ _ fl = _
    unfold layout.flushes_keccak_loop2.body
    exact (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi) _).trans rfl
  · intro cell fl m F' hcell hm hfl
    replace hcell : cell.val < 13 := hcell
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt cell 13#usize hcell
    obtain ⟨⟨o1, o2⟩, hev, hevv⟩ := Layout.array_index even cell (by
      rw [even.property]
      exact hcell)
    obtain ⟨⟨o4, o5⟩, hod, hodv⟩ := Layout.array_index odd cell (by
      rw [odd.property]
      exact hcell)
    have he := heven cell.val hcell
    have ho := hodd cell.val hcell
    rw [show even.val[cell.val]! = (o1, o2) by
      rw [List.getElem!_eq_getElem?_getD, hevv]
      rfl] at he
    rw [show odd.val[cell.val]! = (o4, o5) by
      rw [List.getElem!_eq_getElem?_getD, hodv]
      rfl] at ho
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨ho1, ho2⟩ := Prod.mk.inj ho
    replace he1 : optVal o1 = (cellLanes false cell.val).1 := he1
    replace he2 : optVal o2 = (cellLanes false cell.val).2 := he2
    replace ho1 : optVal o4 = (cellLanes true cell.val).1 := ho1
    replace ho2 : optVal o5 = (cellLanes true cell.val).2 := ho2
    have hle := lanes_le cell.val hcell false
    have hlo := lanes_le cell.val hcell true
    obtain ⟨o3, ho3, ho3v⟩ := lane_out_spec o1 (optVal_le he1 hle.1)
    obtain ⟨o6, ho6, ho6v⟩ := lane_out_spec o4 (optVal_le ho1 hlo.1)
    obtain ⟨lo, hlo', hlor⟩ := layout_limb_spec o3 o6 none 77#usize (by decide)
      (optVal_lt ho3v (by omega) (optVal_le he1 hle.1))
      (optVal_lt ho6v (by omega) (optVal_le ho1 hlo.1)) (fun x hx ↦ nomatch hx)
    obtain ⟨o7, ho7, ho7v⟩ := lane_out_spec o2 (optVal_le he2 hle.2)
    obtain ⟨o8, ho8, ho8v⟩ := lane_out_spec o5 (optVal_le ho2 hlo.2)
    obtain ⟨hi, hhi', hhir⟩ := layout_limb_spec o7 o8 none 77#usize (by decide)
      (optVal_lt ho7v (by omega) (optVal_le he2 hle.2))
      (optVal_lt ho8v (by omega) (optVal_le ho2 hlo.2)) (fun x hx ↦ nomatch hx)
    rw [ho3v, ho6v, he1, ho1] at hlor
    rw [ho7v, ho8v, he2, ho2] at hhir
    replace hlor : FormRep 128 lo
        (outLimb (cellLanes false cell.val).1 (cellLanes true cell.val).1) := hlor
    replace hhir : FormRep 128 hi
        (outLimb (cellLanes false cell.val).2 (cellLanes true cell.val).2) := hhir
    obtain ⟨i, hi_, hiv⟩ := usize_as_u64 cell
    obtain ⟨address, haddress, haddressr⟩ := prod_spec 1#usize 11#usize i 128 (by decide)
      (by decide)
    rw [hiv] at haddressr
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add 114#usize cell (by scalar_tac)
    replace hi1v : i1.val = 114 + cell.val := hi1v
    have hi1w : i1.val < 128 := by omega
    obtain ⟨e, z, he', hz, hzr⟩ := zero_rep 128
    have hflags : ∀ y ∈ placeFlags, y < 128 := by decide
    have hplw : ∀ x ∈ place.val, x.val < 128 := fun x hx ↦
      hflags x.val (by
        rw [← hplace]
        exact List.mem_map_of_mem hx)
    have hprefix : ∀ (k : ControlFlow (core.ops.range.Range Std.Usize × layout.Flushes)
        layout.Flushes),
        (match cell.val with
        | 0 => do
          let i1 ← 114#usize + cell
          let f ← layout.flushes_keccak.closure_9.Insts.CoreOpsFunctionFnPairFormUsizeForm.call
            place (lo, 0#usize)
          let f1 ← layout.flushes_keccak.closure_9.Insts.CoreOpsFunctionFnPairFormUsizeForm.call
            place (hi, 1#usize)
          let e ← field.E.ZERO
          let f2 ← layout.constant e
          let flushes1 ← layout.Flushes.memory fl address i1 (Array.make 3#usize [f, f1, f2])
          ok (.cont ({ start := i', «end» := 13#usize }, flushes1))
        | 1 => do
          let s ← core.array.Array.as_slice (Array.make 2#usize [78#usize, 79#usize])
          let i1 ← 114#usize + cell
          let f ← layout.flushes_keccak.closure_9.Insts.CoreOpsFunctionFnPairFormUsizeForm.call
            place (lo, 2#usize)
          let f1 ← layout.flushes_keccak.closure_9.Insts.CoreOpsFunctionFnPairFormUsizeForm.call
            place (hi, 3#usize)
          let e ← field.E.ZERO
          let f2 ← layout.constant e
          let flushes1 ← layout.Flushes.memory_if_any fl s address i1
            (Array.make 3#usize [f, f1, f2])
          ok (.cont ({ start := i', «end» := 13#usize }, flushes1))
        | _ => do
          let s ← core.array.Array.as_slice (Array.make 1#usize [79#usize])
          let i1 ← 114#usize + cell
          let e ← field.E.ZERO
          let f ← layout.constant e
          let flushes1 ← layout.Flushes.memory_if_any fl s address i1
            (Array.make 3#usize [lo, hi, f])
          ok (.cont ({ start := i', «end» := 13#usize }, flushes1))) = ok k →
        layout.flushes_keccak_loop2.body 1#usize 11#usize 77#usize 78#usize 79#usize place even
          odd 114#usize { start := cell, «end» := 13#usize } fl = ok k := by
      intro k hk
      unfold layout.flushes_keccak_loop2.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hev _).trans ((bind_of_eq ho3 _).trans
        ((bind_of_eq hod _).trans ((bind_of_eq ho6 _).trans ((bind_of_eq hlo' _).trans
        ((bind_of_eq ho7 _).trans ((bind_of_eq ho8 _).trans ((bind_of_eq hhi' _).trans
        ((bind_of_eq hi_ _).trans ((bind_of_eq haddress _).trans hk))))))))))
    obtain h0 | h1 | h2 : cell.val = 0 ∨ cell.val = 1 ∨ ∃ c, cell.val = c + 2 := by
      rcases Nat.lt_or_ge cell.val 2 with h | h
      · omega
      · exact .inr (.inr ⟨cell.val - 2, by omega⟩)
    · obtain ⟨f, hf, hfr⟩ := placed_limb_spec hlor 0#usize (by decide) place hplw
      obtain ⟨f1, hf1, hf1r⟩ := placed_limb_spec hhir 1#usize (by decide) place hplw
      rw [hplace] at hfr hf1r
      have hvals : List.Forall₂ (FormRep 128)
          (Array.make 3#usize [f, f1, z] : Array layout.Form 3#usize).val [_, _, _] :=
        .cons hfr (.cons hf1r (.cons hzr .nil))
      obtain ⟨fl1, hfl1, hfl1r⟩ := memory_spec hfl (by omega) haddressr i1 hi1w _ hvals
      refine ⟨i', fl1, hi', hprefix _ ?_, ?_⟩
      · rw [h0]
        exact (bind_of_eq hi1 _).trans ((bind_of_eq (v := f) hf _).trans
          ((bind_of_eq (v := f1) hf1 _).trans ((bind_of_eq he' _).trans ((bind_of_eq hz _).trans
          ((bind_of_eq hfl1 _).trans rfl)))))
      · rw [hi1v] at hfl1r
        unfold writeStep
        rw [h0] at hfl1r ⊢
        exact hfl1r
    · obtain ⟨f, hf, hfr⟩ := placed_limb_spec hlor 2#usize (by decide) place hplw
      obtain ⟨f1, hf1, hf1r⟩ := placed_limb_spec hhir 3#usize (by decide) place hplw
      rw [hplace] at hfr hf1r
      have hvals : List.Forall₂ (FormRep 128)
          (Array.make 3#usize [f, f1, z] : Array layout.Form 3#usize).val [_, _, _] :=
        .cons hfr (.cons hf1r (.cons hzr .nil))
      obtain ⟨fl1, hfl1, hfl1r⟩ := memory_if_any_spec hfl (by omega)
        (Array.to_slice (Array.make 2#usize [78#usize, 79#usize] : Array Std.Usize 2#usize))
        (by
          intro x hx
          have hx' : x ∈ [78#usize, 79#usize] := hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          rcases hx' with rfl | rfl <;> decide)
        haddressr i1 hi1w _ hvals
      refine ⟨i', fl1, hi', hprefix _ ?_, ?_⟩
      · rw [h1]
        exact (bind_of_eq (v := Array.to_slice _) rfl _).trans ((bind_of_eq hi1 _).trans
          ((bind_of_eq (v := f) hf _).trans ((bind_of_eq (v := f1) hf1 _).trans
          ((bind_of_eq he' _).trans ((bind_of_eq hz _).trans ((bind_of_eq hfl1 _).trans rfl))))))
      · rw [hi1v] at hfl1r
        unfold writeStep
        rw [h1] at hfl1r ⊢
        exact hfl1r
    · obtain ⟨c, hc⟩ := h2
      have hvals : List.Forall₂ (FormRep 128)
          (Array.make 3#usize [lo, hi, z] : Array layout.Form 3#usize).val [_, _, _] :=
        .cons hlor (.cons hhir (.cons hzr .nil))
      obtain ⟨fl1, hfl1, hfl1r⟩ := memory_if_any_spec hfl (by omega)
        (Array.to_slice (Array.make 1#usize [79#usize] : Array Std.Usize 1#usize))
        (by
          intro x hx
          have hx' : x ∈ [79#usize] := hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          subst hx'
          decide)
        haddressr i1 hi1w _ hvals
      refine ⟨i', fl1, hi', hprefix _ ?_, ?_⟩
      · rw [hc]
        exact (bind_of_eq (v := Array.to_slice _) rfl _).trans ((bind_of_eq hi1 _).trans
          ((bind_of_eq he' _).trans ((bind_of_eq hz _).trans ((bind_of_eq hfl1 _).trans rfl))))
      · rw [hi1v] at hfl1r
        unfold writeStep
        rw [hc] at hfl1r ⊢
        exact hfl1r

/-! ## `flushes_keccak` -/

/-- An array mapped by a closure that returns `l`'s items on the array's, and itself. -/
theorem array_map_spec {T U F : Type} {N : Std.Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) (l : List U)
    (h : List.Forall₂ (fun x y ↦ inst.call_mut f x = ok (y, f)) a.val l) :
    ∃ b, core.array.Array.map inst a f = ok b ∧ b.val = l := by
  have hfold : ∀ (xs : List T) (ys : List U),
      List.Forall₂ (fun x y ↦ inst.call_mut f x = ok (y, f)) xs ys → ∀ acc : List U,
      List.foldlM (fun (s : List U × F) x => do
          let __x ← inst.call_mut s.2 x
          match __x with
          | (v, f') => ok (s.1 ++ [v], f')) (acc, f) xs = ok (acc ++ ys, f) := by
    intro xs ys hf
    induction hf with
    | nil => intro acc; simp [List.foldlM]; rfl
    | @cons x y xs ys hxy _ ih =>
      intro acc
      simp [List.foldlM, hxy]
      have ih' := ih (acc ++ [y])
      simp at ih'
      exact ih'
  have hf := hfold a.val l h []
  simp only [core.array.Array.map, rust_primitives.slice.array_map]
  split
  · rename_i heq; erw [hf, RustM.match.ok] at heq; cases heq
  · rename_i heq; erw [hf, RustM.match.ok] at heq; cases heq
  · rename_i result heq
    erw [hf, RustM.match.ok] at heq
    cases heq
    exact ⟨_, rfl, by simp⟩

/-- A flag's input word, as a local column. -/
theorem flag_call (k : Std.Usize) (hk : k.val ≤ 100) :
    ∃ r, layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call () k = ok r ∧
      r.val = 76 + k.val := by
  obtain ⟨r, hr, hrv⟩ := Multilinear.usize_add 76#usize k (by scalar_tac)
  refine ⟨r, ?_, hrv⟩
  unfold layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
  exact (bind_of_eq KECCAK_INW_eq _).trans hr

theorem flag_spec (k m : Std.Usize) (hk : k.val ≤ 100) (hm : m.val = 76 + k.val) :
    layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut () k =
      ok (m, ()) := by
  obtain ⟨r, hr, hrv⟩ := flag_call k hk
  obtain rfl : r = m := (UScalar.eq_equiv r m).2 (hrv.trans hm.symm)
  unfold layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
  exact (bind_of_eq hr _).trans rfl

/-- The statement's flushes, in the order the Rust adds them. -/
def keccakFlushes : Flushes :=
  (List.range 13).foldl writeStep ((List.range 4).foldl slotStep ((List.range 13).foldl readStep
    ((({} : Flushes).stateStep 0 1).bytecode 0 127 5
      (([4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).map (fun x ↦ Form.col x) ++
        [Form.col 2]))))

/-- The local columns the statement's `flushesKeccak` names. -/
theorem keccak_names : ["pc", "fp", "F", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap",
    "o_out", "o_x0", "o_x1", "fill", "cnt_bc"].map (columnIndexByName keccakColumns) =
    [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 127] := by
  decide +kernel

/-- The first columns of the input's lanes, the output's words, the counts and the input's
words. -/
theorem keccak_bases : keccakIn = 16 ∧ keccakOut = 41 ∧ keccakCnt = 97 ∧ keccakInw = 76 := by
  decide +kernel

/-- The statement's `flushesKeccak`, its columns' names resolved. -/
theorem keccakFlushes_eq : keccakFlushes = flushesKeccak := by
  have hn := keccak_names
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hn
  obtain ⟨hin, hout, hcnt, hinw⟩ := keccak_bases
  unfold flushesKeccak
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hin, hout, hcnt, hinw]
  rfl

/-- **`flushes_keccak`**: the statement's `flushesKeccak`. -/
theorem flushes_keccak_spec :
    ∃ f, layout.flushes_keccak = ok f ∧ FlushesRep 128 32 f flushesKeccak := by
  have hH : layout.KECCAK_HEAD_COLS = (0#usize, 1#usize, 2#usize, 14#usize) := by
    unfold layout.KECCAK_HEAD_COLS layout.KECCAK_FLAG_COL layout.KECCAK_FILL_COL
    rfl
  have hO : layout.KECCAK_OFFSET_COLS = (8#usize, 9#usize, 10#usize, 11#usize) := by
    unfold layout.KECCAK_OFFSET_COLS
    rfl
  have hF0 : layout.KECCAK_FLAG_IN_ODD = 0#usize := by unfold layout.KECCAK_FLAG_IN_ODD; rfl
  have hF1 : layout.KECCAK_FLAG_OUT_ODD = 1#usize := by unfold layout.KECCAK_FLAG_OUT_ODD; rfl
  have hF2 : layout.KECCAK_FLAG_OUT_TWO = 2#usize := by unfold layout.KECCAK_FLAG_OUT_TWO; rfl
  have hF3 : layout.KECCAK_FLAG_OUT_ALL = 3#usize := by unfold layout.KECCAK_FLAG_OUT_ALL; rfl
  have hF4 : layout.KECCAK_FLAG_VAL = 4#usize := by unfold layout.KECCAK_FLAG_VAL; rfl
  have hFP : layout.KECCAK_FLAG_PLACE = 5#usize := by unfold layout.KECCAK_FLAG_PLACE; rfl
  have hSC : layout.KECCAK_SLOT_CELLS = 4#usize := by unfold layout.KECCAK_SLOT_CELLS; rfl
  have hRC : layout.KECCAK_READ_CELLS = ok 17#usize := by
    unfold layout.KECCAK_READ_CELLS
    rw [hSC]
    exact (bind_of_eq KECCAK_STATE_CELLS_eq _).trans (KeccakGkr.usize_ok_of_val _ (by step*))
  have hbase : 97#usize + 17#usize = ok 114#usize := KeccakGkr.usize_ok_of_val _ (by step*)
  have hflags : List.Forall₂ (fun x y ↦
      layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut () x =
        ok (y, ()))
      (Array.make 5#usize [0#usize, 1#usize, 2#usize, 3#usize, 4#usize] :
        Array Std.Usize 5#usize).val [76#usize, 77#usize, 78#usize, 79#usize, 80#usize] :=
    .cons (flag_spec 0#usize 76#usize (by decide) rfl)
      (.cons (flag_spec 1#usize 77#usize (by decide) rfl)
      (.cons (flag_spec 2#usize 78#usize (by decide) rfl)
      (.cons (flag_spec 3#usize 79#usize (by decide) rfl)
      (.cons (flag_spec 4#usize 80#usize (by decide) rfl) .nil))))
  obtain ⟨a, ha, hav⟩ := array_map_spec
    layout.flushes_keccak.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize _ () _ hflags
  obtain ⟨place, hplace, hplacev⟩ := Keccak256Proofs.from_fn_pred 8#usize
    layout.flushes_keccak.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize ()
    (fun n (r : Std.Usize) ↦ r.val = 76 + (5 + n)) (fun i hi ↦ by
      replace hi : i.val < 8 := hi
      obtain ⟨j, hj, hjv⟩ := Multilinear.usize_add 5#usize i (by scalar_tac)
      replace hjv : j.val = 5 + i.val := hjv
      obtain ⟨r, hr, hrv⟩ := flag_call j (by omega)
      refine ⟨r, ?_, by rw [hrv, hjv]⟩
      show layout.flushes_keccak.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut () i =
        _
      unfold layout.flushes_keccak.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
      rw [hFP]
      exact (bind_of_eq hj _).trans ((bind_of_eq hr _).trans rfl))
  have hpl : place.val.map (·.val) = placeFlags := by
    have hlen : place.val.length = 8 := place.property
    refine List.ext_getElem (by simp [placeFlags, hlen]) fun n h1 h2 ↦ ?_
    have hn : n < 8 := by simpa [hlen] using h1
    have hval := hplacev n hn
    rw [getElem!_pos place.val n (by omega)] at hval
    simp only [List.getElem_map, placeFlags, List.getElem_range]
    exact hval
  obtain ⟨fl, hfl, hflr⟩ := flushes_default 128
  obtain ⟨fl1, hfl1, hfl1r⟩ := state_step_spec hflr (by omega) 0#usize 1#usize (by decide)
    (by decide)
  obtain ⟨ii, hii, hiiy⟩ := yields_array layout.KECCAK_MESSAGE_COLS
  obtain ⟨jj, hjj, hjjy⟩ := yields_array
    (Array.make 4#usize [8#usize, 9#usize, 10#usize, 11#usize] : Array Std.Usize 4#usize)
  obtain ⟨c, hc, hcy⟩ := chain_spec _
    (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.Usize 4#usize) hiiy hjj hjjy
  obtain ⟨kk, hkk, hkky⟩ := yields_array layout.KECCAK_VALUE_COLS
  obtain ⟨c1, hc1, hc1y⟩ := chain_spec _
    (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.Usize 2#usize) hcy hkk hkky
  rw [MESSAGE_COLS_eq, VALUE_COLS_eq] at hc1y
  replace hc1y : Yields _ c1 [4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize,
    11#usize, 12#usize, 13#usize] := hc1y
  have hten : ∀ x ∈ [4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize, 11#usize,
      12#usize, 13#usize], x.val < 128 := by decide
  obtain ⟨ys, hysy, hys⟩ := yields_map _
    layout.flushes_keccak.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeForm ()
    (fun (x : Std.Usize) (y : layout.Form) ↦ FormRep 128 y (Form.col x.val)) hc1y (fun x hx ↦ by
      obtain ⟨y, hy, hyr⟩ := col_spec x 128 (hten x hx)
      refine ⟨y, ?_, hyr⟩
      show layout.flushes_keccak.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut () x =
        _
      unfold layout.flushes_keccak.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeForm.call_mut
      exact (bind_of_eq hy _).trans rfl)
  obtain ⟨f, hf, hfr⟩ := col_spec 2#usize 128 (by decide)
  obtain ⟨ll, hll, hlly⟩ := yields_array (Array.make 1#usize [f] : Array layout.Form 1#usize)
  obtain ⟨c2, hc2, hc2y⟩ := chain_spec _
    (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter layout.Form 1#usize) hysy hll
    hlly
  have hyslen : ys.length = 10 := hys.length_eq.symm
  obtain ⟨v, hv, hvv⟩ := collect_spec _ hc2y (by
    rw [List.length_append, hyslen]
    show 10 + 1 ≤ Usize.max
    scalar_tac)
  have hoperands : List.Forall₂ (FormRep 128) v.val
      (([4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).map (fun x ↦ Form.col x) ++
        [Form.col 2]) := by
    rw [hvv]
    refine List.rel_append ?_ (.cons hfr .nil)
    have hflip := hys.flip
    exact (List.forall₂_map_right_iff (f := fun x : Std.Usize ↦ Form.col x.val)
      (u := [4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize,
        13#usize])).2 hflip
  obtain ⟨fl2, hfl2, hfl2r⟩ := bytecode_spec hfl1r (by omega) 0#usize 127#usize 5#usize
    (by decide) (by decide) v hoperands (by
      rw [hvv, List.length_append, hyslen]
      show 10 + 1 < 900
      omega)
  obtain ⟨even, heven, hevenv⟩ := cell_lanes_spec false
  obtain ⟨odd, hodd, hoddv⟩ := cell_lanes_spec true
  obtain ⟨fl3, hfl3, hfl3r⟩ := read_loop_spec even odd hevenv hoddv hfl2r (by omega)
  obtain ⟨fl4, hfl4, hfl4r⟩ := slot_loop_spec hfl3r (by omega)
  obtain ⟨fl5, hfl5, hfl5r⟩ := write_loop_spec even odd hevenv hoddv place hpl hfl4r (by omega)
  unfold layout.flushes_keccak
  simp only [hH, hO, hF0, hF1, hF2, hF3, hF4, hSC, OP_KECCAK_eq]
  rust_steps [ha, cols_at a 0#usize 76#usize (by rw [hav]; rfl),
    cols_at a 1#usize 77#usize (by rw [hav]; rfl), cols_at a 2#usize 78#usize (by rw [hav]; rfl),
    cols_at a 3#usize 79#usize (by rw [hav]; rfl), cols_at a 4#usize 80#usize (by rw [hav]; rfl),
    hplace, hfl, hfl1, hii, hc, hc1,
    (rfl : core.iter.traits.iterator.Iterator.map.default _ _ _ _ = ok _), hf, hc2, hv,
    KECCAK_CNT_BC_eq, hfl2, heven, hodd, KECCAK_STATE_CELLS_eq, hfl3, hfl4, KECCAK_CNT_eq, hRC,
    hbase]
  exact ⟨fl5, hfl5, keccakFlushes_eq ▸ hfl5r⟩

end VerifierProofs.Layout
