import VerifierProofs.Bus.Forms
import VerifierProofs.Bus.Layout

/-!
# One side of the bus's leaf decomposition: `side_total`

`side_total` of `crates/verifier/src/bus.rs`, as extracted (after
`patches/pre/16-bus-loops-by-index.patch`), against the statement's `accumulateSide`
(`formal/Statement/Verifier/Bus.lean`). It builds forms (`constant`, `Form::add_scaled`) and
evaluates one on a table's padding row (`Form::evaluate`): the forms stand for the statement's as
`FormRep`, under `FormOps`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bus

/-! ## The statement's side, a block at a time -/

/-- One table block of the statement's `accumulateSide`: its form added to its owner's form for
the side, and its padding rows' share. -/
def blockStep (side : ℕ) (sideWeights : List E) (sideBeta : E) (point : List E)
    (acc : List (List Form) × E) (sb : E × BusBlock) : List (List Form) × E :=
  (acc.1.modify sb.2.owner fun row ↦ row.modify side fun f ↦
      f.addScaled (blockForm sb.2 sideWeights sideBeta) sb.1,
    acc.2 + sb.1 * paddingWeight (point.take sb.2.logRows) sb.2.rows *
      ((blockForm sb.2 sideWeights sideBeta).evaluate
        ((tables.getD sb.2.owner default).padding.getD · 0) + 1))

theorem accumulateSide_eq (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (frameworkFingerprints sideWeights : List E) (sideBeta : E)
    (point : List E) (treeValue : E) :
    accumulateSide forms side blocks sideLayout frameworkFingerprints sideWeights sideBeta point
        treeValue =
      (((List.zip (sideLayout.tables.map (·.eqAbove point)) blocks).foldl
          (blockStep side sideWeights sideBeta point) (forms, 0)).1,
        treeValue + dot (sideLayout.framework.map (·.eqAbove point))
            (frameworkFingerprints.map (sideBeta + ·)) +
          (sumE (sideLayout.framework.map (·.eqAbove point) ++
            sideLayout.tables.map (·.eqAbove point)) + 1) +
          ((List.zip (sideLayout.tables.map (·.eqAbove point)) blocks).foldl
            (blockStep side sideWeights sideBeta point) (forms, 0)).2) := rfl

/-! ## Lists related item by item -/

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {i : ℕ} {a : α} (ha : l[i]? = some a) :
    ∃ b, l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hab _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨_, rfl, hab⟩
    | succ i => exact ih (by simpa using ha)

theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (i : ℕ) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons hxy _ ih =>
    cases i with
    | zero => exact .cons hab ‹_›
    | succ i => exact .cons hxy (ih i)

/-- The forms with one table's form for one side replaced by one standing for the statement's
replacement. -/
theorem FormsRep.update {fs : List (alloc.vec.Vec layout.Form)} {Fs : List (List Form)}
    (h : FormsRep fs Fs) (owner side : ℕ) (row row' : alloc.vec.Vec layout.Form)
    (f f' : layout.Form) (g : Form → Form) (hrow : fs[owner]? = some row)
    (hf : row.val[side]? = some f) (hrow' : row'.val = row.val.set side f')
    (hg : ∀ F, FormRep (tables.getD owner default).width f F →
      FormRep (tables.getD owner default).width f' (g F)) :
    FormsRep (fs.set owner row') (Fs.modify owner fun R ↦ R.modify side g) := by
  refine ⟨by rw [List.length_set]; exact h.length, by rw [List.length_modify]; exact h.length',
    fun i x X hx hX ↦ ?_⟩
  by_cases hi : i = owner
  · subst hi
    have hlt : i < fs.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hrow; cases hrow
    rw [List.getElem?_set_self hlt] at hx
    cases hx
    have hlt' : i < Fs.length := by rw [h.length']; rw [h.length] at hlt; exact hlt
    obtain ⟨X0, hX0⟩ : ∃ X0, Fs[i]? = some X0 := ⟨Fs[i], List.getElem?_eq_getElem hlt'⟩
    rw [List.getElem?_modify_eq, hX0] at hX
    cases hX
    have hall := h.rows i row X0 hrow hX0
    obtain ⟨F, hF, hfF⟩ := forall₂_getElem? hall hf
    have hmod : X0.modify side g = X0.set side (g F) := by
      rw [List.modify_eq_set_getElem?, hF]; rfl
    show List.Forall₂ _ row'.val (X0.modify side g)
    rw [hrow', hmod]
    exact forall₂_set hall side (hg F hfF)
  · rw [List.getElem?_set_ne (Ne.symm hi)] at hx
    have hX' : Fs[i]? = some X := by
      rw [← hX, List.getElem?_modify]
      simp [Ne.symm hi]
    exact h.rows i x X hx hX'

/-! ## The loops -/

/-- `&mut s[i]` within the slice: the entry, and the slice with it replaced. -/
theorem slice_index_mut {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧ s.val[i.val]? = some x ∧
      ∀ y, (back y : Slice T).val = s.val.set i.val y := by
  have hs : Slice.index_mut_usize s i ⦃ r => s.val[i.val]? = some r.1 ∧ r.2 = s.set i ⦄ := by
    step*
    simp_all
  obtain ⟨⟨x, back⟩, hx, hxv, hback⟩ := WP.spec_imp_exists hs
  exact ⟨x, back, hx, hxv, fun y ↦ by simp at hback; simp [hback]⟩

/-- The shifted fingerprints: `side_beta` plus each. -/
theorem shifted_spec (fingerprints : Slice field.E) (side_beta : field.E) :
    ∃ v, bus.side_total_loop0 { start := 0#usize, «end» := Slice.len fingerprints } fingerprints
        side_beta (Slice.new field.E) = ok v ∧
      toEs v = (fingerprints.val.map toE).map (toE side_beta + ·) := by
  unfold bus.side_total_loop0
  refine Loops.range_loop _ (Slice.len fingerprints)
    (fun i (acc : alloc.vec.Vec field.E) ↦
      toEs acc = ((fingerprints.val.take i).map toE).map (toE side_beta + ·))
    (fun r : alloc.vec.Vec field.E ↦
      toEs r = (fingerprints.val.map toE).map (toE side_beta + ·)) ?_ ?_ 0#usize
    (Slice.new field.E) (by scalar_tac) (by simp [toEs])
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simp at hi; simp [hi])]
  · intro i acc hi hinv
    have hi' : i.val < fingerprints.val.length := by simpa using hi
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len fingerprints) hi
    obtain ⟨x, hx, hxv⟩ := Library.slice_index fingerprints i hi'
    obtain ⟨e, he, hev⟩ := E.add_spec side_beta x
    have hacc : acc.length < Usize.max := by
      have h1 := congrArg List.length hinv
      simp only [toEs, List.length_map, List.length_take] at h1
      have := fingerprints.property
      simp only [Slice.length]
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc e hacc
    refine ⟨i', acc', hi'v, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hpush _).trans rfl)))
    · rw [hi'v, List.take_add_one, hxv]
      simp only [toEs, hacc', List.map_append, List.map_cons, List.map_nil, Option.toList_some, hev]
      rw [← hinv]; rfl

/-- The framework's selectors, added to the ones' padding. -/
theorem ones_framework_spec (selectors : alloc.vec.Vec field.E) (init : field.E) :
    ∃ e, bus.side_total_loop2 { start := 0#usize, «end» := Slice.len selectors } selectors init =
        ok e ∧ toE e = (toEs selectors).foldl (· + ·) (toE init) := by
  unfold bus.side_total_loop2
  refine Loops.range_loop _ (Slice.len selectors)
    (fun i (acc : field.E) ↦ toE acc = ((toEs selectors).take i).foldl (· + ·) (toE init))
    (fun r : field.E ↦ toE r = (toEs selectors).foldl (· + ·) (toE init)) ?_ ?_ 0#usize init
    (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simp at hi; simp [toEs, hi])]
  · intro i acc hi hinv
    have hi' : i.val < selectors.val.length := by simpa using hi
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len selectors) hi
    obtain ⟨x, hx, hxv⟩ := Library.vec_index selectors i hi'
    obtain ⟨e, he, hev⟩ := E.add_assign_spec acc x
    refine ⟨i', e, hi'v, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq he _).trans rfl))
    · rw [hi'v, List.take_add_one, List.foldl_append, ← hinv, hev]
      simp [toEs, hxv]

/-- The tables' selectors, added to the ones' padding. -/
theorem ones_tables_spec (selectors : alloc.vec.Vec field.E) (init : field.E) :
    ∃ e, bus.side_total_loop3 { start := 0#usize, «end» := Slice.len selectors } selectors init =
        ok e ∧ toE e = (toEs selectors).foldl (· + ·) (toE init) := by
  unfold bus.side_total_loop3
  refine Loops.range_loop _ (Slice.len selectors)
    (fun i (acc : field.E) ↦ toE acc = ((toEs selectors).take i).foldl (· + ·) (toE init))
    (fun r : field.E ↦ toE r = (toEs selectors).foldl (· + ·) (toE init)) ?_ ?_ 0#usize init
    (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simp at hi; simp [toEs, hi])]
  · intro i acc hi hinv
    have hi' : i.val < selectors.val.length := by simpa using hi
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len selectors) hi
    obtain ⟨x, hx, hxv⟩ := Library.vec_index selectors i hi'
    obtain ⟨e, he, hev⟩ := E.add_assign_spec acc x
    refine ⟨i', e, hi'v, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq he _).trans rfl))
    · rw [hi'v, List.take_add_one, List.foldl_append, ← hinv, hev]
      simp [toEs, hxv]

/-- **A block's form**: the statement's `blockForm`, one tuple slot at a time. The Rust indexes
the side's weights by every slot of the block. -/
theorem block_form_spec (ops : FormOps) (blocks : Slice layout.BusBlock)
    (side_weights : Slice field.E) (b : Std.Usize) (bb : layout.BusBlock) (B : BusBlock)
    (side_beta : field.E) (f0 : layout.Form) (hb : blocks.val[b.val]? = some bb)
    (hB : BlockRep bb B) (hslots : bb.coordinates.length ≤ side_weights.length)
    (hf0 : ∀ width, FormRep width f0 (Form.const (toE side_beta))) :
    ∃ f, bus.side_total_loop1_loop0 { start := 0#usize, «end» := Slice.len bb.coordinates }
        blocks side_weights b f0 = ok f ∧
      FormRep (tables.getD B.owner default).width f
        (blockForm B (side_weights.val.map toE) (toE side_beta)) := by
  have hblt : b.val < blocks.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp only [Slice.length] at hge; omega)] at hb
    cases hb
  have hlen := hB.coordinates.length_eq
  unfold bus.side_total_loop1_loop0
  refine Loops.range_loop _ (Slice.len bb.coordinates)
    (fun j (acc : layout.Form) ↦ FormRep (tables.getD B.owner default).width acc
      ((B.coordinates.zipIdx.take j).foldl (fun form (cs : Form × ℕ) ↦
        form.addScaled cs.1 ((side_weights.val.map toE).getD cs.2 0)) (Form.const (toE side_beta))))
    (fun r : layout.Form ↦ FormRep (tables.getD B.owner default).width r
      (blockForm B (side_weights.val.map toE) (toE side_beta))) ?_ ?_ 0#usize f0
    (by scalar_tac) (by simpa using hf0 _)
  · intro j acc hj hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge j _ (by omega)) _).trans rfl, ?_⟩
    have hjl : bb.coordinates.val.length ≤ j.val := hj.ge
    rw [List.take_of_length_le (by
      simp only [List.length_zipIdx]
      omega)] at hinv
    exact hinv
  · intro j acc hj hinv
    have hj' : j.val < bb.coordinates.val.length := by simpa using hj
    obtain ⟨j', hj'v, hnext⟩ := Keccak256Proofs.range_next_lt j (Slice.len bb.coordinates) hj
    obtain ⟨bb', hbb', hbb'v⟩ := Library.slice_index blocks b hblt
    obtain rfl : bb = bb' := by rw [hb] at hbb'v; exact Option.some.inj hbb'v
    obtain ⟨c, hc, hcv⟩ := Library.vec_index bb.coordinates j hj'
    obtain ⟨C, hC, hcC⟩ := forall₂_getElem? hB.coordinates hcv
    obtain ⟨e, he, hev⟩ := Library.slice_index side_weights j (by
      simp only [Slice.length] at hslots ⊢; omega)
    obtain ⟨acc', hadd, hacc'⟩ := FormRep.add_scaled ops e hinv hcC
    refine ⟨j', acc', hj'v, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hbb' _).trans ((bind_of_eq hc _).trans
        ((bind_of_eq he _).trans ((bind_of_eq hadd _).trans rfl))))
    · have hz : B.coordinates.zipIdx[j.val]? = some (C, j.val) := by
        rw [List.getElem?_zipIdx, hC]; simp
      have hw : (side_weights.val.map toE).getD j.val 0 = toE e := by
        simp [hev]
      rw [hj'v, List.take_add_one, hz, List.foldl_append]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, hw]
      exact hacc'

theorem padding_length (T : Table) : T.padding.length = T.width := by
  simp [Table.padding]

/-- **The loop over a side's table blocks**: the statement's fold of `blockStep`, over the
selectors zipped with the blocks. -/
theorem blocks_loop (ops : FormOps) (side : Std.Usize) (blocks : Slice layout.BusBlock)
    (side_weights : Slice field.E) (side_beta : field.E) (point : Slice field.E)
    (ts : Slice layout.Table) (selectors : alloc.vec.Vec field.E)
    (forms : Slice (alloc.vec.Vec layout.Form)) (padding_rows : field.E) (n : Std.Usize)
    (Bs : List BusBlock) (Fs : List (List Form))
    (hblocks : List.Forall₂ BlockRep blocks.val Bs)
    (htables : List.Forall₂ TableRep ts.val tables) (hforms : FormsRep forms.val Fs)
    (hside : ∀ f ∈ forms.val, side.val < f.length)
    (hrows : ∀ b ∈ blocks.val, b.log_rows.val < 64 ∧ b.log_rows.val ≤ point.length)
    (howner : ∀ b ∈ blocks.val, b.owner.val < ts.length)
    (hslots : ∀ b ∈ blocks.val, b.coordinates.length ≤ side_weights.length)
    (hn : n.val = min selectors.length blocks.length) :
    ∃ r : Slice (alloc.vec.Vec layout.Form) × field.E,
      bus.side_total_loop1 { start := 0#usize, «end» := n } side blocks side_weights side_beta
        point ts forms selectors padding_rows = ok r ∧
      FormsRep r.1.val (((toEs selectors).zip Bs).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).1 ∧
      toE r.2 = (((toEs selectors).zip Bs).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).2 ∧
      r.1.val.map (·.length) = forms.val.map (·.length) := by
  have hBlen : blocks.val.length = Bs.length := hblocks.length_eq
  have htlen : ts.val.length = tables.length := htables.length_eq
  unfold bus.side_total_loop1
  refine Loops.range_loop
    (β := Slice (alloc.vec.Vec layout.Form) × field.E)
    (γ := Slice (alloc.vec.Vec layout.Form) × field.E) _ n
    (fun i acc ↦
      FormsRep acc.1.val ((((toEs selectors).zip Bs).take i).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).1 ∧
      toE acc.2 = ((((toEs selectors).zip Bs).take i).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).2 ∧
      acc.1.val.map (·.length) = forms.val.map (·.length))
    (fun r ↦
      FormsRep r.1.val (((toEs selectors).zip Bs).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).1 ∧
      toE r.2 = (((toEs selectors).zip Bs).foldl
        (blockStep side.val (side_weights.val.map toE) (toE side_beta) (point.val.map toE))
        (Fs, toE padding_rows)).2 ∧
      r.1.val.map (·.length) = forms.val.map (·.length)) ?_ ?_ 0#usize (forms, padding_rows)
    (by scalar_tac) ⟨by simpa using hforms, by simp, rfl⟩
  · rintro i ⟨cur, pad⟩ hi ⟨h1, h2, h3⟩
    refine ⟨(cur, pad), (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl,
      ?_⟩
    have hz : ((toEs selectors).zip Bs).length ≤ i.val := by
      simp only [List.length_zip, toEs, List.length_map, ← hBlen]
      simp only [Slice.length] at hn
      omega
    rw [List.take_of_length_le hz] at h1 h2
    exact ⟨h1, h2, h3⟩
  · rintro i ⟨cur, pad⟩ hi ⟨h1, h2, h3⟩
    simp only [Slice.length] at hn
    have hisel : i.val < selectors.val.length := by omega
    have hiblk : i.val < blocks.val.length := by omega
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i n hi
    obtain ⟨sel, hsel, hselv⟩ := Library.vec_index selectors i hisel
    obtain ⟨bf0, hbf0, hbf0v⟩ := FormRep.constant ops side_beta
    obtain ⟨bb, hbb, hbbv⟩ := Library.slice_index blocks i hiblk
    have hbbmem : bb ∈ blocks.val := List.mem_of_getElem? hbbv
    obtain ⟨B, hB, hbB⟩ := forall₂_getElem? hblocks hbbv
    obtain ⟨bf, hbf, hbfv⟩ := block_form_spec ops blocks side_weights i bb B side_beta bf0 hbbv
      hbB (hslots bb hbbmem) hbf0v
    have hown : bb.owner.val < ts.val.length := howner bb hbbmem
    have hcurlen : cur.val.length = forms.val.length := by
      simpa using congrArg List.length h3
    have hownf : bb.owner.val < cur.val.length := by
      rw [hcurlen, hforms.length, ← htlen]; exact hown
    obtain ⟨row, back, hrow, hrowv, hback⟩ := slice_index_mut cur bb.owner hownf
    have hrowlen : side.val < row.val.length := by
      have h4 := congrArg (fun l : List ℕ ↦ l[bb.owner.val]?) h3
      simp only [List.getElem?_map, hrowv, Option.map_some] at h4
      obtain ⟨row0, hrow0, hrow0l⟩ := Option.map_eq_some_iff.mp h4.symm
      have := hside row0 (List.mem_of_getElem? hrow0)
      simp only [Slice.length] at this hrow0l
      omega
    obtain ⟨f, back1, hf, hfv, hback1⟩ := Library.vec_index_mut row side hrowlen
    obtain ⟨f1, hf1, hf1v⟩ := ops.add_scaled f bf sel
    obtain ⟨hlr, hlp⟩ := hrows bb hbbmem
    obtain ⟨s, hs, hsv⟩ := Whir.slice_index_to point bb.log_rows hlp
    obtain ⟨weight, hweight, hweightv⟩ := Multilinear.padding_weight_spec s bb.rows (by
      simp only [Slice.length, hsv, List.length_take] at hlp ⊢
      omega)
    obtain ⟨e, he, hev⟩ := E.mul_spec sel weight
    obtain ⟨t, ht, htv⟩ := Library.slice_index ts bb.owner hown
    obtain ⟨T, hT, htT⟩ := forall₂_getElem? htables htv
    have hTd : tables.getD B.owner default = T := by
      rw [hbB.owner, List.getD_eq_getElem?_getD, hT]; rfl
    have hpadlen : (tables.getD B.owner default).width ≤ (t.padding : Slice field.E).length := by
      have := congrArg List.length htT.padding
      rw [List.length_map, padding_length] at this
      rw [hTd]
      simp only [Slice.length]
      omega
    obtain ⟨e1, he1, he1v⟩ := hbfv t.padding hpadlen
    obtain ⟨one, hone, honev⟩ := E.ONE_spec
    obtain ⟨e3, he3, he3v⟩ := E.add_spec e1 one
    obtain ⟨e4, he4, he4v⟩ := E.mul_spec e e3
    obtain ⟨pad', hpad', hpad'v⟩ := E.add_assign_spec pad e4
    have hz : ((toEs selectors).zip Bs)[i.val]? = some (toE sel, B) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simp [toEs, hselv], hB⟩
    refine ⟨i', (back (back1 f1), pad'), hi'v, ?_, ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hsel _).trans ((bind_of_eq hbf0 _).trans
        ((bind_of_eq hbb _).trans ((bind_of_eq (Library.vec_len bb.coordinates) _).trans
        ((bind_of_eq hbf _).trans ((bind_of_eq hbb _).trans ((bind_of_eq hrow _).trans
        ((bind_of_eq hf _).trans ((bind_of_eq hf1 _).trans ((bind_of_eq hs _).trans
        ((bind_of_eq hweight _).trans ((bind_of_eq he _).trans ((bind_of_eq ht _).trans
        ((bind_of_eq (Library.vec_deref t.padding) _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hone _).trans ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans
        ((bind_of_eq hpad' _).trans rfl)))))))))))))))))))
    · show FormsRep (back (back1 f1)).val _
      rw [hi'v, List.take_add_one, hz, List.foldl_append]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, blockStep]
      rw [hback, hbB.owner]
      refine FormsRep.update h1 bb.owner.val side.val row (back1 f1) f f1 _ hrowv hfv
        (hback1 f1) fun F hF ↦ ?_
      intro evaluations hev'
      rw [← hbB.owner] at hF hev'
      obtain ⟨ea, hea, heav⟩ := hF evaluations hev'
      obtain ⟨eb, heb, hebv⟩ := hbfv evaluations hev'
      obtain ⟨ec, hec, hecv⟩ := hf1v evaluations ea eb hea heb
      exact ⟨ec, hec, by rw [hecv, heav, hebv, evaluate_addScaled]⟩
    · show toE pad' = _
      rw [hi'v, List.take_add_one, hz, List.foldl_append]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, blockStep]
      rw [hpad'v, h2, he4v, hev, he3v, he1v, honev, hweightv, hsv, List.map_take, hbB.logRows,
        hbB.rows, hTd]
      congr 4
      funext k
      simp only [rowOf, htT.padding]
    · show (back (back1 f1)).val.map (·.length) = _
      rw [hback, ← h3]
      refine List.ext_getElem? fun k ↦ ?_
      by_cases hk : k = bb.owner.val
      · subst hk
        rw [List.getElem?_map, List.getElem?_set_self hownf, List.getElem?_map, hrowv]
        simp only [Option.map_some, Slice.length, hback1, List.length_set]
      · rw [List.getElem?_map, List.getElem?_set_ne (Ne.symm hk), List.getElem?_map]

/-! ## `side_total` -/

/-- **`side_total`**: the statement's `accumulateSide`, the forms standing for the statement's
(`FormsRep`) and the total the statement's. Where the statement reads a default, the Rust indexes:
each placement's variables are a shift amount within the point (`eq_above`), the framework has a
fingerprint per placement (`dot`), each block's rows are within the point (`padding_weight`), its
owner is a table (`forms[owner]`, `tables[owner]`), every table has a form for the side
(`forms[owner][side]`), and the side has a weight per coordinate (`side_weights[slot]`). -/
theorem side_total_spec (ops : FormOps) (side : Std.Usize) (blocks : Slice layout.BusBlock)
    (side_layout : bus.BusLayout) (fingerprints side_weights : Slice field.E)
    (side_beta : field.E) (point : Slice field.E) (ts : Slice layout.Table)
    (tree_value : field.E) (forms : Slice (alloc.vec.Vec layout.Form)) (Bs : List BusBlock)
    (Fs : List (List Form)) (hblocks : List.Forall₂ BlockRep blocks.val Bs)
    (htables : List.Forall₂ TableRep ts.val tables) (hforms : FormsRep forms.val Fs)
    (hside : ∀ f ∈ forms.val, side.val < f.length)
    (hplaced : ∀ p ∈ side_layout.framework.val ++ side_layout.tables.val,
      p.variables.val < 64 ∧ p.variables.val ≤ point.length ∧
        point.length - p.variables.val ≤ 64)
    (hfingerprints : side_layout.framework.length = fingerprints.length)
    (hrows : ∀ b ∈ blocks.val, b.log_rows.val < 64 ∧ b.log_rows.val ≤ point.length)
    (howner : ∀ b ∈ blocks.val, b.owner.val < ts.length)
    (hslots : ∀ b ∈ blocks.val, b.coordinates.length ≤ side_weights.length) :
    ∃ total forms', bus.side_total side blocks side_layout fingerprints side_weights side_beta
        point ts tree_value forms = ok (total, forms') ∧
      FormsRep forms'.val (accumulateSide Fs side.val Bs (toBusLayout side_layout)
        (fingerprints.val.map toE) (side_weights.val.map toE) (toE side_beta)
        (point.val.map toE) (toE tree_value)).1 ∧
      toE total = (accumulateSide Fs side.val Bs (toBusLayout side_layout)
        (fingerprints.val.map toE) (side_weights.val.map toE) (toE side_beta)
        (point.val.map toE) (toE tree_value)).2 ∧
      forms'.val.map (·.length) = forms.val.map (·.length) := by
  obtain ⟨fsel, hfsel, hfselv⟩ := selectors_at_spec side_layout.framework point
    (fun p hp ↦ hplaced p (List.mem_append_left _ hp))
  obtain ⟨tsel, htsel, htselv⟩ := selectors_at_spec side_layout.tables point
    (fun p hp ↦ hplaced p (List.mem_append_right _ hp))
  obtain ⟨shifted, hshifted, hshiftedv⟩ := shifted_spec fingerprints side_beta
  have hfsell : fsel.val.length = side_layout.framework.val.length := by
    simpa [toEs] using congrArg List.length hfselv
  have hshl : shifted.val.length = fingerprints.val.length := by
    simpa [toEs] using congrArg List.length hshiftedv
  obtain ⟨known, hknown, hknownv⟩ := Multilinear.dot_spec fsel shifted (by
    simp only [Slice.length] at hfingerprints ⊢
    omega)
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨n, hn, hnv⟩ := Whir.Queries.usize_min (Slice.len tsel) (Slice.len blocks)
  obtain ⟨⟨forms', pad'⟩, hloop, hforms', hpad', hlens⟩ := blocks_loop ops side blocks side_weights
    side_beta point ts tsel forms zero n Bs Fs hblocks htables hforms hside hrows howner hslots
    (by simpa using hnv)
  obtain ⟨ones, hones, honesv⟩ := ones_framework_spec fsel zero
  obtain ⟨ones1, hones1, hones1v⟩ := ones_tables_spec tsel ones
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨ones2, hones2, hones2v⟩ := E.add_assign_spec ones1 one
  obtain ⟨e1, he1, he1v⟩ := E.add_spec tree_value known
  obtain ⟨e2, he2, he2v⟩ := E.add_spec e1 ones2
  obtain ⟨e3, he3, he3v⟩ := E.add_spec e2 pad'
  have hfs : toEs fsel = (toBusLayout side_layout).framework.map (·.eqAbove (point.val.map toE)) := by
    rw [hfselv, toBusLayout, List.map_map]; rfl
  have hts : toEs tsel = (toBusLayout side_layout).tables.map (·.eqAbove (point.val.map toE)) := by
    rw [htselv, toBusLayout, List.map_map]; rfl
  refine ⟨e3, forms', ?_, ?_, ?_, hlens⟩
  · unfold bus.side_total
    exact (bind_of_eq (Library.vec_deref side_layout.framework) _).trans
      ((bind_of_eq hfsel _).trans ((bind_of_eq (Library.vec_deref side_layout.tables) _).trans
      ((bind_of_eq htsel _).trans ((bind_of_eq (Library.slice_len fingerprints) _).trans
      ((bind_of_eq (Whir.with_capacity_ok field.E _) _).trans ((bind_of_eq hshifted _).trans
      ((bind_of_eq (Library.vec_deref fsel) _).trans ((bind_of_eq (Library.vec_deref shifted) _).trans
      ((bind_of_eq hknown _).trans ((bind_of_eq hzero _).trans
      ((bind_of_eq (Library.vec_len tsel) _).trans ((bind_of_eq (Library.slice_len blocks) _).trans
      ((bind_of_eq hn _).trans ((bind_of_eq hloop _).trans
      ((bind_of_eq (Library.vec_len fsel) _).trans ((bind_of_eq hones _).trans
      ((bind_of_eq (Library.vec_len tsel) _).trans ((bind_of_eq hones1 _).trans
      ((bind_of_eq hone _).trans ((bind_of_eq hones2 _).trans ((bind_of_eq he1 _).trans
      ((bind_of_eq he2 _).trans ((bind_of_eq he3 _).trans rfl)))))))))))))))))))))))
  · rw [accumulateSide_eq, ← hts, ← hzerov]
    exact hforms'
  · rw [accumulateSide_eq, ← hts, ← hfs, ← hzerov, he3v, he2v, he1v, hpad', hones2v, hones1v,
      honesv, honev, hknownv, sumE, List.foldl_append]
    show _ + dot (toEs fsel) (toEs shifted) + _ + _ = _
    rw [hshiftedv, hzerov]

end VerifierProofs.Bus
