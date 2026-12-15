import VerifierProofs.Layout.Table
import VerifierProofs.Layout.Library
import VerifierProofs.Bus.Clone
import VerifierProofs.Bus.Forms

/-!
# Forms: the Rust's `BTreeMap` of terms evaluates as its entries

A Rust `Form` is a `BTreeMap<Vec<usize>, E>`, which the extraction's library models as its
entries in key order. `Form::evaluate` sums the entries' terms whatever their order and whether
or not two share a key (`evaluate_fits`), and fails exactly when a term names a column past the
row's end (`evaluate_unfit`). `Form::add_scaled` rewrites or inserts one entry per term added
(`add_scaled_spec`), so what the bus assumes of the operations (`Bus.FormOps`) holds of every
Rust form, sorted or not: `form_ops`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep FormOps rowOf termValue sumE_cons sumE_nil sumE_append)

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A Rust term: an entry of a form's map. -/
abbrev Term : Type := alloc.vec.Vec Std.Usize × field.E

/-- The statement's term a Rust term stands for. -/
def toTerm (p : Term) : List ℕ × E := (p.1.val.map (·.val), toE p.2)

/-- A monomial reads only columns the row holds. -/
def InRow (column : Slice field.E) (monomial : alloc.vec.Vec Std.Usize) : Prop :=
  ∀ k ∈ monomial.val, k.val < column.length

/-- Every term of the entries reads only columns the row holds. -/
def Fits (column : Slice field.E) (entries : List Term) : Prop :=
  ∀ p ∈ entries, InRow column p.1

/-- The value of a map's entries on a row: the sum of the terms'. -/
def value (column : Slice field.E) (entries : List Term) : E :=
  sumE (entries.map fun p ↦ termValue (rowOf column) (toTerm p))

theorem value_nil (column : Slice field.E) : value column [] = 0 := rfl

theorem value_cons (column : Slice field.E) (p : Term) (entries : List Term) :
    value column (p :: entries) = termValue (rowOf column) (toTerm p) + value column entries := by
  rw [value, List.map_cons, sumE_cons, value]

theorem value_append (column : Slice field.E) (l l' : List Term) :
    value column (l ++ l') = value column l + value column l' := by
  rw [value, List.map_append, sumE_append, value, value]

theorem bind_of_fail {α β : Type} {x : RustM α} {e : Error} (h : x = fail e) (k : α → RustM β) :
    (do let y ← x; k y) = fail e := by
  rw [h]
  exact Aeneas.Std.bind_fail _ _

/-- `s[i]` past the slice's end panics. -/
theorem slice_index_panic {T : Type} (s : Slice T) (i : Std.Usize) (h : s.length ≤ i.val) :
    Slice.index_usize s i = fail .panic := by
  have hn : s.val[i.val]? = none := List.getElem?_eq_none h
  simp [Slice.index_usize, hn]

/-! ## `Form::evaluate` -/

/-- **A term's loop**, from index `i`: the product of the coefficient so far and the columns
left, or a panic when one of them is past the row's end. -/
theorem term_loop (column : Slice field.E) (monomial : alloc.vec.Vec Std.Usize) (e : Std.Usize)
    (he : e.val = monomial.val.length) :
    ∀ (n : ℕ) (i : Std.Usize) (term : field.E), e.val - i.val = n → i.val ≤ e.val →
      ((∀ k ∈ monomial.val.drop i.val, k.val < column.length) →
        ∃ r, layout.Form.evaluate_loop0_loop0 { start := i, «end» := e } column monomial term =
            ok r ∧
          toE r = (monomial.val.drop i.val).foldl (fun acc k ↦ acc * rowOf column k.val)
            (toE term)) ∧
      (¬ (∀ k ∈ monomial.val.drop i.val, k.val < column.length) →
        layout.Form.evaluate_loop0_loop0 { start := i, «end» := e } column monomial term =
          fail .panic) := by
  intro n
  induction n with
  | zero =>
    intro i term hn hle
    have hdrop : monomial.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    refine ⟨fun _ ↦ ⟨term, ?_, rfl⟩, fun h ↦ absurd (by simp) h⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, term) term ?_
    show layout.Form.evaluate_loop0_loop0.body column monomial _ term = _
    unfold layout.Form.evaluate_loop0_loop0.body
    exact (bind_of_eq (Keccak256Proofs.range_next_ge i e (by omega)) _).trans rfl
  | succ n ih =>
    intro i term hn hle
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e (by omega)
    have hi : i.val < monomial.val.length := by omega
    obtain ⟨k, hk, hkv⟩ := Library.vec_index monomial i hi
    have hdrop : monomial.val.drop i.val = k :: monomial.val.drop i'.val := by
      rw [hi', ← List.getElem_cons_drop (h := hi)]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hkv)
    rw [hdrop]
    by_cases hin : k.val < column.length
    · obtain ⟨x, hx, hxv⟩ := Library.slice_index column k hin
      obtain ⟨term1, hterm1, hterm1v⟩ := E.mul_assign_spec term x
      have hstep : layout.Form.evaluate_loop0_loop0 { start := i, «end» := e } column monomial
          term = layout.Form.evaluate_loop0_loop0 { start := i', «end» := e } column monomial
            term1 := by
        refine Keccak256Proofs.Permutation.loop_cont _ (_, term) (_, term1) ?_
        show layout.Form.evaluate_loop0_loop0.body column monomial _ term = _
        unfold layout.Form.evaluate_loop0_loop0.body
        exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans ((bind_of_eq hx _).trans
          ((bind_of_eq hterm1 _).trans rfl)))
      have hrow : rowOf column k.val = toE x := by
        simp [rowOf, List.getD, hxv]
      obtain ⟨hfit, hunfit⟩ := ih i' term1 (by omega) (by omega)
      rw [hstep, List.foldl_cons, hrow, ← hterm1v]
      refine ⟨fun h ↦ hfit fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk'), fun h ↦ hunfit ?_⟩
      intro h'
      exact h (List.forall_mem_cons.2 ⟨hin, h'⟩)
    · refine ⟨fun h ↦ absurd (h k List.mem_cons_self) hin, fun _ ↦ ?_⟩
      unfold layout.Form.evaluate_loop0_loop0
      rw [loop.eq_def]
      show (do
        let r ← layout.Form.evaluate_loop0_loop0.body column monomial _ term
        _) = _
      refine bind_of_fail ?_ _
      unfold layout.Form.evaluate_loop0_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans
        (bind_of_fail (slice_index_panic column k (by omega)) _))

/-- **The loop over a map's entries**: the value so far plus the entries', or a panic when one
of them reads past the row's end. -/
theorem terms_loop (column : Slice field.E) :
    ∀ (l : List Term) (acc : field.E),
      (Fits column l → ∃ r, layout.Form.evaluate_loop0 { rest := l } column acc = ok r ∧
        toE r = toE acc + value column l) ∧
      (¬ Fits column l → layout.Form.evaluate_loop0 { rest := l } column acc = fail .panic) := by
  intro l
  induction l with
  | nil =>
    intro acc
    refine ⟨fun _ ↦ ⟨acc, ?_, by rw [value_nil, add_zero]⟩, fun h ↦ absurd (by simp [Fits]) h⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, acc) acc ?_
    show layout.Form.evaluate_loop0.body column _ acc = _
    unfold layout.Form.evaluate_loop0.body
    exact (bind_of_eq (v := (core.option.Option.None,
      ({ rest := [] } : alloc.collections.btree.map.Iter _ _))) rfl _).trans rfl
  | cons p l ih =>
    intro acc
    obtain ⟨monomial, c⟩ := p
    obtain ⟨hfit, hunfit⟩ := term_loop column monomial (Slice.len monomial) rfl _ 0#usize c rfl
      (by scalar_tac)
    rw [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at hfit hunfit
    by_cases hin : InRow column monomial
    · obtain ⟨term, hterm, htermv⟩ := hfit hin
      obtain ⟨acc1, hacc1, hacc1v⟩ := E.add_assign_spec acc term
      have hstep : layout.Form.evaluate_loop0 { rest := (monomial, c) :: l } column acc =
          layout.Form.evaluate_loop0 { rest := l } column acc1 := by
        refine Keccak256Proofs.Permutation.loop_cont _ (_, acc) (_, acc1) ?_
        show layout.Form.evaluate_loop0.body column _ acc = _
        unfold layout.Form.evaluate_loop0.body
        exact (bind_of_eq (v := (core.option.Option.Some (monomial, c),
            ({ rest := l } : alloc.collections.btree.map.Iter _ _))) rfl _).trans
          ((bind_of_eq (v := Slice.len monomial) rfl _).trans ((bind_of_eq hterm _).trans
          ((bind_of_eq hacc1 _).trans rfl)))
      obtain ⟨hfit', hunfit'⟩ := ih acc1
      have hval : toE acc1 + value column l = toE acc + value column ((monomial, c) :: l) := by
        rw [value_cons, hacc1v, htermv, termValue, toTerm, List.foldl_map]
        ring
      rw [hstep, ← hval]
      refine ⟨fun h ↦ hfit' fun q hq ↦ h q (List.mem_cons_of_mem _ hq), fun h ↦ hunfit' ?_⟩
      intro h'
      exact h (List.forall_mem_cons.2 ⟨hin, h'⟩)
    · refine ⟨fun h ↦ absurd (h _ List.mem_cons_self) hin, fun _ ↦ ?_⟩
      unfold layout.Form.evaluate_loop0
      rw [loop.eq_def]
      show (do
        let r ← layout.Form.evaluate_loop0.body column _ acc
        _) = _
      refine bind_of_fail ?_ _
      unfold layout.Form.evaluate_loop0.body
      exact (bind_of_eq (v := (core.option.Option.Some (monomial, c),
          ({ rest := l } : alloc.collections.btree.map.Iter _ _))) rfl _).trans
        ((bind_of_eq (v := Slice.len monomial) rfl _).trans (bind_of_fail (hunfit hin) _))

theorem into_iter_eq (f : layout.Form) :
    alloc.SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone f.terms = ok { rest := f.terms.entries } :=
  rfl

/-- **`Form::evaluate`** on a row that holds every column the form reads: the value of its
entries. -/
theorem evaluate_fits (f : layout.Form) (column : Slice field.E) (h : Fits column f.terms.entries) :
    ∃ e, layout.Form.evaluate f column = ok e ∧ toE e = value column f.terms.entries := by
  obtain ⟨z, hz, hzv⟩ := E.ZERO_spec
  obtain ⟨e, he, hev⟩ := (terms_loop column f.terms.entries z).1 h
  exact ⟨e, (bind_of_eq hz _).trans ((bind_of_eq (into_iter_eq f) _).trans he),
    by rw [hev, hzv, zero_add]⟩

/-- **`Form::evaluate`** on a row too short for a term of the form: a panic. -/
theorem evaluate_unfit (f : layout.Form) (column : Slice field.E)
    (h : ¬ Fits column f.terms.entries) : layout.Form.evaluate f column = fail .panic := by
  obtain ⟨z, hz, -⟩ := E.ZERO_spec
  exact (bind_of_eq hz _).trans ((bind_of_eq (into_iter_eq f) _).trans
    ((terms_loop column f.terms.entries z).2 h))

/-- `Form::evaluate` returns only on a row that holds every column the form reads, and then the
value of its entries. -/
theorem evaluate_ok {f : layout.Form} {column : Slice field.E} {e : field.E}
    (h : layout.Form.evaluate f column = ok e) :
    Fits column f.terms.entries ∧ toE e = value column f.terms.entries := by
  by_cases hfit : Fits column f.terms.entries
  · obtain ⟨e', he', hev'⟩ := evaluate_fits f column hfit
    obtain rfl : e' = e := by
      rw [he'] at h
      exact RustM.ok_injective h
    exact ⟨hfit, hev'⟩
  · rw [evaluate_unfit f column hfit] at h
    exact absurd h fail_not_ok

/-- **A Rust form whose entries are a statement's form's terms stands for it**, over rows that
hold the columns the terms read. -/
theorem FormRep.of_terms {width : ℕ} {f : layout.Form} {F : Form}
    (hF : f.terms.entries.map toTerm = F.terms)
    (hw : ∀ p ∈ f.terms.entries, ∀ k ∈ p.1.val, k.val < width) : FormRep width f F := by
  intro evaluations he
  obtain ⟨e, hev, hval⟩ := evaluate_fits f evaluations fun p hp k hk ↦
    (hw p hp k hk).trans_le he
  exact ⟨e, hev, by rw [hval, Bus.evaluate_eq, ← hF, List.map_map]; rfl⟩

/-! ## `Form::add_scaled` -/

/-- Two monomials that Rust's order calls equal are equal. -/
theorem cmp_lists_spec : ∀ a b : List Std.Usize,
    ∃ o, alloc.vec.Vec.Insts.CoreCmpOrd.cmp_lists core.Usize.Insts.CoreCmpOrd a b = ok o ∧
      (o = .Equal → a = b)
  | [], [] => ⟨.Equal, rfl, fun _ ↦ rfl⟩
  | [], _ :: _ => ⟨.Less, rfl, fun h ↦ nomatch h⟩
  | _ :: _, [] => ⟨.Greater, rfl, fun h ↦ nomatch h⟩
  | x :: a, y :: b => by
    obtain ⟨o, ho, hov⟩ := cmp_lists_spec a b
    unfold alloc.vec.Vec.Insts.CoreCmpOrd.cmp_lists
    rcases Nat.lt_trichotomy x.val y.val with h | h | h
    · have hc : core.Usize.Insts.CoreCmpOrd.cmp x y = ok .Less := by
        simp [core.Usize.Insts.CoreCmpOrd, core.mkUOrd, Nat.compare_eq_lt.2 h]
      exact ⟨.Less, (bind_of_eq hc _).trans rfl, fun h ↦ nomatch h⟩
    · have hc : core.Usize.Insts.CoreCmpOrd.cmp x y = ok .Equal := by
        simp [core.Usize.Insts.CoreCmpOrd, core.mkUOrd, Nat.compare_eq_eq.2 h]
      exact ⟨o, (bind_of_eq hc _).trans ho, fun h' ↦ by rw [hov h', UScalar.eq_of_val_eq h]⟩
    · have hc : core.Usize.Insts.CoreCmpOrd.cmp x y = ok .Greater := by
        simp [core.Usize.Insts.CoreCmpOrd, core.mkUOrd, Nat.compare_eq_gt.2 h]
      exact ⟨.Greater, (bind_of_eq hc _).trans rfl, fun h ↦ nomatch h⟩

/-- **The search `BTreeMap::entry` makes**: it cuts the entries in three, whatever their order,
and the entry it finds, if any, has the key searched. -/
theorem split_spec (key : alloc.vec.Vec Std.Usize) : ∀ entries : List Term,
    ∃ below found above,
      alloc.collections.btree.map.BTreeMap.split
        (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global core.Usize.Insts.CoreCmpOrd) key
        entries = ok (below, found, above) ∧
      entries = below ++ found.toList ++ above ∧ ∀ p, found = some p → p.1 = key
  | [] => ⟨[], none, [], rfl, rfl, fun _ h ↦ nomatch h⟩
  | (k, v) :: rest => by
    obtain ⟨below, found, above, hsplit, hrest, hfound⟩ := split_spec key rest
    obtain ⟨o, ho, hov⟩ := cmp_lists_spec key.val k.val
    have ho' : (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
        core.Usize.Insts.CoreCmpOrd).cmp key k = ok o := ho
    unfold alloc.collections.btree.map.BTreeMap.split
    cases o with
    | Less => exact ⟨[], none, (k, v) :: rest, (bind_of_eq ho' _).trans rfl, rfl,
        fun _ h ↦ nomatch h⟩
    | Equal =>
      refine ⟨[], some (k, v), rest, (bind_of_eq ho' _).trans rfl, rfl, fun p hp ↦ ?_⟩
      obtain rfl := Option.some.inj hp
      exact (Slice.ext _ _ (hov rfl)).symm
    | Greater =>
      refine ⟨(k, v) :: below, found, above,
        (bind_of_eq ho' _).trans ((bind_of_eq hsplit _).trans rfl), ?_, hfound⟩
      rw [hrest]
      rfl

/-- **One step of `Form::add_scaled`**: the entry of the term's monomial, or a new one, takes
`weight` times the term's coefficient more. -/
theorem add_term_spec (weight : field.E) (self : layout.Form) (monomial : alloc.vec.Vec Std.Usize)
    (coefficient : field.E) (rest : List Term) :
    ∃ c, layout.Form.add_scaled_loop.body weight { rest := (monomial, coefficient) :: rest } self =
        ok (.cont ({ rest := rest }, c)) ∧
      (∀ column, Fits column self.terms.entries → InRow column monomial →
        Fits column c.terms.entries) ∧
      ∀ column, value column c.terms.entries = value column self.terms.entries +
        toE weight * termValue (rowOf column) (toTerm (monomial, coefficient)) := by
  obtain ⟨v, hv, hvv⟩ := Bus.vec_clone_rel core.Usize.Insts.CoreCloneClone Eq
    (fun x ↦ ⟨x, rfl, rfl⟩) monomial
  obtain rfl : monomial = v := Slice.ext _ _ (by rwa [List.forall₂_eq_eq_eq] at hvv)
  obtain ⟨below, found, above, hsplit, hentries, hfound⟩ := split_spec monomial self.terms.entries
  obtain ⟨e2, he2, he2v⟩ := E.mul_spec weight coefficient
  obtain ⟨d, hd, hdv⟩ := E.default_spec
  -- the value the entry holds before the step, and the key it is kept under
  obtain ⟨key, old, hkey, hor⟩ : ∃ (key : alloc.vec.Vec Std.Usize) (old : field.E),
      key = monomial ∧ (found = some (key, old) ∨ (found = none ∧ old = d)) := by
    cases found with
    | some p => exact ⟨p.1, p.2, hfound p rfl, .inl rfl⟩
    | none => exact ⟨monomial, d, rfl, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨e3, he3, he3v⟩ := E.add_assign_spec old e2
  refine ⟨{ terms := { entries := below ++ [(key, e3)] ++ above } }, ?_, ?_, ?_⟩
  · unfold layout.Form.add_scaled_loop.body
    refine (bind_of_eq (v := (core.option.Option.Some (monomial, coefficient),
      ({ rest := rest } : alloc.collections.btree.map.Iter _ _))) rfl _).trans
      ((bind_of_eq hv _).trans ?_)
    have hentry : alloc.collections.btree.map.BTreeMap.entry
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global core.Usize.Insts.CoreCmpOrd)
        self.terms monomial =
        ok ({ below := below, key := monomial, occupied := found, above := above },
          fun entry ↦ { entries := entry.below ++ entry.occupied.toList ++ entry.above }) :=
      (bind_of_eq hsplit _).trans rfl
    refine (bind_of_eq hentry _).trans ?_
    have hdefault : alloc.collections.btree.map.entry.Entry.or_default
        (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global core.Usize.Insts.CoreCmpOrd)
        field.E.Insts.CoreDefaultDefault alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        ({ below := below, key := monomial, occupied := found, above := above } :
          alloc.collections.btree.map.entry.Entry _ _ alloc.alloc.Global) =
        ok (old, fun value ↦
          { below := below, key := monomial, occupied := some (key, value), above := above }) := by
      rcases hor with rfl | ⟨rfl, rfl⟩
      · rfl
      · rw [hkey]
        exact (bind_of_eq hd _).trans rfl
    exact (bind_of_eq hdefault _).trans ((bind_of_eq he2 _).trans ((bind_of_eq he3 _).trans rfl))
  · intro column hself hin p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rw [hentries] at hself
    rcases hp with (hp | rfl) | hp
    · exact hself p (by simp [hp])
    · rw [hkey]; exact hin
    · exact hself p (by simp [hp])
  · intro column
    have hnew : termValue (rowOf column) (toTerm (key, e3)) =
        termValue (rowOf column) (toTerm (key, old)) +
          toE weight * termValue (rowOf column) (toTerm (monomial, coefficient)) := by
      rw [toTerm, toTerm, toTerm, he3v, he2v, Bus.termValue_add, Bus.termValue_mul, hkey]
    rw [hentries]
    simp only [value_append, value_cons, value_nil, hnew]
    rcases hor with rfl | ⟨rfl, rfl⟩
    · simp only [Option.toList, value_cons, value_nil]
      ring
    · have hz : termValue (rowOf column) (toTerm (key, old)) = 0 := by
        have h0 := Bus.termValue_mul (rowOf column) (key.val.map (·.val)) 0 0
        rw [zero_mul] at h0
        rw [zero_mul] at h0
        rw [toTerm, hdv]
        exact h0
      simp only [Option.toList, value_nil, hz]
      ring

/-- **`Form::add_scaled`'s loop** over the terms left to add. -/
theorem add_scaled_loop_spec (weight : field.E) : ∀ (l : List Term) (self : layout.Form),
    ∃ c, layout.Form.add_scaled_loop { rest := l } self weight = ok c ∧
      (∀ column, Fits column self.terms.entries → Fits column l →
        Fits column c.terms.entries) ∧
      ∀ column, value column c.terms.entries = value column self.terms.entries +
        toE weight * value column l
  | [], self => by
    refine ⟨self, ?_, fun _ h _ ↦ h, fun _ ↦ by rw [value_nil, mul_zero, add_zero]⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, self) self ?_
    show layout.Form.add_scaled_loop.body weight _ self = _
    unfold layout.Form.add_scaled_loop.body
    exact (bind_of_eq (v := (core.option.Option.None,
      ({ rest := [] } : alloc.collections.btree.map.Iter _ _))) rfl _).trans rfl
  | (monomial, coefficient) :: l, self => by
    obtain ⟨c1, hc1, hfit1, hval1⟩ := add_term_spec weight self monomial coefficient l
    obtain ⟨c, hc, hfit, hval⟩ := add_scaled_loop_spec weight l c1
    refine ⟨c, ?_, fun column hself hl ↦ ?_, fun column ↦ ?_⟩
    · exact (Keccak256Proofs.Permutation.loop_cont _ (_, self) (_, c1) hc1).trans hc
    · exact hfit column (hfit1 column hself (hl _ List.mem_cons_self))
        fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    · rw [hval, hval1, value_cons]
      ring

/-- **`Form::add_scaled`** returns on every pair of forms: a form that fits the rows both fit,
whose value is the first's plus `weight` times the second's. -/
theorem add_scaled_spec (a b : layout.Form) (weight : field.E) :
    ∃ c, layout.Form.add_scaled a b weight = ok c ∧
      (∀ column, Fits column a.terms.entries → Fits column b.terms.entries →
        Fits column c.terms.entries) ∧
      ∀ column, value column c.terms.entries = value column a.terms.entries +
        toE weight * value column b.terms.entries := by
  obtain ⟨c, hc, h⟩ := add_scaled_loop_spec weight b.terms.entries a
  exact ⟨c, (bind_of_eq (into_iter_eq b) _).trans hc, h⟩

/-! ## The forms of one term -/

/-- **`Form::term`**: the map of the one entry. -/
theorem term_spec (monomial : alloc.vec.Vec Std.Usize) (coefficient : field.E) :
    ∃ f, layout.Form.term monomial coefficient = ok f ∧
      f.terms.entries = [(monomial, coefficient)] := by
  refine ⟨{ terms := { entries := [(monomial, coefficient)] } }, ?_, rfl⟩
  unfold layout.Form.term
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreConvertFromArrayPairN.from
  simp [Array.make, alloc.collections.btree.map.BTreeMap.split]

/-- **`constant(value)`**: the statement's `Form.const`. -/
theorem constant_spec (c : field.E) :
    ∃ f monomial, layout.constant c = ok f ∧ f.terms.entries = [(monomial, c)] ∧
      monomial.val = [] := by
  obtain ⟨v, hv, hvv⟩ := Loops.vec_new Std.Usize
  obtain ⟨f, hf, hfv⟩ := term_spec v c
  exact ⟨f, v, (bind_of_eq hv _).trans hf, hfv, hvv⟩

/-- **`col(index, exponent)`**: the statement's `Form.col`, over rows that hold the column. -/
theorem col_pow_spec (index : Std.Usize) (exponent : Std.U64) (width : ℕ) (h : index.val < width) :
    ∃ f, layout.col index exponent = ok f ∧
      FormRep width f (Form.col index.val exponent.val) := by
  obtain ⟨e, he, hev⟩ := gpow_spec exponent
  obtain ⟨f, hf, hfv⟩ := term_spec (Array.make 1#usize [index] : Array Std.Usize 1#usize).to_slice e
  refine ⟨f, ?_, FormRep.of_terms (by rw [hfv]; simp [toTerm, hev, Form.col]) ?_⟩
  · unfold layout.col
    exact (bind_of_eq (v := (Array.make 1#usize [index] : Array Std.Usize 1#usize).to_slice) rfl
      _).trans ((bind_of_eq (Whir.into_vec_ok _) _).trans ((bind_of_eq he _).trans hf))
  · rw [hfv]
    rintro p hp k hk
    obtain rfl := List.mem_singleton.1 hp
    obtain rfl : k = index := List.mem_singleton.1 hk
    exact h

/-- **`col(index, 0)`**: the statement's `Form.col index`, over rows that hold the column. -/
theorem col_spec (index : Std.Usize) (width : ℕ) (h : index.val < width) :
    ∃ f, layout.col index 0#u64 = ok f ∧ FormRep width f (Form.col index.val) :=
  col_pow_spec index 0#u64 width h

/-- **`prod(a, b, exponent)`**: the statement's `Form.prod`, over rows that hold both columns. -/
theorem prod_spec (a b : Std.Usize) (exponent : Std.U64) (width : ℕ) (ha : a.val < width)
    (hb : b.val < width) :
    ∃ f, layout.prod a b exponent = ok f ∧
      FormRep width f (Form.prod a.val b.val exponent.val) := by
  obtain ⟨m, hm, hmv⟩ := usize_max a b
  obtain ⟨e, he, hev⟩ := gpow_spec exponent
  obtain ⟨f, hf, hfv⟩ := term_spec
    (Array.make 2#usize [if a.val ≤ b.val then a else b, m] : Array Std.Usize 2#usize).to_slice e
  have hmin : (if a.val ≤ b.val then a else b).val = min a.val b.val := by
    split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (by omega)).symm
  refine ⟨f, ?_, FormRep.of_terms (by rw [hfv]; simp [toTerm, hev, Form.prod, hmin, hmv]) ?_⟩
  · unfold layout.prod
    exact (bind_of_eq (Keccak256Proofs.Hasher.usize_min a b) _).trans ((bind_of_eq hm _).trans
      ((bind_of_eq (v := (Array.make 2#usize [if a.val ≤ b.val then a else b, m] :
        Array Std.Usize 2#usize).to_slice) rfl _).trans
      ((bind_of_eq (Whir.into_vec_ok _) _).trans ((bind_of_eq he _).trans hf))))
  · rw [hfv]
    rintro p hp k hk
    obtain rfl := List.mem_singleton.1 hp
    have hk' : k = (if a.val ≤ b.val then a else b) ∨ k = m := by simpa using hk
    rcases hk' with rfl | rfl
    · rw [hmin]; omega
    · rw [hmv]; omega

/-! ## What the bus assumes -/

/-- `BTreeMap::clone` of a form's map: the same entries. -/
theorem clone_spec (f : layout.Form) : layout.Form.Insts.CoreCloneClone.clone f = ok f := by
  have hkey : ∀ m : alloc.vec.Vec Std.Usize,
      alloc.vec.Vec.Insts.CoreCloneClone.clone core.Usize.Insts.CoreCloneClone m = ok m := by
    intro m
    obtain ⟨v, hv, hvv⟩ := Bus.vec_clone_rel core.Usize.Insts.CoreCloneClone Eq
      (fun x ↦ ⟨x, rfl, rfl⟩) m
    obtain rfl : m = v := Slice.ext _ _ (by rwa [List.forall₂_eq_eq_eq] at hvv)
    exact hv
  have hentries := Keccak256Proofs.mapM_ok_id (fun p : Term ↦ (do
      let key ← alloc.vec.Vec.Insts.CoreCloneClone.clone core.Usize.Insts.CoreCloneClone p.1
      let value ← field.E.Insts.CoreCloneClone.clone p.2
      ok (key, value) : RustM Term))
    (fun p ↦ (bind_of_eq (hkey p.1) _).trans ((bind_of_eq (E.clone_spec p.2) _).trans rfl))
    f.terms.entries
  have hmap : alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
      (alloc.vec.Vec.Insts.CoreCloneClone core.Usize.Insts.CoreCloneClone)
      field.E.Insts.CoreCloneClone alloc.alloc.Global.Insts.CoreAllocAllocatorClone f.terms =
      ok f.terms := (bind_of_eq hentries _).trans rfl
  exact (bind_of_eq hmap _).trans rfl

/-- **The operations that build and evaluate a Rust form** are what the bus assumes of them. -/
theorem form_ops : FormOps where
  default := ⟨{ terms := { entries := [] } },
    (bind_of_eq (v := ({ entries := [] } : alloc.collections.btree.map.BTreeMap
      (alloc.vec.Vec Std.Usize) field.E alloc.alloc.Global)) rfl _).trans rfl, fun evaluations ↦
    evaluate_fits _ evaluations fun _ h ↦ nomatch h⟩
  clone f := ⟨f, clone_spec f, fun _ ↦ rfl⟩
  constant c := by
    obtain ⟨f, monomial, hf, hfv, hm⟩ := constant_spec c
    refine ⟨f, hf, fun evaluations ↦ ?_⟩
    obtain ⟨e, he, hev⟩ := evaluate_fits f evaluations (by
      rw [hfv]
      rintro p hp k hk
      obtain rfl := List.mem_singleton.1 hp
      rw [hm] at hk
      exact nomatch hk)
    exact ⟨e, he, by rw [hev, hfv, value_cons, value_nil, add_zero, toTerm, hm]; rfl⟩
  add_scaled a b weight := by
    obtain ⟨c, hc, hfit, hval⟩ := add_scaled_spec a b weight
    refine ⟨c, hc, fun evaluations ea eb hea heb ↦ ?_⟩
    obtain ⟨hfa, hva⟩ := evaluate_ok hea
    obtain ⟨hfb, hvb⟩ := evaluate_ok heb
    obtain ⟨ec, hec, hecv⟩ := evaluate_fits c evaluations (hfit evaluations hfa hfb)
    exact ⟨ec, hec, by rw [hecv, hval, hva, hvb]⟩

end VerifierProofs.Layout
