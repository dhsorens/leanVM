import VerifierProofs.Bus.Defs
import VerifierProofs.Multilinear.Ring

/-!
# Forms: what the statement's operations evaluate to, and what `FormOps` gives of the Rust's

The statement's `Form.addScaled` evaluates to the sum it names (`evaluate_addScaled`), so the
Rust's operations, which `FormOps` describes by their evaluations, build forms that stand for the
statement's (`FormRep.default`, `FormRep.constant`, `FormRep.add_scaled`, `FormRep.clone`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.Bus

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The statement's forms -/

theorem sumE_foldl (init : E) (l : List E) : l.foldl (· + ·) init = init + sumE l := by
  induction l generalizing init with
  | nil => simp [sumE]
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    show _ = init + List.foldl (· + ·) (0 + a) l
    rw [ih (0 + a)]; ring

theorem sumE_nil : sumE [] = 0 := rfl

theorem sumE_cons (a : E) (l : List E) : sumE (a :: l) = a + sumE l := by
  rw [sumE, List.foldl_cons, sumE_foldl]; ring

theorem sumE_append (l l' : List E) : sumE (l ++ l') = sumE l + sumE l' := by
  induction l with
  | nil => simp [sumE_nil]
  | cons a l ih => rw [List.cons_append, sumE_cons, sumE_cons, ih]; ring

/-- A term's value on a row: its coefficient times its columns. -/
def termValue (column : ℕ → E) (t : List ℕ × E) : E := t.1.foldl (fun acc i ↦ acc * column i) t.2

theorem evaluate_eq (F : Form) (column : ℕ → E) :
    F.evaluate column = sumE (F.terms.map (termValue column)) := rfl

theorem termValue_mul (column : ℕ → E) (m : List ℕ) (c d : E) :
    termValue column (m, c * d) = c * termValue column (m, d) := by
  simp only [termValue]
  induction m generalizing d with
  | nil => rfl
  | cons i m ih => rw [List.foldl_cons, List.foldl_cons, mul_assoc, ih]

theorem termValue_add (column : ℕ → E) (m : List ℕ) (c d : E) :
    termValue column (m, c + d) = termValue column (m, c) + termValue column (m, d) := by
  simp only [termValue]
  induction m generalizing c d with
  | nil => rfl
  | cons i m ih => rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, add_mul, ih]

theorem sumE_addTerm (column : ℕ → E) (terms : List (List ℕ × E)) (m : List ℕ) (c : E) :
    sumE ((addTerm terms m c).map (termValue column)) =
      sumE (terms.map (termValue column)) + termValue column (m, c) := by
  induction terms with
  | nil => simp [addTerm, sumE_cons, sumE_nil]
  | cons t terms ih =>
    obtain ⟨m', c'⟩ := t
    rw [addTerm]
    split_ifs with hm
    · subst hm
      rw [List.map_cons, List.map_cons, sumE_cons, sumE_cons, termValue_add]; ring
    · rw [List.map_cons, List.map_cons, sumE_cons, sumE_cons, ih]; ring

/-- The empty form is zero. -/
theorem evaluate_empty (column : ℕ → E) : ({} : Form).evaluate column = 0 := rfl

/-- A constant form is its constant. -/
theorem evaluate_const (value : E) (column : ℕ → E) : (Form.const value).evaluate column = value := by
  simp [evaluate_eq, Form.const, sumE_cons, sumE_nil, termValue]

/-- **`Form.addScaled` adds `weight` times the other form.** -/
theorem evaluate_addScaled (F G : Form) (weight : E) (column : ℕ → E) :
    (F.addScaled G weight).evaluate column = F.evaluate column + weight * G.evaluate column := by
  obtain ⟨terms⟩ := F
  obtain ⟨others⟩ := G
  simp only [evaluate_eq, Form.addScaled]
  induction others generalizing terms with
  | nil => simp [sumE_nil]
  | cons t others ih =>
    rw [List.foldl_cons, ih, sumE_addTerm, List.map_cons, sumE_cons, termValue_mul]; ring

/-! ## The Rust's forms -/

/-- A form over rows of `width` columns is one over wider rows. -/
theorem FormRep.mono {width width' : ℕ} {f : layout.Form} {F : Form} (h : FormRep width f F)
    (hw : width ≤ width') : FormRep width' f F :=
  fun evaluations he ↦ h evaluations (hw.trans he)

/-- `Form::default()` stands for the statement's empty form. -/
theorem FormRep.default (ops : FormOps) :
    ∃ f, layout.Form.Insts.CoreDefaultDefault.default = ok f ∧ ∀ width, FormRep width f {} := by
  obtain ⟨f, hf, hev⟩ := ops.default
  exact ⟨f, hf, fun _ evaluations _ ↦ hev evaluations⟩

/-- `Form::clone` returns a form standing for what the one cloned stands for. -/
theorem FormRep.clone (ops : FormOps) (f : layout.Form) :
    ∃ f', layout.Form.Insts.CoreCloneClone.clone f = ok f' ∧
      ∀ width F, FormRep width f F → FormRep width f' F := by
  obtain ⟨f', hf', hev⟩ := ops.clone f
  exact ⟨f', hf', fun _ _ h evaluations he ↦ by rw [hev]; exact h evaluations he⟩

/-- `constant(value)` stands for the statement's `Form.const`. -/
theorem FormRep.constant (ops : FormOps) (value : field.E) :
    ∃ f, layout.constant value = ok f ∧ ∀ width, FormRep width f (Form.const (toE value)) := by
  obtain ⟨f, hf, hev⟩ := ops.constant value
  refine ⟨f, hf, fun _ evaluations _ ↦ ?_⟩
  obtain ⟨e, he, hev⟩ := hev evaluations
  exact ⟨e, he, by rw [hev, evaluate_const]⟩

/-- `a.add_scaled(&b, weight)` stands for the statement's `Form.addScaled`. -/
theorem FormRep.add_scaled (ops : FormOps) {width : ℕ} {a b : layout.Form} {A B : Form}
    (weight : field.E) (ha : FormRep width a A) (hb : FormRep width b B) :
    ∃ c, layout.Form.add_scaled a b weight = ok c ∧
      FormRep width c (A.addScaled B (toE weight)) := by
  obtain ⟨c, hc, hev⟩ := ops.add_scaled a b weight
  refine ⟨c, hc, fun evaluations he ↦ ?_⟩
  obtain ⟨ea, hea, heav⟩ := ha evaluations he
  obtain ⟨eb, heb, hebv⟩ := hb evaluations he
  obtain ⟨ec, hec, hecv⟩ := hev evaluations ea eb hea heb
  exact ⟨ec, hec, by rw [hecv, heav, hebv, evaluate_addScaled]⟩

end VerifierProofs.Bus
