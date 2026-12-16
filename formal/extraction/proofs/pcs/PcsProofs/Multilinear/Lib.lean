import PcsProofs.Field
import PcsProofs.PoolSpec
import PcsProofs.Multilinear.Tables

/-!
# What the multilinear helpers' proofs share

How a Rust table is read entry by entry (`tableE_getD`), two tables equal by their entries
(`array_ext_getD`), and the pool's two entry points for tasks specified by a relation in place
of a function: `map_collect_rel`, and `map_reduce_sum` for a sum in `F192`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_primitives

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## Tables -/

/-- An entry of a Rust table, read as the statement's. -/
theorem tableE_getD (l : List F192) (i : ℕ) (x : F192) (h : l[i]? = some x) :
    (tableE l).getD i 0 = toE x := by
  simp [tableE, es, Array.getD_eq_getD_getElem?, h]

/-- An entry of a Rust table past its end. -/
theorem tableE_getD_none (l : List F192) (i : ℕ) (h : l.length ≤ i) : (tableE l).getD i 0 = 0 := by
  simp [tableE, es, Array.getD_eq_getD_getElem?, h]

/-- An entry of a Rust table with one entry replaced. -/
theorem tableE_set_getD (l : List F192) (a : ℕ) (x : F192) (j : ℕ) (ha : a < l.length) :
    (tableE (l.set a x)).getD j 0 = if j = a then toE x else (tableE l).getD j 0 := by
  by_cases h : j = a
  · subst h
    simp [tableE, es, Array.getD_eq_getD_getElem?, ha]
  · simp [tableE, es, Array.getD_eq_getD_getElem?, h, Ne.symm h]

/-- Two tables of one size with the same entries are equal. -/
theorem array_ext_getD (a b : Array E) (hs : a.size = b.size)
    (h : ∀ j, j < a.size → a.getD j 0 = b.getD j 0) : a = b := by
  refine Array.ext hs fun j hj hj' ↦ ?_
  have := h j hj
  simpa [Array.getD_eq_getD_getElem?, hj, hj'] using this

/-- A Rust `F192` is determined by the element it stands for. -/
theorem toE_inj {a b : F192} (h : toE a = toE b) : a = b := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have h0 : VerifierProofs.toK a0 = VerifierProofs.toK b0 := congrArg E.c0 h
  have h1 : VerifierProofs.toK a1 = VerifierProofs.toK b1 := congrArg E.c1 h
  have h2 : VerifierProofs.toK a2 = VerifierProofs.toK b2 := congrArg E.c2 h
  rw [VerifierProofs.toK_inj.mp h0, VerifierProofs.toK_inj.mp h1, VerifierProofs.toK_inj.mp h2]

/-! ## The pool -/

/-- A `usize` below another, of a given value. -/
theorem usize_of_lt (n : Std.Usize) (k : ℕ) (hk : k < n.val) : ∃ i : Std.Usize, i.val = k :=
  ⟨Usize.ofNatCore k (lt_trans hk n.hBounds), rfl⟩

/-- **`map_collect`, for tasks specified by a relation**: entry `k` is a value the task `k`
may return. -/
theorem map_collect_rel {T F : Type} [Inhabited T] (inst : core.ops.function.Fn F Std.Usize T)
    (n : Std.Usize) (f : F) (P : ℕ → T → Prop)
    (h : ∀ i : Std.Usize, i.val < n.val → ∃ y, inst.call f i = ok y ∧ P i.val y) :
    ∃ v, stable_parallel.map_collect inst n f = ok v ∧ v.val.length = n.val ∧
      ∀ k, k < n.val → ∃ y, v.val[k]? = some y ∧ P k y := by
  have h' : ∀ k, k < n.val →
      ∃ y, (∀ i : Std.Usize, i.val = k → inst.call f i = ok y) ∧ P k y := by
    intro k hk
    obtain ⟨i, rfl⟩ := usize_of_lt n k hk
    obtain ⟨y, hy, hP⟩ := h i hk
    refine ⟨y, fun i' hi' ↦ ?_, hP⟩
    rw [(UScalar.eq_equiv _ _).2 hi']
    exact hy
  choose g hg using h'
  obtain ⟨v, hv, hvv⟩ := Pool.map_collect_spec inst n f
    (fun k ↦ if hk : k < n.val then g k hk else default) fun i hi ↦ by
      rw [dite_eq_left hi]
      exact (hg i.val hi).1 i rfl
  refine ⟨v, hv, by simp [hvv], fun k hk ↦ ⟨g k hk, ?_, (hg k hk).2⟩⟩
  simp [hvv, hk]

/-- The limbs' XOR, `F192`'s sum as a total operation. -/
def xor3 (a b : F192) : F192 := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩

theorem toE_xor3 (a b : F192) : toE (xor3 a b) = toE a + toE b := rfl

/-- A left fold of `xor3` stands for the sum. -/
theorem toE_foldl_xor3 (g : ℕ → F192) (l : List ℕ) : ∀ e : F192,
    toE (l.foldl (fun acc i ↦ xor3 acc (g i)) e) =
      l.foldl (fun acc i ↦ acc + toE (g i)) (toE e) := by
  induction l with
  | nil => intro e; rfl
  | cons a l ih => intro e; rw [List.foldl_cons, List.foldl_cons, ih, toE_xor3]

/-- **`map_reduce` under `F192`'s sum from zero, for tasks specified by what they stand for**:
the sum of the tasks' values. -/
theorem map_reduce_sum {M : Type} (instM : core.ops.function.Fn M Std.Usize F192) (n : Std.Usize)
    (map : M) (P : ℕ → E)
    (h : ∀ i : Std.Usize, i.val < n.val → ∃ y, instM.call map i = ok y ∧ toE y = P i.val) :
    ∃ y, stable_parallel.map_reduce
        multilinear.mle_eval_par.closure_1.Insts.CoreOpsFunctionFnOnceTupleF192 instM
        multilinear.mle_eval_par.closure_2.Insts.CoreOpsFunctionFnPairF192F192F192 n () map () =
          ok y ∧ toE y = ∑ i ∈ Finset.range n.val, P i := by
  have h' : ∀ k, k < n.val →
      ∃ y, (∀ i : Std.Usize, i.val = k → instM.call map i = ok y) ∧ toE y = P k := by
    intro k hk
    obtain ⟨i, rfl⟩ := usize_of_lt n k hk
    obtain ⟨y, hy, hP⟩ := h i hk
    refine ⟨y, fun i' hi' ↦ ?_, hP⟩
    rw [(UScalar.eq_equiv _ _).2 hi']
    exact hy
  choose g hg using h'
  have hred := Pool.map_reduce_spec
    multilinear.mle_eval_par.closure_1.Insts.CoreOpsFunctionFnOnceTupleF192 instM
    multilinear.mle_eval_par.closure_2.Insts.CoreOpsFunctionFnPairF192F192F192 n () map ()
    ⟨0#u64, 0#u64, 0#u64⟩ (fun k ↦ if hk : k < n.val then g k hk else default) xor3
    Field.zero_eq
    (fun i hi ↦ by
      rw [dite_eq_left hi]
      exact (hg i.val hi).1 i rfl)
    (fun a b ↦ Field.add_eq a b)
    (fun a b c ↦ toE_inj (by rw [toE_xor3, toE_xor3, toE_xor3, toE_xor3, add_assoc]))
    (fun a b ↦ toE_inj (by rw [toE_xor3, toE_xor3, add_comm]))
    (fun a ↦ toE_inj (by
      rw [toE_xor3]
      exact zero_add _))
  refine ⟨_, hred, ?_⟩
  rw [toE_foldl_xor3, foldl_range_add]
  refine (zero_add _).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk' : k < n.val := Finset.mem_range.1 hk
  rw [dite_eq_left hk']
  exact (hg k hk').2

end PcsProofs.Multilinear
