import PcsProofs.Basis.Feed

/-!
# `Projection::new` and the blocks fed

A new `Projection` has no block fed. `project_range` feeds it the blocks of its range in order.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `clone` of an option, for a `Clone` that returns its argument. -/
theorem option_clone {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x)
    (o : Option T) : core.option.Option.Insts.CoreCloneClone.clone inst o = ok o := by
  cases o with
  | none => rfl
  | some a => exact (Keccak256Proofs.bind_of_eq (hc a) _).trans rfl

/-- **A new `Projection` has no block fed.** -/
theorem proj_new (terms : stack_open.basis.Terms) (blocks : core.ops.range.Range Std.Usize)
    (Wd : ℕ → Array F64 64#usize) (hbe : blocks.start.val ≤ blocks.«end».val)
    (hfit : terms.patterns.val.length * (blocks.«end».val - blocks.start.val) ≤ Usize.max) :
    ∃ P, stack_open.basis.Projection.new terms blocks = ok P ∧
      ProjInv terms blocks.start.val blocks.«end».val Wd blocks.start.val P := by
  obtain ⟨v, hv, hvv⟩ := VerifierProofs.Library.from_elem
    (core.option.Option.Insts.CoreCloneClone
      stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone)
    (option_clone _ fun _ ↦ rfl) none (Slice.len terms.patterns)
  obtain ⟨v1, hv1, hv1v⟩ := VerifierProofs.Library.from_elem
    (core.option.Option.Insts.CoreCloneClone (core.Array.Insts.CoreCloneClone 8#usize
      stable_primitives.field.lanes.portable.F192x8.Insts.CoreCloneClone))
    (option_clone _ fun a ↦ Keccak256Proofs.array_clone _ (fun _ ↦ rfl) a) none
    (Slice.len terms.rings)
  obtain ⟨i, hi, hiv⟩ := range_len blocks hbe
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul (Slice.len terms.patterns) i (by
    rw [hiv]
    exact hfit)
  obtain ⟨v2, hv2, hv2v⟩ := VerifierProofs.Library.from_elem
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    ⟨0#u64, 0#u64, 0#u64⟩ i1
  obtain ⟨v3, hv3, hv3v⟩ := VerifierProofs.Library.from_elem
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    ⟨0#u64, 0#u64, 0#u64⟩ (Slice.len terms.rings)
  obtain ⟨a, ha, hav⟩ := acc_zero_entries
  obtain ⟨a1, ha1, ha1v⟩ := Keccak256Proofs.array_repeat 8#usize
    stable_primitives.field.lanes.portable.Acc8.Insts.CoreCloneClone (fun _ ↦ rfl) a
  obtain ⟨v4, hv4, hv4v⟩ := VerifierProofs.Library.from_elem
    (core.Array.Insts.CoreCloneClone 8#usize
      stable_primitives.field.lanes.portable.Acc8.Insts.CoreCloneClone)
    (fun x ↦ Keccak256Proofs.array_clone _ (fun _ ↦ rfl) x) a1 (Slice.len terms.rings)
  have hnp : (Slice.len terms.patterns).val = terms.patterns.val.length := rfl
  have hnr : (Slice.len terms.rings).val = terms.rings.val.length := rfl
  refine ⟨(⟨blocks, none, v, v1, v2, v3, v4⟩ : stack_open.basis.Projection), ?_, rfl, rfl, ?_, ?_,
    ?_, ?_, ?_, fun p pat k _ hk hk' ↦ absurd hk' (by omega), fun p pat d W _ hd ↦ ?_,
    fun r ring F W _ hF ↦ ?_, fun r x _ hx ↦ ?_, fun r ring hr i hi ↦ ?_⟩
  · unfold stack_open.basis.Projection.new
    rust_run [VerifierProofs.Library.vec_len terms.patterns,
      VerifierProofs.Library.vec_len terms.rings, hv, hv1, hi, hi1, Field.zero_eq, hv2, hv3, ha,
      ha1, hv4]
  · show v.val.length = _
    rw [hvv, List.length_replicate, hnp]
  · show v1.val.length = _
    rw [hv1v, List.length_replicate, hnr]
  · show v3.val.length = _
    rw [hv3v, List.length_replicate, hnr]
  · show v4.val.length = _
    rw [hv4v, List.length_replicate, hnr]
  · show v2.val.length = _
    rw [hv2v, List.length_replicate, hi1v, hiv, hnp]
  · replace hd : v.val[p]? = some (some d) := hd
    rw [hvv] at hd
    have := List.mem_of_getElem? hd
    rw [List.mem_replicate] at this
    cases this.2
  · replace hF : v1.val[r]? = some (some F) := hF
    rw [hv1v] at hF
    have := List.mem_of_getElem? hF
    rw [List.mem_replicate] at this
    cases this.2
  · replace hx : v3.val[r]? = some x := hx
    rw [hv3v] at hx
    have := List.mem_of_getElem? hx
    rw [List.mem_replicate] at this
    rw [this.2]
    rfl
  · have hrl : r < terms.rings.val.length := (List.getElem?_eq_some_iff.mp hr).1
    show pend v1.val v3.val v4.val r i = _
    rw [Finset.Ico_self, Finset.sum_empty]
    have h1 : v1.val[r]? = some none := by
      rw [hv1v, List.getElem?_replicate, ite_eq_left (by omega)]
    have h4 : v4.val[r]? = some a1 := by
      rw [hv4v, List.getElem?_replicate, ite_eq_left (by omega)]
    have hak : a1.val[i / 8]? = some a := by
      rw [ha1v, List.getElem?_replicate, ite_eq_left (by
        show i / 8 < 8
        omega)]
    have := sigE_getD a1 (i / 8) (i % 8) a hak (by omega)
    rw [show 8 * (i / 8) + i % 8 = i by omega, hav] at this
    simp only [pend, sigAt, h1, h4, Option.elim, add_zero, this]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]
    rfl

/-- **`project_range`'s loop feeds the blocks of its range.** -/
theorem fed (terms : stack_open.basis.Terms)
    (blocks : Slice (Array F64 64#usize)) (range : core.ops.range.Range Std.Usize) (n : ℕ)
    (P : stack_open.basis.Projection) (hbe : range.start.val ≤ range.«end».val)
    (hen : range.«end».val ≤ n) (hbl : range.«end».val ≤ blocks.length)
    (hP : ProjInv terms range.start.val range.«end».val (fun k ↦ blocks.val[k]!)
      range.start.val P)
    (hact : ∀ pat ∈ terms.patterns.val, pat.active.val.length = n)
    (hbf : ∀ ring ∈ terms.rings.val, BitFoldIs ring.fold (es ring.e_lo.val) ∧
      (es ring.e_lo.val).length = 64 ∧ ring.e_hi.val.length = n)
    (hfit : (terms.patterns.val.length + 1) * n ≤ Usize.max) :
    ∃ P', stack_open.basis.Terms.project_range_loop range terms blocks P = ok P' ∧
      ProjInv terms range.start.val range.«end».val (fun k ↦ blocks.val[k]!)
        range.«end».val P' := by
  obtain ⟨b, e⟩ := range
  unfold stack_open.basis.Terms.project_range_loop
  refine VerifierProofs.Loops.range_loop _ e
    (fun k (acc : stack_open.basis.Projection) ↦ b.val ≤ k ∧
      ProjInv terms b.val e.val (fun k ↦ blocks.val[k]!) k acc) _ ?_ ?_ b P hbe ⟨le_rfl, hP⟩
  · rintro k acc hk ⟨-, hinv⟩
    rw [hk] at hinv
    refine ⟨acc, ?_, hinv⟩
    unfold stack_open.basis.Terms.project_range_loop.body
    rust_run [Keccak256Proofs.range_next_ge k e hk.ge]
  · rintro k acc hk ⟨hbk, hinv⟩
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k e hk
    obtain ⟨a, ha, hav⟩ := VerifierProofs.Library.slice_index blocks k (by
      replace hbl : e.val ≤ blocks.length := hbl
      omega)
    obtain ⟨P', hP', hinv'⟩ := feed_spec terms b.val e.val n (fun k ↦ blocks.val[k]!) acc k a
      hinv hbk hk hen hact hbf hfit (by
        show blocks.val[k.val]! = a
        rw [getElem!_pos blocks.val k.val (List.getElem?_eq_some_iff.mp hav).1]
        exact (List.getElem?_eq_some_iff.mp hav).2)
    refine ⟨k', P', hk'v, ?_, by omega, by rw [hk'v]; exact hinv'⟩
    unfold stack_open.basis.Terms.project_range_loop.body
    rust_run [hnext, ha, hP']

end PcsProofs.Basis
