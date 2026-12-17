import PcsProofs.Basis.Lib
import PcsProofs.Field

/-!
# Level 0's rounds: the projections' fold

`LaneRounds::fold`'s loop over the projections: entry `t` of the rows `2m` and `2m + 1` becomes
`a·(1 + r) + b·r`, an entry past the end read as zero.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Entry `k` of a table of rows of `nt` folded at `r`. -/
def foldEntry (p : List F192) (nt : ℕ) (r : E) (k : ℕ) : E :=
  (tableE p).getD (2 * (k / nt) * nt + k % nt) 0 * (1 + r) +
    (tableE p).getD ((2 * (k / nt) + 1) * nt + k % nt) 0 * r

/-- `Option<&T>::copied` is the option. -/
theorem copied_eq (o : Option F192) :
    core.option.OptionShared0T.copied stable_primitives.field.gf2_64x3.F192.Insts.CoreMarkerCopy o =
      ok o := rfl

/-- `unwrap_or` is the option's value or the default. -/
theorem unwrap_or_eq (o : Option F192) (d : F192) :
    core.option.Option.unwrap_or o d = ok (o.getD d) := by
  cases o <;> rfl

/-- An entry of a table read with `get`, zero past its end. -/
theorem getD_zero (l : List F192) (i : ℕ) :
    toE (l[i]?.getD ⟨0#u64, 0#u64, 0#u64⟩) = (tableE l).getD i 0 := by
  cases h : l[i]? with
  | none =>
    rw [Multilinear.tableE_getD_none _ _ (List.getElem?_eq_none_iff.1 h)]
    rfl
  | some x => exact (Multilinear.tableE_getD _ _ _ h).symm

/-- **`fold`'s loop over the projections** pushes the folded entries. -/
theorem fold_loop (p : alloc.vec.Vec F192) (alpha : F192) (nt e : Std.Usize) (hnt : 0 < nt.val)
    (hd : nt.val ∣ e.val) (he : 2 * e.val ≤ Usize.max) :
    ∃ v, whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold_loop
        { start := 0#usize, «end» := e } p alpha nt (Slice.new F192) = ok v ∧
      es v.val = (List.range e.val).map (foldEntry p.val nt.val (toE alpha)) := by
  unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold_loop
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (acc : alloc.vec.Vec F192) ↦
      es acc.val = (List.range i).map (foldEntry p.val nt.val (toE alpha))) _ ?_ ?_
    0#usize (Slice.new F192) (by scalar_tac) (by simp [es])
  · rintro i acc hi hinv
    refine ⟨acc, ?_, by rw [← hi]; exact hinv⟩
    unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold_loop.body
    rust_run [Keccak256Proofs.range_next_ge i e hi.ge]
  · rintro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    obtain ⟨m, hm, hmv⟩ := VerifierProofs.KeccakGkr.usize_div i nt hnt
    obtain ⟨t, ht, htv⟩ := VerifierProofs.KeccakGkr.usize_mod i nt hnt
    have htlt : t.val < nt.val := by rw [htv]; exact Nat.mod_lt _ hnt
    obtain ⟨q, hq⟩ := hd
    have hmq : m.val < q := by
      rw [hmv]
      exact Nat.div_lt_of_lt_mul (by rw [← hq]; exact hi)
    have hrows : (2 * m.val + 2) * nt.val ≤ 2 * e.val := by
      rw [hq, Nat.mul_comm nt.val q, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hexp : (2 * m.val + 2) * nt.val = 2 * m.val * nt.val + nt.val + nt.val := by ring
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize m (by
      have : 2 * m.val ≤ 2 * m.val * nt.val := Nat.le_mul_of_pos_right _ hnt
      scalar_tac)
    have hi1v' : i1.val = 2 * m.val := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul i1 nt (by rw [hi1v']; omega)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_add i2 t (by
      rw [hi2v, hi1v']; omega)
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_add i1 1#usize (by
      have : 2 * m.val ≤ 2 * m.val * nt.val := Nat.le_mul_of_pos_right _ hnt
      scalar_tac)
    have hi4v' : i4.val = 2 * m.val + 1 := by rw [hi4v, hi1v']; rfl
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Multilinear.usize_mul i4 nt (by
      rw [hi4v', Nat.add_mul, Nat.one_mul]; omega)
    obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Multilinear.usize_add i5 t (by
      rw [hi5v, hi4v', Nat.add_mul, Nat.one_mul]; omega)
    have hevenv := getD_zero p.val i3.val
    have hoddv := getD_zero p.val i6.val
    generalize hE : p.val[i3.val]?.getD ⟨0#u64, 0#u64, 0#u64⟩ = even at hevenv
    generalize hO : p.val[i6.val]?.getD ⟨0#u64, 0#u64, 0#u64⟩ = odd at hoddv
    have heven : core.option.Option.unwrap_or p.val[i3.val]? ⟨0#u64, 0#u64, 0#u64⟩ = ok even := by
      rw [unwrap_or_eq, hE]
    have hodd : core.option.Option.unwrap_or p.val[i6.val]? ⟨0#u64, 0#u64, 0#u64⟩ = ok odd := by
      rw [unwrap_or_eq, hO]
    obtain ⟨f1, hf1, hf1v⟩ := Field.add_spec even odd
    obtain ⟨f2, hf2, hf2v⟩ := Field.mul_spec alpha f1
    obtain ⟨f3, hf3, hf3v⟩ := Field.add_spec even f2
    have hlen : acc.val.length = i.val := by
      have := congrArg List.length hinv
      simpa [es] using this
    obtain ⟨acc', hacc', hacc'v⟩ := VerifierProofs.Loops.vec_push acc f3 (by
      show acc.val.length < _
      rw [hlen]; scalar_tac)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold_loop.body
      rust_run [hnext, hm, ht, VerifierProofs.Library.vec_deref p, hi1, hi2, hi3,
        VerifierProofs.Layout.slice_get (p : Slice F192) i3, copied_eq _, Field.zero_eq, heven, hi4,
        hi5, hi6, VerifierProofs.Layout.slice_get (p : Slice F192) i6, copied_eq _, hodd, hf1, hf2,
        hf3, hacc']
    · rw [hacc'v, hi', List.range_succ, List.map_append, ← hinv]
      simp only [es, List.map_append, List.map_cons, List.map_nil, foldEntry]
      congr 2
      rw [hf3v, hf2v, hf1v, hevenv, hoddv, hi3v, hi2v, hi1v', hi6v, hi5v, hi4v', hmv, htv]
      ring

/-- An entry of the folded projections: zero past the pairs. -/
theorem fold_loop_getD (v p : List F192) (nt e : ℕ) (r : E)
    (h : es v = (List.range e).map (foldEntry p nt r)) (k : ℕ) :
    (tableE v).getD k 0 = if k < e then foldEntry p nt r k else 0 := by
  unfold tableE
  rw [h]
  by_cases hk : k < e
  · simp [Array.getD_eq_getD_getElem?, hk]
  · simp [Array.getD_eq_getD_getElem?, hk]

end PcsProofs.Basis
