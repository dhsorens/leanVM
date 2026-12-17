import PcsProofs.Basis.Transpose

/-!
# `BitFold::fold_columns`

The fold of 64 rows at once: position `p` of the result is the sum, over the bytes `j`, of the
entry of byte `j`'s table at byte `p` of column `j`, which is the sum of the weights at the set
bits of the row the columns hold at `p`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

theorem bit_fold_BLOCK : stable_primitives.bit_fold.BLOCK = 64#usize := by
  unfold stable_primitives.bit_fold.BLOCK
  rfl

/-- **`fold_columns`'s inner loop**: the entries of the bytes' tables at position `p`, summed. -/
theorem fold_columns_inner (bf : stable_primitives.bit_fold.BitFold)
    (hlen : bf.tables.val.length = 8) (cols : Array (Array Std.U8 64#usize) 8#usize)
    (p : Std.Usize) (hp : p.val < 64) (z : F192) (hz : toE z = 0) :
    ∃ r, stable_primitives.bit_fold.BitFold.fold_columns_loop0_loop0 bf.tables cols p z 0#usize =
        ok r ∧
      toE r = ∑ j ∈ Finset.range 8, (es ((bf.tables.val.map (·.val)).getD j [])).getD
        ((cols.val[j]!).val[p.val]!).val 0 := by
  unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0_loop0
  refine Keccak256Proofs.Permutation.loop_induct
    (fun x : F192 × Std.Usize ↦
      stable_primitives.bit_fold.BitFold.fold_columns_loop0_loop0.body bf.tables cols p x.1 x.2)
    (fun x ↦ x.2.val ≤ 8 ∧ toE x.1 = ∑ j ∈ Finset.range x.2.val,
      (es ((bf.tables.val.map (·.val)).getD j [])).getD ((cols.val[j]!).val[p.val]!).val 0)
    (fun r ↦ toE r = ∑ j ∈ Finset.range 8, (es ((bf.tables.val.map (·.val)).getD j [])).getD
      ((cols.val[j]!).val[p.val]!).val 0)
    (fun x ↦ 8 - x.2.val) ?_ (z, 0#usize) ⟨Nat.zero_le _, by rw [hz]; rfl⟩
  rintro ⟨sum, j⟩ ⟨hj8, hinv⟩
  dsimp only at hj8 hinv
  by_cases hlt : j.val < 8
  swap
  · have hj : j.val = 8 := by omega
    refine ⟨.done sum, ?_, by show toE sum = _; rw [hinv, hj]⟩
    unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0_loop0.body
    rw [ite_eq_right (by scalar_tac)]
  obtain ⟨a, ha, hav⟩ := VerifierProofs.Library.vec_index bf.tables j (by
    show j.val < bf.tables.val.length
    omega)
  obtain ⟨u, hu⟩ : ∃ u : Std.U8, u = (cols.val[j.val]!).val[p.val]! := ⟨_, rfl⟩
  have hu256 : u.val < 256 := by scalar_tac
  have hcast : (UScalar.cast .Usize u : Std.Usize).val = u.val := by scalar_tac
  have hal : a.val.length = 256 := a.property
  obtain ⟨s, hs, hsv⟩ := Field.add_assign_spec sum a.val[(UScalar.cast .Usize u : Std.Usize).val]!
  obtain ⟨j', hj', hj'v⟩ := VerifierProofs.Multilinear.usize_add j 1#usize (by scalar_tac)
  have hj'v' : j'.val = j.val + 1 := hj'v
  refine ⟨.cont (s, j'), ?_, ⟨by show j'.val ≤ 8; omega, ?_⟩,
    by show 8 - j'.val < 8 - j.val; omega⟩
  · unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0_loop0.body
    rw [ite_eq_left (by scalar_tac)]
    rust_run [ha, Keccak256Proofs.array_index_eq cols j hlt,
      (Keccak256Proofs.array_index_eq (cols.val[j.val]!) p hp).trans (congrArg ok hu.symm),
      (rfl : core.Usize.Insts.CoreConvertFromU8.from u = ok (UScalar.cast .Usize u)),
      Keccak256Proofs.array_index_eq a (UScalar.cast .Usize u) (by rw [hcast]; exact hu256), hs,
      hj']
  · show toE s = ∑ j ∈ Finset.range j'.val, _
    rw [hj'v', Finset.sum_range_succ, hsv, hinv, hcast, ← hu,
      getElem!_pos _ _ (by rw [hal]; exact hu256)]
    congr 1
    simp [es, List.getD_eq_getElem?_getD, hav, hal, hu256]

/-- **`fold_columns` folds the 64 rows its columns hold**: position `p` is the sum of the
weights at the set bits of the bytes at `p`. -/
theorem fold_columns_spec (bf : stable_primitives.bit_fold.BitFold) (ws : List E)
    (hbf : BitFoldIs bf ws) (hlen : bf.tables.val.length = 8)
    (cols : Array (Array Std.U8 64#usize) 8#usize) (out : Array F192 64#usize) :
    ∃ r, stable_primitives.bit_fold.BitFold.fold_columns bf cols out = ok r ∧
      ∀ p, p < 64 → toE r.val[p]! = ∑ j ∈ Finset.range 8, ∑ b ∈ Finset.range 8,
        if ((cols.val[j]!).val[p]!).val.testBit b then ws.getD (8 * j + b) 0 else 0 := by
  have hloop : ∃ r, stable_primitives.bit_fold.BitFold.fold_columns_loop0 bf.tables cols out
      0#usize = ok r ∧ ∀ p, p < 64 → toE r.val[p]! = ∑ j ∈ Finset.range 8,
        (es ((bf.tables.val.map (·.val)).getD j [])).getD ((cols.val[j]!).val[p]!).val 0 := by
    unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0
    refine Keccak256Proofs.Permutation.loop_induct
      (fun x : Array F192 64#usize × Std.Usize ↦
        stable_primitives.bit_fold.BitFold.fold_columns_loop0.body bf.tables cols x.1 x.2)
      (fun x ↦ x.2.val ≤ 64 ∧ ∀ p, p < x.2.val → toE x.1.val[p]! = ∑ j ∈ Finset.range 8,
        (es ((bf.tables.val.map (·.val)).getD j [])).getD ((cols.val[j]!).val[p]!).val 0)
      (fun r ↦ ∀ p, p < 64 → toE r.val[p]! = ∑ j ∈ Finset.range 8,
        (es ((bf.tables.val.map (·.val)).getD j [])).getD ((cols.val[j]!).val[p]!).val 0)
      (fun x ↦ 64 - x.2.val) ?_ (out, 0#usize)
      ⟨Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    rintro ⟨acc, p⟩ ⟨hp64, hinv⟩
    dsimp only at hp64 hinv
    have hal : acc.val.length = 64 := acc.property
    by_cases hlt : p.val < 64
    swap
    · refine ⟨.done acc, ?_, fun q hq ↦ hinv q (by omega)⟩
      unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0.body
      rw [bit_fold_BLOCK, ite_eq_right (by scalar_tac)]
    obtain ⟨s, hs, hsv⟩ := fold_columns_inner bf hlen cols p hlt ⟨0#u64, 0#u64, 0#u64⟩ rfl
    obtain ⟨acc', hacc', hacc'v⟩ := array_update acc p s hlt
    obtain ⟨p', hp', hp'v⟩ := VerifierProofs.Multilinear.usize_add p 1#usize (by scalar_tac)
    have hp'v' : p'.val = p.val + 1 := hp'v
    refine ⟨.cont (acc', p'), ?_, ⟨by show p'.val ≤ 64; omega, fun q hq ↦ ?_⟩,
      by show 64 - p'.val < 64 - p.val; omega⟩
    · unfold stable_primitives.bit_fold.BitFold.fold_columns_loop0.body
      rw [bit_fold_BLOCK, ite_eq_left (by scalar_tac)]
      rust_run [Field.zero_eq, hs, hacc', hp']
    · replace hq : q < p'.val := hq
      show toE acc'.val[q]! = _
      rw [hacc'v]
      by_cases hqp : q = p.val
      · rw [hqp, set_get_eq _ _ _ (by omega), hsv]
      · rw [set_get_ne _ _ _ _ (Ne.symm hqp)]
        exact hinv q (by omega)
  obtain ⟨r, hr, hrv⟩ := hloop
  refine ⟨r, ?_, fun p hp ↦ ?_⟩
  · unfold stable_primitives.bit_fold.BitFold.fold_columns
    rust_run [VerifierProofs.Library.vec_len bf.tables,
      massert_true _ ((UScalar.eq_equiv _ _).2 (by
        show (8#usize : Std.Usize).val = bf.tables.val.length
        rw [hlen]
        rfl)), hr]
  · have hu8 : ∀ u : Std.U8, u.val < 256 := fun u ↦ by scalar_tac
    rw [hrv p hp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hbf.2 j _ (by rw [hlen]; exact Finset.mem_range.1 hj) (hu8 _)

end PcsProofs.Basis
