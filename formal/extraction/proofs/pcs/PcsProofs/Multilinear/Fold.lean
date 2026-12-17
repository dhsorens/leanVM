import PcsProofs.Multilinear.Lib

/-!
# `multilinear::fold`

`fold` walks the pairs of rows and, in each, the entries of a row, pushing one folded entry at a
time. After `p` pairs and `j` entries the vector holds the first `p·width + j` entries of the
result, entry `k` read from pair `k / width` at offset `k mod width` (`foldAt`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs.Hasher (loop_induct)
open stable_primitives

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Entry `j` of row `p`, rows of `w`. -/
theorem row_div_mod (p j w : ℕ) (hj : j < w) : (p * w + j) / w = p ∧ (p * w + j) % w = j := by
  rw [Nat.mul_comm p w, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

/-- `interp lo hi t` is `lo·(1 + t) + hi·t`. -/
theorem interp_spec (lo hi t : F192) :
    ∃ c, multilinear.interp lo hi t = ok c ∧ toE c = toE lo * (1 + toE t) + toE hi * toE t := by
  obtain ⟨f, hf, hfv⟩ := Field.add_spec lo hi
  obtain ⟨f1, hf1, hf1v⟩ := Field.mul_spec t f
  obtain ⟨c, hc, hcv⟩ := Field.add_spec lo f1
  refine ⟨c, ?_, ?_⟩
  · unfold multilinear.interp
    rw [hf, Aeneas.Std.bind_ok, hf1, Aeneas.Std.bind_ok, hc]
  · rw [hcv, hf1v, hfv]
    ring

/-- Entry `k` of a table of rows of `w` folded at `r`: of pair `k / w`, the entries at offset
`k mod w` of its two rows. -/
def foldAt (A : Array E) (w : ℕ) (r : E) (k : ℕ) : E :=
  A.getD (2 * (k / w) * w + k % w) 0 * (1 + r) + A.getD ((2 * (k / w) + 1) * w + k % w) 0 * r

/-- **`fold`'s inner loop** pushes the rest of pair `p`. -/
theorem fold_row (table : Slice F192) (width : Std.Usize) (r : F192) (p pair : Std.Usize)
    (hp : p.val < table.length / (2 * width.val)) (hpair : pair.val = 2 * width.val * p.val)
    (folded : alloc.vec.Vec F192) (j : Std.Usize) (hj : j.val ≤ width.val)
    (hinv : es folded.val =
      (List.range (p.val * width.val + j.val)).map (foldAt (tableE table.val) width.val (toE r))) :
    ∃ v, multilinear.fold_loop0_loop0 table width r folded pair j = ok v ∧
      es v.val = (List.range ((p.val + 1) * width.val)).map
        (foldAt (tableE table.val) width.val (toE r)) := by
  have hlen := table.property
  have hpw : pair.val = 2 * (p.val * width.val) := by rw [hpair]; ring
  have hfit : 2 * (p.val * width.val) + 2 * width.val ≤ table.length := by
    have h1 := Nat.mul_le_mul_right (2 * width.val) (show p.val + 1 ≤ _ from hp)
    have h2 := Nat.div_mul_le_self table.length (2 * width.val)
    have h3 : (p.val + 1) * (2 * width.val) = 2 * (p.val * width.val) + 2 * width.val := by ring
    omega
  unfold multilinear.fold_loop0_loop0
  refine loop_induct _
    (fun x : alloc.vec.Vec F192 × Std.Usize ↦ x.2.val ≤ width.val ∧ es x.1.val =
      (List.range (p.val * width.val + x.2.val)).map
        (foldAt (tableE table.val) width.val (toE r)))
    _ (fun x ↦ width.val - x.2.val) ?_ (folded, j) ⟨hj, hinv⟩
  rintro ⟨f, j⟩ ⟨hj, hinv⟩
  have hfl : f.val.length = p.val * width.val + j.val := by
    have := congrArg List.length hinv
    simpa [es] using this
  by_cases hlt : j < width
  · have hjw : j.val < width.val := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_add pair j (by scalar_tac)
    obtain ⟨a, ha, hav⟩ := VerifierProofs.Library.slice_index table i (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add pair width (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 j (by scalar_tac)
    obtain ⟨b, hb, hbv⟩ := VerifierProofs.Library.slice_index table i2 (by scalar_tac)
    obtain ⟨c, hc, hcv⟩ := interp_spec a b r
    obtain ⟨f', hf', hf'v⟩ := VerifierProofs.Loops.vec_push f c (by
      show f.val.length < _
      scalar_tac)
    obtain ⟨j', hj', hj'v⟩ := VerifierProofs.Multilinear.usize_add j 1#usize (by scalar_tac)
    refine ⟨.cont (f', j'), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · simp only [multilinear.fold_loop0_loop0.body, hlt, ↓reduceIte, hi, ha, hi1, hi2, hb, hc, hf',
        hj', Aeneas.Std.bind_ok]
    · obtain ⟨hd, hm⟩ := row_div_mod p.val j.val width.val hjw
      have hj1 : j'.val = j.val + 1 := hj'v
      show es f'.val = _
      rw [hf'v, hj1, ← Nat.add_assoc, List.range_succ, List.map_append, ← hinv]
      simp only [es, List.map_append, List.map_cons, List.map_nil, foldAt, hd, hm]
      have hia : 2 * p.val * width.val + j.val = i.val := by rw [hiv, hpair]; ring
      have hib : (2 * p.val + 1) * width.val + j.val = i2.val := by rw [hi2v, hi1v, hpair]; ring
      rw [hia, hib, tableE_getD _ _ _ hav, tableE_getD _ _ _ hbv, hcv]
  · refine ⟨.done f, ?_, ?_⟩
    · simp only [multilinear.fold_loop0_loop0.body, hlt, ↓reduceIte]
    · have hjw : j.val = width.val := by scalar_tac
      show es f.val = _
      rw [hinv, hjw, Nat.add_mul, Nat.one_mul]

/-- **`fold`** is the table of `foldAt`, over the whole pairs of rows. -/
theorem fold_eq (table : Slice F192) (width : Std.Usize) (r : F192) (hw : 0 < width.val)
    (hw2 : 2 * width.val ≤ Usize.max) :
    ∃ v, multilinear.fold table width r = ok v ∧
      es v.val = (List.range (table.length / (2 * width.val) * width.val)).map
        (foldAt (tableE table.val) width.val (toE r)) := by
  have hlen := table.property
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize width (by scalar_tac)
  have hi1v' : i1.val = 2 * width.val := hi1v
  obtain ⟨pairs, hpairs, hpairsv⟩ := VerifierProofs.KeccakGkr.usize_div table.len i1 (by omega)
  have hpv : pairs.val = table.length / (2 * width.val) := by rw [hpairsv, hi1v']; rfl
  obtain ⟨i2, hi2, -⟩ := VerifierProofs.Multilinear.usize_div_two table.len
  unfold multilinear.fold
  rust_steps [VerifierProofs.Library.slice_len table, hi1, hpairs, hi2,
    VerifierProofs.Whir.with_capacity_ok F192 i2]
  unfold multilinear.fold_loop0
  rw [← hpv]
  refine loop_induct _
    (fun x : alloc.vec.Vec F192 × Std.Usize ↦ x.2.val ≤ pairs.val ∧ es x.1.val =
      (List.range (x.2.val * width.val)).map (foldAt (tableE table.val) width.val (toE r)))
    _ (fun x ↦ pairs.val - x.2.val) ?_ (Slice.new F192, 0#usize) ⟨by scalar_tac, by simp [es]⟩
  rintro ⟨f, p⟩ ⟨hp, hinv⟩
  by_cases hlt : p < pairs
  · have hpp : p.val < table.length / (2 * width.val) := by scalar_tac
    have hfit : (2 * width.val) * (p.val + 1) ≤ table.length := by
      have h1 := Nat.mul_le_mul_left (2 * width.val) (show p.val + 1 ≤ _ from hpp)
      have h2 := Nat.mul_div_le table.length (2 * width.val)
      omega
    rw [Nat.mul_add, Nat.mul_one] at hfit
    obtain ⟨pair, hpair, hpairv⟩ := VerifierProofs.Multilinear.usize_mul i1 p (by
      rw [hi1v']
      scalar_tac)
    rw [hi1v'] at hpairv
    obtain ⟨f', hf', hf'v⟩ := fold_row table width r p pair hpp hpairv f 0#usize (by scalar_tac)
      (by simpa using hinv)
    obtain ⟨p', hp', hp'v⟩ := VerifierProofs.Multilinear.usize_add p 1#usize (by scalar_tac)
    refine ⟨.cont (f', p'), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · simp only [multilinear.fold_loop0.body, hlt, ↓reduceIte, hi1, hpair, hf', hp',
        Aeneas.Std.bind_ok]
    · have hp1 : p'.val = p.val + 1 := hp'v
      show es f'.val = _
      rw [hf'v, hp1]
  · refine ⟨.done f, ?_, ?_⟩
    · simp only [multilinear.fold_loop0.body, hlt, ↓reduceIte]
    · have hpe : p.val = pairs.val := by scalar_tac
      show es f.val = _
      rw [hinv, hpe]

end PcsProofs.Multilinear
