import PcsProofs.Basis.Bits
import PcsProofs.Basis.Terms

/-!
# `BitFold`: the subset sums of a row's bits

`BitFold::new` builds, for each byte of a row, the table of the sums of the weights at the set
bits of every byte value, each entry from the entry without its lowest set bit. `fold_row` adds
one entry per byte: the sum of the weights at the row's set bits.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- The sum of the eight weights `w` at the set bits of a byte. -/
def byteSum (w : List E) (v : ℕ) : E := ∑ b ∈ Finset.range 8, if v.testBit b then w.getD b 0 else 0

/-- A byte's sum is the sum without one of its set bits, plus that bit's weight. -/
theorem byteSum_clear (w : List E) (v t : ℕ) (ht : v.testBit t = true) (ht8 : t < 8) :
    byteSum w v = byteSum w (v ^^^ 2 ^ t) + w.getD t 0 := by
  have hsum : w.getD t 0 = ∑ b ∈ Finset.range 8, if t = b then w.getD b 0 else 0 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ht8)]
  rw [hsum, byteSum, byteSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hb : t = b
  · subst hb
    simp [ht]
  · simp [hb]

/-- `Array::update` within the array. -/
theorem array_update {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize) (x : T)
    (h : i.val < N.val) : ∃ a', Array.update a i x = ok a' ∧ a'.val = a.val.set i.val x := by
  have hs : Array.update a i x ⦃ a' => a'.val = a.val.set i.val x ⦄ := by
    step*
  exact WP.spec_imp_exists hs

/-- **The loop of `BitFold::new`'s closure** fills a byte's table of sums. -/
theorem sums_loop (w : Array F192 8#usize) (zeros : Array F192 256#usize)
    (hz : toE zeros.val[0]! = 0) :
    ∃ sums, stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut_loop
        { start := 1#usize, «end» := 256#usize } w zeros = ok sums ∧
      ∀ u, u < 256 → toE sums.val[u]! = byteSum (es w.val) u := by
  unfold stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut_loop
  refine VerifierProofs.Loops.range_loop _ 256#usize
    (fun i (acc : Array F192 256#usize) ↦
      1 ≤ i ∧ ∀ u, u < i → toE acc.val[u]! = byteSum (es w.val) u) _ ?_ ?_
    1#usize zeros (by scalar_tac) ⟨le_refl _, fun u hu ↦ by
      have h1 : (1#usize : Std.Usize).val = 1 := rfl
      obtain rfl : u = 0 := by omega
      rw [hz]
      simp [byteSum]⟩
  · rintro i acc hi ⟨_, hinv⟩
    refine ⟨acc, ?_, fun u hu ↦ hinv u (by rw [hi]; exact hu)⟩
    unfold stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut_loop.body
    rust_run [Keccak256Proofs.range_next_ge i 256#usize hi.ge]
  · rintro v acc hv ⟨h1, hinv⟩
    have hv' : v.val < 256 := hv
    obtain ⟨v', hv'', hnext⟩ := Keccak256Proofs.range_next_lt v 256#usize hv
    obtain ⟨low, t, hlow, hlowv, ht, hmin⟩ := isolate_eq v (by omega)
    have ht8 : t < 8 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hge) : 2 ^ 8 ≤ 2 ^ t))
      rw [this] at ht
      cases ht
    have hxv : (v ^^^ low).val = v.val ^^^ 2 ^ t := by rw [UScalar.val_xor, hlowv]
    have hxlt : v.val ^^^ 2 ^ t < v.val := Nat.lt_of_testBit t
      (by rw [Nat.testBit_xor, ht, Nat.testBit_two_pow]; simp) ht
      (fun j hj ↦ by rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [show t ≠ j by omega])
    obtain ⟨z, hz', hzv⟩ := trailing_zeros_pow low t hlowv (by omega)
    have hcast : (UScalar.cast .Usize z).val = t := by scalar_tac
    obtain ⟨f2, hf2, hf2v⟩ := Field.add_spec acc.val[(v ^^^ low).val]!
      w.val[(UScalar.cast .Usize z : Std.Usize).val]!
    obtain ⟨a', ha', ha'v⟩ := array_update acc v f2 hv'
    refine ⟨v', a', hv'', ?_, by omega, fun u hu ↦ ?_⟩
    · unfold stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut_loop.body
      rust_run [hnext, hlow, (rfl : lift (v ^^^ low) = ok (v ^^^ low)),
        Keccak256Proofs.array_index_eq acc (v ^^^ low) (by rw [hxv]; scalar_tac), hz',
        (rfl : lift (UScalar.cast .Usize z : Std.Usize) = ok _),
        Keccak256Proofs.array_index_eq w (UScalar.cast .Usize z) (by rw [hcast]; scalar_tac),
        hf2, ha']
    · have hal : acc.val.length = 256 := acc.property
      rw [ha'v]
      by_cases huv : u = v.val
      · subst huv
        rw [getElem!_pos _ _ (by rw [List.length_set, hal]; exact hv'), List.getElem_set_self,
          hf2v, hxv, hcast, hinv _ hxlt, byteSum_clear _ _ t ht ht8]
        congr 1
        have hwl : w.val.length = 8 := w.property
        simp [es, List.getD_eq_getElem?_getD, hwl, ht8]
      · have hlt : u < v.val := by omega
        rw [getElem!_pos _ _ (by rw [List.length_set, hal]; omega),
          List.getElem_set_ne (by omega), ← getElem!_pos _ _ (by rw [hal]; omega), hinv u hlt]

/-- **`BitFold::new`'s closure**: a byte's table of sums. -/
theorem sums_call (w : Array F192 8#usize) :
    ∃ sums, stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut
        () w = ok (sums, ()) ∧
      ∀ u, u < 256 → toE sums.val[u]! = byteSum (es w.val) u := by
  obtain ⟨zeros, hzeros, hzv⟩ := Keccak256Proofs.array_repeat 256#usize
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    (⟨0#u64, 0#u64, 0#u64⟩ : F192)
  obtain ⟨sums, hsums, hsv⟩ := sums_loop w zeros (by rw [hzv]; rfl)
  refine ⟨sums, ?_, hsv⟩
  unfold stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256.call_mut
  rust_run [Field.zero_eq, hzeros, hsums]

/-- **`BitFold::new` holds the weights**, eight to a byte of a row. -/
theorem bit_fold_new (weights : Slice F192) (h8 : weights.length % 8 = 0) :
    ∃ bf, stable_primitives.bit_fold.BitFold.new weights = ok bf ∧
      BitFoldIs bf (es weights.val) := by
  obtain ⟨c, rest, hch, hcv, hrest⟩ := Field.as_chunks_eight weights
  have hwl : weights.val.length / 8 * 8 = weights.val.length := by
    have : weights.val.length % 8 = 0 := h8
    omega
  have hrest' : rest.val = [] := by
    rw [hrest, hwl]
    exact List.drop_length
  obtain ⟨r, hr, hall⟩ := VerifierProofs.Library.collect_map
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Array F192 8#usize))
    stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256
    () VerifierProofs.Library.sliceRep (fun a x ↦ x = a)
    (fun it h ↦ ⟨it, VerifierProofs.Library.sliceRep_nil it h⟩)
    (fun it a rest h ↦ by
      obtain ⟨it', hnext, hrep⟩ := VerifierProofs.Library.sliceRep_cons it a rest h
      exact ⟨a, it', hnext, rfl, hrep⟩)
    (fun (a : Array F192 8#usize) (y : Array F192 256#usize) ↦
      ∀ u, u < 256 → toE y.val[u]! = byteSum (es a.val) u) c.val c rfl
    (fun a _ x hx ↦ by subst hx; exact sums_call x) c.property
  have hcl : c.val.length = weights.val.length / 8 := by
    have := congrArg List.length hcv
    simpa using this
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hall
  refine ⟨{ tables := r }, ?_, ?_, fun j v hj hv ↦ ?_⟩
  · unfold stable_primitives.bit_fold.BitFold.new
    rust_run [hch, Field.is_empty_eq rest, massert_true _ (by simpa using hrest'),
      VerifierProofs.Library.slice_iter c,
      (rfl : core.iter.traits.iterator.Iterator.map.default
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Array F192 8#usize))
        stable_primitives.bit_fold.BitFold.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayF1928ArrayF192256
        (c : core.slice.iter.Iter (Array F192 8#usize)) () = ok { iter := c, f := () }), hr]
  · show 8 * r.val.length = (es weights.val).length
    rw [← hlen, hcl]
    simp only [es, List.length_map]
    omega
  · have hj' : j < r.val.length := hj
    have hjc : j < c.val.length := by omega
    have hP := hget j hjc hj' v hv
    have hrl : (r.val.get ⟨j, hj'⟩).val.length = 256 := (r.val.get ⟨j, hj'⟩).property
    have hcj : (c.val.get ⟨j, hjc⟩).val = (weights.val.drop (j * 8)).take 8 := by
      have := congrArg (fun l ↦ l.getD j []) hcv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, hcl ▸ hjc] using this
    have hlhs : (es ((r.val.map (·.val)).getD j [])).getD v 0 =
        toE (r.val.get ⟨j, hj'⟩).val[v]! := by
      rw [getElem!_pos _ _ (by rw [hrl]; exact hv)]
      simp [es, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', hv]
    rw [hlhs, hP, byteSum, hcj]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' : b < 8 := Finset.mem_range.1 hb
    simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hb',
      ↓reduceIte, List.getElem?_drop, Nat.mul_comm j 8]

/-- `(&v).into_iter()` of a vector is its slice's iterator. -/
theorem vec_ref_into_iter {T : Type} (v : alloc.vec.Vec T) :
    alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter v =
      ok (v : core.slice.iter.Iter T) := by
  unfold alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  rust_run [VerifierProofs.Library.vec_deref v, VerifierProofs.Library.slice_iter v]

/-- `a.iter().zip(&v)` of a slice and a vector. -/
theorem zip_vec {T U : Type} (a : Slice T) (b : alloc.vec.Vec U) :
    core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U)
      (a : core.slice.iter.Iter T) b = ok { it1 := a, it2 := b } :=
  (Keccak256Proofs.bind_of_eq (vec_ref_into_iter b) _).trans rfl

/-- **`fold_row`'s closure** adds the entry of a byte's table at the byte. -/
theorem fold_row_call (sum : F192) (v : Std.U8) (sums : Array F192 256#usize) :
    ∃ r, stable_primitives.bit_fold.BitFold.fold_row.closure.Insts.CoreOpsFunctionFnMutPairF192PairShared0U8Shared1ArrayF192256F192.call_mut
        () (sum, (v, sums)) = ok (r, ()) ∧
      toE r = toE sum + (es sums.val).getD v.val 0 := by
  have hv : v.val < 256 := by scalar_tac
  have hcast : (UScalar.cast .Usize v : Std.Usize).val = v.val := by scalar_tac
  have hsl : sums.val.length = 256 := sums.property
  obtain ⟨r, hr, hrv⟩ := Field.add_spec sum sums.val[(UScalar.cast .Usize v : Std.Usize).val]!
  refine ⟨r, ?_, ?_⟩
  · unfold stable_primitives.bit_fold.BitFold.fold_row.closure.Insts.CoreOpsFunctionFnMutPairF192PairShared0U8Shared1ArrayF192256F192.call_mut
    rust_run [(rfl : core.Usize.Insts.CoreConvertFromU8.from v = ok (UScalar.cast .Usize v)),
      Keccak256Proofs.array_index_eq sums (UScalar.cast .Usize v) (by rw [hcast]; exact hv), hr]
  · rw [hrv, hcast, getElem!_pos _ _ (by rw [hsl]; exact hv)]
    simp [es, List.getD_eq_getElem?_getD, hsl, hv]

/-- **`fold_row` is the sum of the weights at the row's set bits.** -/
theorem fold_row_spec (bf : stable_primitives.bit_fold.BitFold) (ws : List E)
    (hbf : BitFoldIs bf ws) (row : Slice Std.U8) (hrow : row.length = bf.tables.length) :
    ∃ r, stable_primitives.bit_fold.BitFold.fold_row bf row = ok r ∧
      toE r = ∑ j ∈ Finset.range row.length, ∑ b ∈ Finset.range 8,
        if (row.val[j]!).val.testBit b then ws.getD (8 * j + b) 0 else 0 := by
  have hlen : row.val.length = bf.tables.val.length := hrow
  let full := row.val.zip bf.tables.val
  have hfl : full.length = row.val.length := by simp [full, hlen]
  obtain ⟨r, hr, j, hj, _, hrv⟩ := VerifierProofs.Library.fold_list
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U8)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Array F192 256#usize)))
    stable_primitives.bit_fold.BitFold.fold_row.closure.Insts.CoreOpsFunctionFnMutPairF192PairShared0U8Shared1ArrayF192256F192
    () VerifierProofs.Library.zipRep (· = ·)
    (fun it h ↦ ⟨it, VerifierProofs.Library.zipRep_nil it h⟩)
    (fun it a rest h ↦ by
      obtain ⟨it', hnext, hrep⟩ := VerifierProofs.Library.zipRep_cons it a rest h
      exact ⟨a, it', hnext, rfl, hrep⟩)
    (fun l (acc : F192) ↦ ∃ j, j + l.length = full.length ∧ l = full.drop j ∧
      toE acc = ∑ i ∈ Finset.range j, (es (full.getD i default).2.val).getD (full.getD i default).1.val 0)
    (fun a x rest acc hax ⟨j, hj, hl, hacc⟩ ↦ by
      subst hax
      obtain ⟨r, hr, hrv⟩ := fold_row_call acc a.1 a.2
      have hjl : j < full.length := by
        rw [List.length_cons] at hj
        omega
      have hdrop := List.drop_eq_getElem_cons hjl
      rw [← hl] at hdrop
      obtain ⟨ha, hrest⟩ := List.cons.inj hdrop
      refine ⟨r, hr, j + 1, by rw [List.length_cons] at hj; omega, hrest, ?_⟩
      rw [Finset.sum_range_succ, hrv, hacc]
      congr 2 <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, ← ha])
    full { it1 := row, it2 := bf.tables } ⟨0#u64, 0#u64, 0#u64⟩
    (VerifierProofs.Library.zipRep_init row bf.tables hrow)
    ⟨0, by simp, rfl, by simp; rfl⟩
  refine ⟨r, ?_, ?_⟩
  · unfold stable_primitives.bit_fold.BitFold.fold_row
    have heq : (Slice.len row) = (Slice.len bf.tables) := by
      rw [UScalar.eq_equiv]
      exact hrow
    refine (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.slice_len row) _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.vec_len bf.tables) _).trans ?_
    rw [ite_eq_left heq]
    rust_run [VerifierProofs.Library.slice_iter row, zip_vec row bf.tables, Field.zero_eq, hr]
  · have hj' : j = row.val.length := by
      rw [List.length_nil] at hj
      omega
    rw [hrv, hj']
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < row.val.length := Finset.mem_range.1 hi
    have hit : i < bf.tables.val.length := by omega
    have hfi : full.getD i default = (row.val[i], bf.tables.val[i]) := by
      simp [full, List.getD_eq_getElem?_getD, hi', hit]
    have hb := hbf.2 i (row.val[i]).val hit (by scalar_tac)
    rw [hfi, getElem!_pos row.val i hi', ← hb]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit]

end PcsProofs.Basis
