import VerifierProofs.Transcript.Sponge

/-!
# The library models the transcript's reads call

The hax and Aeneas models of what `Transcript`'s reading functions call (`?`, `Vec`, slices and
their iterators, `checked_sub`, `checked_shl`, `clone`), each as the value it returns, and the
byte lemmas of the statement's `takeBytes` and `takeWord`. `VerifierProofs/Transcript/Reads.lean`
is stated over them.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (sumE sumcheckRoundPoly polyEval)
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

namespace Transcript.Reads

/-- The `?` operator's plumbing, as hax models it. -/
theorem ok_or_some {T E : Type} (v : T) (e : E) :
    core.option.Option.ok_or (some v) e = ok (.Ok v) := rfl

theorem ok_or_none {T E : Type} (e : E) :
    core.option.Option.ok_or (none : Option T) e = ok (.Err e) := rfl

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem from_residual_err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem vec_new_eq (T : Type) : alloc.vec.Vec.new T = ok (Slice.new T) := by
  unfold alloc.vec.Vec.new rust_primitives.sequence.seq_empty
  exact Aeneas.Std.bind_ok _ _

theorem vec_with_capacity_eq (T : Type) (n : Std.Usize) :
    alloc.vec.Vec.with_capacity T n = ok (Slice.new T) := vec_new_eq T

theorem vec_default_eq (T : Type) :
    alloc.vec.Vec.Insts.CoreDefaultDefault.default T = ok (Slice.new T) := vec_new_eq T

/-- `seq_push` on a sequence with room. -/
theorem seq_push_eq {T : Type} (v : Slice T) (x : T) (h : v.val.length < Usize.max) :
    ∃ v' : Slice T, rust_primitives.sequence.seq_push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hl : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine ⟨Slice.from (v.val ++ [x]) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp only [rust_primitives.sequence.seq_push, dite_eq_left_of_eq_true (eq_true hl)]
  rfl

/-- `Vec::push` on a vector with room. -/
theorem vec_push_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  obtain ⟨v', hv, hvv⟩ := seq_push_eq v x h
  exact ⟨v', Keccak256Proofs.bind_of_eq hv _, hvv⟩

theorem checked_sub_gt (x y : Std.Usize) (h : x.val < y.val) :
    core.num.Usize.checked_sub x y = ok none := by
  simp [core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, h]

theorem checked_sub_le (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, core.num.Usize.checked_sub x y = ok (some z) ∧ z.val = x.val - y.val := by
  refine ⟨⟨x.bv - y.bv⟩, ?_, ?_⟩
  · simp [core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
      rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, Nat.not_lt.mpr h]
  · have hx := x.bv.isLt
    have hy := y.bv.isLt
    show (x.bv - y.bv).toNat = x.bv.toNat - y.bv.toNat
    rw [BitVec.toNat_sub]
    have : y.bv.toNat ≤ x.bv.toNat := h
    have e : 2 ^ System.Platform.numBits - y.bv.toNat + x.bv.toNat =
        (x.bv.toNat - y.bv.toNat) + 2 ^ System.Platform.numBits := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem split_at_eq {T : Type} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ a b : Slice T, core.slice.Slice.split_at s n = ok (a, b) ∧ a.val = s.val.take n.val ∧
      b.val = s.val.drop n.val := by
  have hl1 : (s.val.take n.val).length ≤ Usize.max := by
    have := s.property
    simp only [List.length_take]
    omega
  have hl2 : (s.val.drop n.val).length ≤ Usize.max := by
    have := s.property
    simp only [List.length_drop]
    omega
  refine ⟨Slice.from _ hl1, Slice.from _ hl2, ?_, Keccak256Proofs.slice_from_val _ _,
    Keccak256Proofs.slice_from_val _ _⟩
  unfold core.slice.Slice.split_at rust_primitives.slice.slice_split_at
    Aeneas.Std.core.slice.Slice.split_at
  simp [h]

theorem toK_from_le_bytes (a : Array Std.U8 8#usize) :
    toK (Aeneas.Std.core.num.U64.from_le_bytes a) = ⟨littleEndianLane (bytes a.val) 0⟩ := by
  have hl : (bytes a.val).length = 8 := by simp
  have h1 := Keccak256Proofs.Hasher.from_le_bytes_toNat a
  have h2 := Keccak256Proofs.Hasher.lane_toNat (bytes a.val) 0 (by omega)
  rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (by omega)] at h2
  exact congrArg (fun l ↦ (⟨l⟩ : K)) (UInt64.toNat_inj.mp (h1.trans h2.symm))

theorem takeWord_length {b b' : Bytes} {w : K} (h : takeWord b = some (w, b')) :
    b'.length + 8 = b.length := by
  simp only [takeWord, takeBytes] at h
  split_ifs at h with hl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp at hl ⊢
    omega
  · simp at h

/-- A slice's iterator gives its next element. -/
theorem iter_next_cons {T : Type} (s : Slice T) (x : T) (xs : List T) (hs : s.val = x :: xs) :
    ∃ s' : Slice T, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (some x, s') ∧ s'.val = xs :=
  Hash.Permutation.into_iter_next_cons (N := 0#usize) s x xs hs

/-- A slice's iterator, once every element is taken, gives none. -/
theorem iter_next_nil {T : Type} (s : Slice T) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (none, s) :=
  Hash.Permutation.into_iter_next_nil (N := 0#usize) s hs

theorem slice_iter_eq {T : Type} (s : Slice T) : core.slice.Slice.iter s = ok s :=
  Keccak256Proofs.bind_of_eq (v := s) rfl _

theorem slice_into_iter {T : Type} (s : Slice T) :
    core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s = ok s :=
  Keccak256Proofs.bind_of_eq (slice_iter_eq s) _

theorem toDigest_eq (d : hash.Digest) :
    toDigest d = #v[littleEndianLane (bytes d.val) 0, littleEndianLane (bytes d.val) 1,
      littleEndianLane (bytes d.val) 2, littleEndianLane (bytes d.val) 3] := rfl

theorem lane_toNat (x : Std.U64) : (lane x).toNat = x.val := rfl

/-- The mask of `grind_check`: the low `bits` bits, all 64 from 64 on. -/
theorem grind_mask (bits : Std.U32) :
    ∃ o mask, core.num.U64.checked_shl 1#u64 bits = ok o ∧
      core.option.Option.map_or
        transcript.Transcript.grind_check.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64
        o core.num.U64.MAX () = ok mask ∧
      ∀ pow : Std.U64, (pow &&& mask = 0#u64 ↔ (lane pow).toNat % 2 ^ bits.val = 0) := by
  unfold core.num.U64.checked_shl
  by_cases hb : bits.val < 64
  · have hsh : (⟨(1#u64).bv <<< bits.val⟩ : Std.U64).val = 2 ^ bits.val := by
      show ((1#64 : BitVec 64) <<< bits.val).toNat = _
      rw [BitVec.toNat_shiftLeft]
      have : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb
      simpa [Nat.shiftLeft_eq] using this
    have hpos : 0 < 2 ^ bits.val := Nat.pos_of_ne_zero (by positivity)
    have hsub : ((⟨(1#u64).bv <<< bits.val⟩ : Std.U64) - 1#u64) ⦃ z =>
        z.val = 2 ^ bits.val - 1 ⦄ := by
      step as ⟨z, hz⟩
      scalar_tac
    obtain ⟨m, hm, hmv⟩ := Keccak256Proofs.Permutation.exists_of_spec hsub
    refine ⟨some ⟨(1#u64).bv <<< bits.val⟩, m, by rw [ite_eq_left hb], hm, fun pow ↦ ?_⟩
    rw [UScalar.eq_equiv, UScalar.val_and, lane_toNat, hmv, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  · refine ⟨none, core.num.U64.MAX, by rw [ite_eq_right hb], rfl, fun pow ↦ ?_⟩
    have hp : pow.val < 2 ^ 64 := pow.bv.isLt
    have hle : 2 ^ 64 ≤ 2 ^ bits.val := Nat.pow_le_pow_right (by omega) (by omega)
    have hmax : (core.num.U64.MAX).val = 2 ^ 64 - 1 := rfl
    rw [UScalar.eq_equiv, UScalar.val_and, lane_toNat, hmax, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]
    rfl

theorem takeBytes_length {n : Nat} {b a b' : Bytes} (h : takeBytes n b = some (a, b')) :
    b'.length + n = b.length := by
  simp only [takeBytes] at h
  split_ifs at h with hl
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  simp at hl ⊢
  omega

theorem toEs_push {v v' : alloc.vec.Vec field.E} {x : field.E} (h : v'.val = v.val ++ [x]) :
    toEs v' = toEs v ++ [toE x] := by
  simp [toEs, h]

theorem vec_deref_eq {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok v := rfl

theorem into_vec_eq {T : Type} (s : Slice T) : alloc.slice.Slice.into_vec s = ok s :=
  Keccak256Proofs.bind_of_eq (v := s) rfl _

/-- `Vec::extend_from_slice` of scalars, with room. -/
theorem extend_from_slice_eq (v : alloc.vec.Vec field.E) (s : Slice field.E)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    ∃ r : alloc.vec.Vec field.E,
      alloc.vec.Vec.extend_from_slice field.E.Insts.CoreCloneClone v s = ok r ∧
      r.val = v.val ++ s.val := by
  have hl : (v.val ++ s.val).length ≤ Usize.max := by simpa using h
  have hm : List.mapM field.E.Insts.CoreCloneClone.clone s.val = ok s.val :=
    Keccak256Proofs.mapM_ok_id _ E.clone_spec _
  refine ⟨Slice.from _ hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  unfold alloc.vec.Vec.extend_from_slice rust_primitives.sequence.seq_extend
  simp only [hm, RustM.match.ok, dite_eq_left_of_eq_true (eq_true hl)]
  exact Aeneas.Std.bind_ok _ _

theorem usize_sub_eq (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  have : (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
    step as ⟨z, hz⟩
    scalar_tac
  exact Keccak256Proofs.Permutation.exists_of_spec this

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

/-- A slice's iterator gives its last element from the back. -/
theorem iter_next_back_snoc {T : Type} (s : Slice T) (xs : List T) (x : T)
    (hs : s.val = xs ++ [x]) :
    ∃ s' : Slice T,
      core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back s =
        ok (some x, s') ∧ s'.val = xs := by
  have hlen : (Slice.len s).val = xs.length + 1 := by simp [hs]
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    omega
  obtain ⟨i, hi, hiv⟩ := usize_sub_eq (Slice.len s) 1#usize (by rw [hlen]; scalar_tac)
  replace hiv : i.val = xs.length := by rw [hiv, hlen]; rfl
  have hxl : xs.length ≤ Usize.max := by
    have := s.property
    rw [hs] at this
    simp at this
    omega
  have hrm : rust_primitives.sequence.seq_remove s i = ok (x, Slice.from xs hxl) := by
    have hlt : i.val < s.val.length := by rw [hs, hiv]; simp
    simp only [rust_primitives.sequence.seq_remove, dite_eq_left_of_eq_true (eq_true hlt)]
    congr 2
    · simp [hs, hiv]
    · congr 1
      simp [hs, hiv]
  refine ⟨Slice.from xs hxl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
  refine (Keccak256Proofs.bind_of_eq (v := Slice.len s) rfl _).trans ?_
  rw [ite_eq_right hne]
  refine (Keccak256Proofs.bind_of_eq hi _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hrm _).trans rfl

/-- A slice's iterator, once every element is taken, gives none from the back. -/
theorem iter_next_back_nil {T : Type} (s : Slice T) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back s =
      ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back,
    rust_primitives.sequence.seq_len, h0]
  rfl

/-- `Vec::clone`'s loop: the elements left, pushed after those cloned so far. -/
theorem vec_clone_loop {T : Type} (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = ok x) :
    ∀ (l : List T) (iter acc : Slice T), iter.val = l →
      acc.val.length + l.length ≤ Usize.max →
      ∃ r : Slice T, alloc.vec.Vec.Insts.CoreCloneClone.clone_loop inst iter acc = ok r ∧
        r.val = acc.val ++ l := by
  intro l
  induction l with
  | nil =>
    intro iter acc hl _
    refine ⟨acc, ?_, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    exact (Keccak256Proofs.bind_of_eq (iter_next_nil iter hl) _).trans rfl
  | cons x l ih =>
    intro iter acc hl hlen
    obtain ⟨iter', hnext, hl'⟩ := iter_next_cons iter x l hl
    obtain ⟨acc1, hpush', hacc1⟩ := seq_push_eq acc x (by
      simp only [List.length_cons] at hlen
      omega)
    obtain ⟨r, hr, hrv⟩ := ih iter' acc1 hl' (by
      rw [hacc1]
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega)
    refine ⟨r, ?_, by rw [hrv, hacc1, List.append_assoc]; rfl⟩
    refine (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) ?_).trans hr
    show alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body inst iter acc = _
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (hclone x) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hpush' _).trans rfl

/-- `Vec::clone` of a vector whose elements' `clone` returns its argument. -/
theorem vec_clone_eq {T : Type} (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.Vec.Insts.CoreCloneClone.clone inst v = ok v := by
  obtain ⟨r, hr, hrv⟩ := vec_clone_loop inst hclone v.val v (Slice.new T) rfl (by
    have := v.property
    simpa using this)
  have hrv' : r = v := Slice.ext _ _ (by rw [hrv]; rfl)
  subst hrv'
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  refine (Keccak256Proofs.bind_of_eq (v := Slice.new T) rfl _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (vec_deref_eq r) _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (slice_iter_eq r) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hr _).trans rfl

/-- `MerklePath::clone` returns the path. -/
theorem merkle_path_clone (p : merkle.MerklePath) :
    merkle.MerklePath.Insts.CoreCloneClone.clone p = ok p := by
  unfold merkle.MerklePath.Insts.CoreCloneClone.clone
  refine (Keccak256Proofs.bind_of_eq (v := p.leaf_index) rfl _).trans ?_
  refine (Keccak256Proofs.bind_of_eq
    (vec_clone_eq field.K.Insts.CoreCloneClone K.clone_spec p.leaf) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (vec_clone_eq (core.Array.Insts.CoreCloneClone 32#usize
    core.U8.Insts.CoreCloneClone) (Keccak256Proofs.array_clone _ fun _ ↦ rfl) p.siblings) _).trans
    rfl

end Transcript.Reads

end VerifierProofs
