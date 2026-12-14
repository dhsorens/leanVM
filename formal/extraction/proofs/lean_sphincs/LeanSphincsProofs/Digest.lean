import LeanSphincsProofs.Hash

/-!
# The message digest

`index_and_leaves` (`message_digest`, then `digest_fields`) computes the statement's index and FORS
leaf indices (`Sphincs.messageDigest`): one Keccak-256 call on `R ‖ P ‖ root ‖ FRAME ‖ M`
(`digest_input`), read as FIPS 205's Algorithm 19 reads it.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open LeanVM.Semantics (KeccakState)
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

namespace Digest

/-! ## The framing -/

theorem context_bytes : bytes hash.CONTEXT.val = contextString := by
  simp [hash.CONTEXT, bytes, b8, contextString]

/-- **`FRAME`** is the statement's `messageFrame`. -/
theorem frame_eq : ∃ a, hash.FRAME = ok a ∧ bytes a.val = messageFrame := by
  obtain ⟨a, ha, hb⟩ := frame_spec 42#usize hash.CONTEXT.to_slice (by simp [Slice.length])
    (by simp [Slice.length])
  refine ⟨a, ?_, ?_⟩
  · unfold hash.FRAME
    exact (Aeneas.Std.bind_ok _ _).trans ha
  · have hv : hash.CONTEXT.to_slice.val = hash.CONTEXT.val := by simp [Array.to_slice]
    have hl : hash.CONTEXT.to_slice.length = 40 := by simp [Slice.length]
    rw [hb, hv, hl, context_bytes]
    rfl

/-! ## The digest's input -/

/-- A stretch of a list overwritten: what is before it and the stretch, and what is after. -/
theorem setSlice!_take_drop {α : Type} (l s : List α) (i n : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s ∧
      (l.setSlice! i s).drop (i + s.length + n) = l.drop (i + s.length + n) := by
  have e : l.setSlice! i s = (l.take i ++ s) ++ l.drop (i + s.length) := by
    simp [List.setSlice!, Nat.min_eq_left (by omega : s.length ≤ l.length - i)]
  have hl : (l.take i ++ s).length = i + s.length := by simp; omega
  rw [e]
  refine ⟨List.take_left' hl, ?_⟩
  rw [List.drop_append, List.drop_of_length_le (by rw [hl]; omega), List.nil_append,
    List.drop_drop, hl]
  congr 1
  omega

/-- An iterator over an array's elements that has some left gives the first. -/
theorem into_iter_next_cons {T : Type} {N : Std.Usize} (s : core.array.iter.IntoIter T N) (x : T)
    (xs : List T) (hs : s.val = x :: xs) :
    ∃ s' : core.array.iter.IntoIter T N,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s =
        ok (core.option.Option.Some x, s') ∧ s'.val = xs := by
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    simp [hs] at this
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hs]
  exact ⟨_, rfl, slice_from_val _ _⟩

/-- An iterator over an array's elements that has none left gives none. -/
theorem into_iter_next_nil {T : Type} {N : Std.Usize} (s : core.array.iter.IntoIter T N)
    (hs : s.val = []) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next s =
      ok (core.option.Option.None, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, h0]

/-- `digest_input`'s loop: the parts left, written one after the other from `at`. -/
theorem digest_input_loop_eq : ∀ (parts : List (Slice Std.U8))
    (iter : core.array.iter.IntoIter (Slice Std.U8) 5#usize) (out : Array Std.U8 132#usize)
    (pos : Std.Usize), iter.val = parts →
    pos.val + ((parts.map (·.val)).flatten).length ≤ 132 →
    ∃ r, hash.digest_input_loop iter out pos = ok r ∧
      r.val = out.val.take pos.val ++ (parts.map (·.val)).flatten ++
        out.val.drop (pos.val + ((parts.map (·.val)).flatten).length)
  | [], iter, out, pos, hiter, _ => by
    refine ⟨out, ?_, by simp⟩
    have hbody : hash.digest_input_loop.body iter out pos = ok (.done out) := by
      simp [hash.digest_input_loop.body, into_iter_next_nil iter hiter]
    unfold hash.digest_input_loop
    rw [loop.eq_def]
    simp only [hbody, Aeneas.Std.bind_ok]
  | p :: ps, iter, out, pos, hiter, hlen => by
    have hout : out.val.length = 132 := by simp
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen
    obtain ⟨iter', hnext, hiter'⟩ := into_iter_next_cons iter p ps hiter
    have hadd : pos + p.len ⦃ r => r.val = pos.val + p.val.length ⦄ := by step*
    obtain ⟨e, he, hev⟩ := WP.spec_imp_exists hadd
    obtain ⟨s, back, hidx, hs, hback⟩ := array_index_mut_range out pos e (by omega) (by simp; omega)
    have hcopy := copy_from_slice_u8 s p (by
      show s.val.length = p.val.length
      rw [hs]; simp [List.slice]; omega)
    obtain ⟨hk, hd⟩ := setSlice!_take_drop out.val p.val pos.val ((ps.map (·.val)).flatten).length
      (by omega)
    obtain ⟨r, hr, hrv⟩ := digest_input_loop_eq ps iter' (back p) e hiter'
      (by rw [hev]; omega)
    have hbody : hash.digest_input_loop.body iter out pos = ok (.cont (iter', back p, e)) := by
      simp [hash.digest_input_loop.body, hnext, core.slice.Slice.len,
        rust_primitives.slice.slice_length, he, hidx, hcopy]
    refine ⟨r, ?_, ?_⟩
    · unfold hash.digest_input_loop at hr ⊢
      rw [loop.eq_def]
      simp only [hbody, Aeneas.Std.bind_ok]
      exact hr
    · rw [hrv, hback, hev, hk, hd]
      simp [List.append_assoc, Nat.add_assoc]


/-- **`digest_input`**: `R ‖ P ‖ root ‖ FRAME ‖ M`, the statement's `messageDigestInput`. -/
theorem digest_input_eq (r pk_seed root : Array Std.U8 18#usize) (m : Array Std.U8 36#usize) :
    ∃ a, hash.digest_input r pk_seed root m = ok a ∧
      bytes a.val =
        messageDigestInput (bytes r.val) (bytes pk_seed.val) (bytes root.val) (bytes m.val) := by
  obtain ⟨out, hout, houtv⟩ :=
    array_repeat 132#usize core.U8.Insts.CoreCloneClone (fun _ => rfl) 0#u8
  obtain ⟨F, hF, hFb⟩ := frame_eq
  obtain ⟨a, ha, hav⟩ := digest_input_loop_eq
    [r.to_slice, pk_seed.to_slice, root.to_slice, F.to_slice, m.to_slice]
    (Array.make 5#usize [r.to_slice, pk_seed.to_slice, root.to_slice, F.to_slice,
      m.to_slice]).to_slice out 0#usize (by simp [Array.to_slice]) (by simp [Array.to_slice])
  refine ⟨a, ?_, ?_⟩
  · simp [hash.digest_input, hout, hF, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice,
      core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      rust_primitives.sequence.seq_from_array]
    exact (Aeneas.Std.bind_ok _ _).trans ha
  · rw [hav]
    simp [messageDigestInput, ← hFb, houtv, Array.to_slice]

end Digest

variable {π : KeccakState → KeccakState}

open Digest in
/-- **`message_digest`**: Keccak-256 of the digest's input. -/
theorem message_digest_eq (H : HasherSpec π) (r pk_seed root : Array Std.U8 18#usize)
    (m : Array Std.U8 36#usize) :
    ∃ d, hash.message_digest r pk_seed root m = ok d ∧
      bytes d.val = Id.run (keccak (inId π)
        (messageDigestInput (bytes r.val) (bytes pk_seed.val) (bytes root.val) (bytes m.val))) := by
  obtain ⟨a, ha, hab⟩ := digest_input_eq r pk_seed root m
  obtain ⟨d, hd, hdb⟩ := H.hash a.to_slice
  refine ⟨d, ?_, ?_⟩
  · simp [hash.message_digest, ha, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, hd]
  · rw [hdb, keccak_inId, ← hab]
    simp [Array.to_slice]

namespace Digest


/-! ## The digest's fields -/

/-- Leading zero bytes do not change a big-endian number. -/
theorem toNat_zeros (n : ℕ) (l : List UInt8) :
    Sphincs.toNat (List.replicate n 0 ++ l) = Sphincs.toNat l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    simpa [Sphincs.toNat] using ih

/-- One more bit read off a number, most significant first. -/
theorem bits_snoc (B m j : ℕ) :
    B / 2 ^ m % 2 ^ (j + 1) = 2 * (B / 2 ^ (m + 1) % 2 ^ j) + B / 2 ^ m % 2 := by
  rw [Nat.pow_succ', Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- `digest_fields`'s `bit`: bit `p` of the digest, the most significant bit of a byte first. -/
theorem bit_call (d : Array Std.U8 32#usize) (p : Std.Usize) (hp : p.val < 256) :
    ∃ r : Std.Usize,
      scheme.digest_fields.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call d p = ok r ∧
        r.val = (d.val[p.val / 8]!).val / 2 ^ (7 - p.val % 8) % 2 := by
  have h : scheme.digest_fields.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call d p
      ⦃ r => r.val = (d.val[p.val / 8]!).val / 2 ^ (7 - p.val % 8) % 2 ⦄ := by
    unfold scheme.digest_fields.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
    step*
    simp only [core.Usize.Insts.CoreConvertFromU8.from, WP.spec_ok]
    have h5 : i5.val = i4.val % 2 := by
      rw [i5_post, UScalar.val_and]
      exact Nat.and_one_is_mod _
    have h1 : i1 = d.val[i.val]! := by rw [i1_post1, getElem!_pos d.val i.val i1_post]
    rw [i_post] at h1
    rw [UScalar.cast_val_eq, h5, i4_post, h1, i3_post, i2_post, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
      (Nat.le_trans (by decide : 2 ≤ 2 ^ 32) (Nat.pow_le_pow_right (by decide) numBits_ge)))
  exact WP.spec_imp_exists h


/-- The step of a FORS leaf index's fold: the bits read so far, and one more. -/
theorem leaf_step (d : Array Std.U8 32#usize) (c v j : Std.Usize) (hc : c.val < 16)
    (hj : j.val < 10) (hv : v.val < 2 ^ 10) :
    ∃ r : Std.Usize,
      scheme.digest_fields.closure_1.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeUsize.call_mut
        (d, c) (v, j) = ok (r, (d, c)) ∧
      r.val = 2 * v.val +
        (d.val[(10 * c.val + j.val) / 8]!).val / 2 ^ (7 - (10 * c.val + j.val) % 8) % 2 := by
  have h : scheme.digest_fields.closure_1.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeUsize.call_mut
      (d, c) (v, j) ⦃ r => r.2 = (d, c) ∧ r.1.val = 2 * v.val +
        (d.val[(10 * c.val + j.val) / 8]!).val / 2 ^ (7 - (10 * c.val + j.val) % 8) % 2 ⦄ := by
    unfold scheme.digest_fields.closure_1.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeUsize.call_mut
    simp only [internals.FORS_HEIGHT]
    step*
    · have := numBits_ge
      scalar_tac
    · obtain ⟨i4, hi4, hi4v⟩ := bit_call d i3 (by omega)
      rw [hi4]
      simp only [Aeneas.Std.bind_ok, lift, WP.spec_ok]
      have hs := usize_size_ge
      have h1 : i1.val = v.val <<< 1 := by
        rw [i1_post, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hb : i4.val < 2 ^ 1 := by rw [hi4v]; exact Nat.mod_lt _ (by decide)
      rw [UScalar.val_or, h1, ← Nat.shiftLeft_add_eq_or_of_lt hb, hi4v, i3_post, i2_post,
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      exact ⟨rfl, rfl⟩
  obtain ⟨⟨r, c'⟩, hr, hc', hrv⟩ := WP.spec_imp_exists h
  simp only at hc' hrv
  subst hc'
  exact ⟨r, hr, hrv⟩


/-- The first 20 bytes of the digest, as a number. -/
def leafBits (d : Array Std.U8 32#usize) : ℕ := Sphincs.toNat ((bytes d.val).take 20)

/-- Bit `p < 160` of the digest, as the statement reads it out of the number of its first 20
bytes. -/
theorem leafBits_bit (d : Array Std.U8 32#usize) (p : ℕ) (hp : p < 160) :
    (d.val[p / 8]!).val / 2 ^ (7 - p % 8) % 2 = leafBits d / 2 ^ (159 - p) % 2 := by
  have hd : d.val.length = 32 := by simp
  have hl : ((bytes d.val).take 20).length = 20 := by simp
  have h := toNat_bits ((bytes d.val).take 20) 20 (p / 8) (7 - p % 8) 1 hl (by omega) (by omega)
  rw [show 8 * (20 - 1 - p / 8) + (7 - p % 8) = 159 - p by omega, Nat.pow_one,
    getElem!_pos _ (p / 8) (by rw [hl]; omega), List.getElem_take] at h
  rw [leafBits, h, ← bytes_getElem! d.val (p / 8) (by omega),
    getElem!_pos (bytes d.val) (p / 8) (by simp; omega)]

/-- **A FORS leaf index**: `a` bits of the digest, the most significant first. -/
theorem leaf_call (d : Array Std.U8 32#usize) (c : Std.Usize) (hc : c.val < 16) :
    ∃ r : Std.Usize,
      scheme.digest_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut d c =
        ok (r, d) ∧
      r.val = leafBits d / 2 ^ (160 - 10 * (c.val + 1)) % 2 ^ 10 := by
  obtain ⟨r, hr, hrv⟩ := range_fold
    scheme.digest_fields.closure_1.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeUsize (d, c)
    10#usize (fun j (v : Std.Usize) => v.val = leafBits d / 2 ^ (160 - 10 * c.val - j) % 2 ^ j)
    (by
      intro j v hj hv
      have hj' : j.val < 10 := hj
      obtain ⟨r, hr, hrv⟩ := leaf_step d c v j hc hj' (by
        rw [hv]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      refine ⟨r, hr, ?_⟩
      rw [hrv, hv, leafBits_bit d _ (by omega), bits_snoc,
        show 159 - (10 * c.val + j.val) = 160 - 10 * c.val - (j.val + 1) by omega,
        show 160 - 10 * c.val - (j.val + 1) + 1 = 160 - 10 * c.val - j.val by omega])
    0#usize 0#usize (by decide) (by simp [Nat.mod_one])
  refine ⟨r, ?_, by rw [hrv]; congr 2⟩
  simp [scheme.digest_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut,
    internals.FORS_HEIGHT, hr]


/-! ## The constants -/

theorem MD_BYTES_eq : internals.MD_BYTES = ok 20#usize := by
  have h : internals.MD_BYTES ⦃ r => r = 20#usize ⦄ := by
    unfold internals.MD_BYTES internals.FORS_TREES internals.FORS_HEIGHT
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

theorem H_eq : internals.H = ok 28#usize := by
  have h : internals.H ⦃ r => r = 28#usize ⦄ := by
    unfold internals.H
    simp only [height_0, height_1, height_2, Aeneas.Std.bind_ok]
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr


/-- **`digest_fields`**: the index, 23 bits of bytes 20 to 22 then 5 bits of byte 23, and the 16
FORS leaf indices, 10 bits each of the first 20 bytes. -/
theorem digest_fields_eq (d : Array Std.U8 32#usize) :
    ∃ (idx : Std.U64) (leaves : Array Std.Usize 16#usize),
      scheme.digest_fields d = ok (idx, leaves) ∧
      idx.val = Sphincs.toNat (((bytes d.val).drop 20).take 3) % 2 ^ 23 * 2 ^ 5 +
        ((bytes d.val).getD 23 0).toNat % 2 ^ 5 ∧
      ∀ c < 16, (leaves.val[c]!).val = leafBits d / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10 := by
  have hd : d.val.length = 32 := by simp
  obtain ⟨leaves, hleaves, hlv⟩ := from_fn_pred 16#usize
    scheme.digest_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize d
    (fun c (r : Std.Usize) => r.val = leafBits d / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10)
    (fun i hi => leaf_call d i hi)
  obtain ⟨tb, htb, htbv⟩ := array_repeat 8#usize core.U8.Insts.CoreCloneClone (fun _ => rfl) 0#u8
  obtain ⟨s, back, hidx, hs, hback⟩ := array_index_mut_range_from tb 5#usize (by decide)
  have hadd : 20#usize + 3#usize ⦃ r => r.val = 23 ⦄ := by step*
  obtain ⟨e, he, hev⟩ := WP.spec_imp_exists hadd
  obtain ⟨s1, hs1, hs1v⟩ := array_index_range d { start := 20#usize, «end» := e }
    (by simp [hev]) (by simp [hev])
  have hcopy := copy_from_slice_u8 s s1 (by
    show s.val.length = s1.val.length
    rw [hs, hs1v, htbv]; simp [List.slice, hev, hd])
  have hmain : scheme.digest_fields d ⦃ r => r.2 = leaves ∧
      r.1.val = Sphincs.toNat (((bytes d.val).drop 20).take 3) % 2 ^ 23 * 2 ^ 5 +
        ((bytes d.val).getD 23 0).toNat % 2 ^ 5 ⦄ := by
    unfold scheme.digest_fields
    simp only [hleaves, htb, hidx, MD_BYTES_eq, he, hs1, H_eq, height_0,
      core.num.U64.from_be_bytes, rust_primitives.arithmetic.from_be_bytes_u64,
      core.U64.Insts.CoreConvertFromU8.from, Aeneas.Std.bind_ok]
    step*
    simp only [hcopy, Aeneas.Std.bind_ok]
    step*
    have h6 : i6.val = 2 ^ 23 := by rw [i6_post, i5_post]; simp [U64.size, U64.numBits]
    have h11 : i11.val = 2 ^ 5 := by rw [i11_post]; simp [U64.size, U64.numBits]
    have hb : bytes (back s1).val = List.replicate 5 0 ++ ((bytes d.val).drop 20).take 3 := by
      rw [hback, htbv, hs1v]
      simp [List.setSlice!, List.slice, hev, hd, bytes, List.map_take, List.map_drop, b8]
    have htree : tree.val = Sphincs.toNat (((bytes d.val).drop 20).take 3) % 2 ^ 23 := by
      rw [tree_post, UScalar.val_and, i7_post, h6, Nat.and_two_pow_sub_one_eq_mod,
        u64_from_be_bytes_val, hb, toNat_zeros]
    have h9 : i9.val = ((bytes d.val).getD 23 0).toNat := by
      rw [i9_post1]
      simp [hev, hd, bytes, b8]
    have hleaf : leaf.val = ((bytes d.val).getD 23 0).toNat % 2 ^ 5 := by
      rw [leaf_post, UScalar.val_and, i12_post, h11, Nat.and_two_pow_sub_one_eq_mod,
        UScalar.cast_val_eq, ← h9]
      congr 1
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i9.hBounds (by decide))
    have h13 : i13.val = tree.val <<< 5 := by
      rw [i13_post, Nat.shiftLeft_eq]
      apply Nat.mod_eq_of_lt
      have : tree.val < 2 ^ 23 := by rw [htree]; exact Nat.mod_lt _ (by decide)
      have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      omega
    rw [i14_post, UScalar.val_or, h13,
      ← Nat.shiftLeft_add_eq_or_of_lt (by rw [hleaf]; exact Nat.mod_lt _ (by decide)),
      Nat.shiftLeft_eq, htree, hleaf]
  obtain ⟨⟨idx, lv⟩, hr, hlv', hidxv⟩ := WP.spec_imp_exists hmain
  simp only at hlv' hidxv
  subst hlv'
  exact ⟨idx, lv, hr, hidxv, hlv⟩

end Digest

open Digest in
/-- **`index_and_leaves`** computes the statement's `messageDigest`: the index of the bottom leaf,
below `2^28`, and the 16 FORS leaf indices, each below `2^10`. -/
theorem index_and_leaves_eq (H : HasherSpec π) (pk_seed root r : Array Std.U8 18#usize)
    (m : Array Std.U8 36#usize) :
    ∃ (idx : Std.U64) (leaves : Array Std.Usize 16#usize),
      scheme.index_and_leaves pk_seed root r m = ok (idx, leaves) ∧
      Id.run (messageDigest (inId π) (bytes r.val) (bytes pk_seed.val) (bytes root.val)
        (bytes m.val)) = (idx.val, leaves.val.map (·.val)) ∧
      idx.val < 2 ^ 28 ∧ ∀ c < 16, (leaves.val[c]!).val < 2 ^ 10 := by
  obtain ⟨d, hd, hdb⟩ := message_digest_eq H r pk_seed root m
  obtain ⟨idx, leaves, hf, hidx, hlv⟩ := digest_fields_eq d
  refine ⟨idx, leaves, ?_, ?_, ?_, ?_⟩
  · simp only [scheme.index_and_leaves, hd, Aeneas.Std.bind_ok, hf]
  · have hrun : Id.run (messageDigest (inId π) (bytes r.val) (bytes pk_seed.val) (bytes root.val)
        (bytes m.val)) =
        (Sphincs.toNat (((bytes d.val).drop 20).take 3) % 2 ^ 23 * 2 ^ 5 +
          ((bytes d.val).getD 23 0).toNat % 2 ^ 5,
        (List.range 16).map fun c =>
          Sphincs.toNat ((bytes d.val).take 20) / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10) := by
      rw [hdb]
      rfl
    rw [hrun, ← hidx]
    refine Prod.ext rfl ?_
    apply List.ext_getElem
    · simp
    · intro c h1 h2
      have hc : c < 16 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      have h := hlv c hc
      rw [getElem!_pos leaves.val c (by simpa using hc)] at h
      exact h.symm
  · rw [hidx]
    have h1 := Nat.mod_lt (Sphincs.toNat (((bytes d.val).drop 20).take 3)) (by decide : 0 < 2 ^ 23)
    have h2 := Nat.mod_lt ((bytes d.val).getD 23 0).toNat (by decide : 0 < 2 ^ 5)
    omega
  · intro c hc
    rw [hlv c hc]
    exact Nat.mod_lt _ (by decide)

end LeanSphincsProofs
