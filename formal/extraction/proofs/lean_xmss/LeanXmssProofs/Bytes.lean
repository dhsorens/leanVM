import LeanXmssProofs.Theorem

/-!
# The byte parsers

The crate's `from_bytes` of a public key and of a signature, as extracted, return on every input
of their length, and what they return stands for (`toPublicKey`, `toSignature`) the bytes they
were given: the statement's key and signature are their bytes (`formal/Statement/LeanXmss.lean`).
With the theorem about `verify` (`Theorem.lean`), the extracted verifier on raw bytes is the
statement's verification of those bytes, `verify_bytes_eq_verifyWithKeccak`.

`LeanXmssPublicKey::from_bytes` and `take` are extracted as written;
`LeanXmssSignature::from_bytes` as the crate's patch 02 rewrites it, by offsets. `take` rests on a
hand-written model of `split_first_chunk` (`CoreModelsExt/Slices.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open lean_xmss
open Keccak256Proofs

namespace LeanXmssProofs

/-! ## The library models and the cursor -/

/-- `&s[b..]`. -/
theorem slice_index_range_from {α : Type} (s : Slice α) (b : Std.Usize) (hb : b.val ≤ s.length) :
    ∃ r, core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α) s
      { start := b } = ok r ∧ r.val = s.val.drop b.val := by
  simp [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, hb,
    List.slice]

/-- `take`: the first `L` bytes, and the rest. -/
theorem take_spec (L : Std.Usize) (s : Slice Std.U8) (h : L.val ≤ s.length) :
    ∃ a r, scheme.take L s = ok (a, r) ∧ a.val = s.val.take L.val ∧ r.val = s.val.drop L.val := by
  simp [scheme.take, core.slice.Slice.split_first_chunk, core.option.Option.unwrap, h]

/-- `at`: the `L` bytes from `offset`. -/
theorem at_spec (L : Std.Usize) (s : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + L.val ≤ s.length) :
    ∃ a, scheme.at L s offset = ok a ∧ a.val = (s.val.drop offset.val).take L.val := by
  have h' : offset.val + L.val ≤ s.val.length := h
  obtain ⟨r, hr, hrv⟩ := slice_index_range_from s offset (by omega)
  obtain ⟨a, r', ha, hav, -⟩ := take_spec L r (by
    show L.val ≤ r.val.length
    rw [hrv, List.length_drop]; omega)
  refine ⟨a, ?_, by rw [hav, hrv]⟩
  simp only [scheme.at, hr, ha, Aeneas.Std.bind_ok]
  rfl

/-! ## The signature's fields, by offsets -/

/-- The chain values take `V * N = 1024` bytes. -/
theorem chain_values_size : (64#usize * hash.N : RustM Std.Usize) = ok 1024#usize := by
  have h : (64#usize * hash.N : RustM Std.Usize) ⦃ r => r = 1024#usize ⦄ := by
    unfold hash.N
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The path starts 1040 bytes after the leaf index. -/
theorem path_offset :
    (internals.RANDOMIZER_LEN + 1024#usize : RustM Std.Usize) = ok 1040#usize := by
  have h : (internals.RANDOMIZER_LEN + 1024#usize : RustM Std.Usize) ⦃ r => r = 1040#usize ⦄ := by
    unfold internals.RANDOMIZER_LEN
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The path takes `LOG_LIFETIME * N = 512` bytes. -/
theorem path_size : (LOG_LIFETIME * hash.N : RustM Std.Usize) = ok 512#usize := by
  have h : (LOG_LIFETIME * hash.N : RustM Std.Usize) ⦃ r => r = 512#usize ⦄ := by
    unfold LOG_LIFETIME hash.N
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The fields after the leaf index take 1552 bytes. -/
theorem fields_size : (1040#usize + 512#usize : RustM Std.Usize) = ok 1552#usize := by
  have h : (1040#usize + 512#usize : RustM Std.Usize) ⦃ r => r = 1552#usize ⦄ := by
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The closure of the chain values: chain `n`'s 16 bytes, after the randomizer. -/
theorem chain_value_closure (s : Slice Std.U8) (hs : 1552 ≤ s.val.length) (n : Std.Usize)
    (hn : n.val < 64) :
    ∃ a, scheme.LeanXmssSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n = ok (a, s) ∧ a.val = (s.val.drop (16 + 16 * n.val)).take 16 := by
  have h : scheme.LeanXmssSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n ⦃ r => r.2 = s ∧ r.1.val = (s.val.drop (16 + 16 * n.val)).take 16 ⦄ := by
    unfold scheme.LeanXmssSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      hash.N internals.RANDOMIZER_LEN
    step*
    obtain ⟨a, ha, hav⟩ := at_spec 16#usize s i1 (by
      show i1.val + 16 ≤ s.val.length
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by rw [hav, i1_post, i_post]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- The closure of the path: node `n`'s 16 bytes, after the randomizer and the 64 chain
values. -/
theorem path_node_closure (s : Slice Std.U8) (hs : 1552 ≤ s.val.length) (n : Std.Usize)
    (hn : n.val < 32) :
    ∃ a, scheme.LeanXmssSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n = ok (a, s) ∧ a.val = (s.val.drop (1040 + 16 * n.val)).take 16 := by
  have h : scheme.LeanXmssSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n ⦃ r => r.2 = s ∧ r.1.val = (s.val.drop (1040 + 16 * n.val)).take 16 ⦄ := by
    unfold scheme.LeanXmssSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    simp only [v_eq, Aeneas.Std.bind_ok]
    unfold hash.N internals.RANDOMIZER_LEN
    step*
    obtain ⟨a, ha, hav⟩ := at_spec 16#usize s i4 (by
      show i4.val + 16 ≤ s.val.length
      scalar_tac)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i4.val = 1040 + 16 * n.val by scalar_tac]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-! ## The public key -/

/-- `&a[b..]`. -/
theorem array_index_range_from {α : Type} {N : Std.Usize} (a : Array α N) (b : Std.Usize)
    (hb : b.val ≤ N.val) :
    ∃ s, core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α))
      a { start := b } = ok s ∧ s.val = a.val.drop b.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, hb,
    List.slice]

/-- `&a[..]`. -/
theorem array_index_range_full {α : Type} {N : Std.Usize} (a : Array α N) :
    ∃ s, core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice α))
      a () = ok s ∧ s.val = a.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice.get]

/-- `<[u8; 16]>::try_from(s)` on a slice of 16 bytes: those bytes. -/
theorem try_from_16 (s : Slice Std.U8) (hs : s.val.length = 16) :
    ∃ a : Array Std.U8 16#usize,
      core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
        16#usize core.U8.Insts.CoreMarkerCopy s = ok (.Ok a) ∧ a.val = s.val := by
  have hgo := try_from_go 16#usize core.U8.Insts.CoreMarkerCopy 16 s (by simp [Slice.length, hs])
  have hlen : s.len = 16#usize := by
    apply UScalar.eq_of_val_eq
    simp [hs]
  have hl : (List.take 16 s.val).length = 16 := by simp [hs]
  refine ⟨Array.from _ hl, ?_, by simp [← hs]⟩
  simp [core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from,
    rust_primitives.slice.slice_length, rust_primitives.slice.array_from_fn, hlen]
  erw [hgo]
  erw [Aeneas.Std.bind_ok]
  simp only [hl, ↓reduceDIte]
  exact Aeneas.Std.bind_ok _ _

/-- **The parser of a public key returns on every 32 bytes, and what it returns stands for those
bytes.** -/
theorem publicKey_from_bytes (b : Array Std.U8 32#usize) :
    ∃ pk, lean_xmss.scheme.LeanXmssPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b := by
  have hb : b.val.length = 32 := by simp
  obtain ⟨s, hs, hsv⟩ := array_index_range_to b 16#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := array_index_range_from b 16#usize (by decide)
  obtain ⟨a, ha, hav⟩ := try_from_16 s (by rw [hsv]; simp [hb])
  obtain ⟨a1, ha1, ha1v⟩ := try_from_16 s1 (by rw [hs1v]; simp [hb])
  refine ⟨⟨a, a1⟩, ?_, ?_⟩
  · unfold scheme.LeanXmssPublicKey.from_bytes hash.N
    simp only [hs, hs1, ha, ha1, core.result.Result.unwrap, Aeneas.Std.bind_ok]
  · have hbytes : publicKeyBytes ⟨a, a1⟩ = bytes b.val := by
      show bytes a.val ++ bytes a1.val = bytes b.val
      rw [hav, hsv, ha1v, hs1v]
      simp only [bytes, ← List.map_append]
      exact congrArg _ (List.take_append_drop 16 b.val)
    simp only [toPublicKey, publicKeyOfBytes, hbytes]

/-! ## The signature -/

/-- `u32::from_le_bytes`: the number its bytes spell. -/
theorem u32_from_le_bytes_val (a : Array Std.U8 4#usize) :
    (Aeneas.Std.core.num.U32.from_le_bytes a).val = leNat (bytes a.val) := by
  have h : ∀ l : List Std.U8, (l.map U8.bv).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      leNat (bytes l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, bytes, leNat_cons]; rfl
  simp only [Aeneas.Std.core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat, h]

/-- **The parser of a signature returns on every 1556 bytes, and what it returns stands for those
bytes.** The parser's closing assertion, that no byte is left, holds. -/
theorem signature_from_bytes (b : Array Std.U8 1556#usize) :
    ∃ sig, lean_xmss.scheme.LeanXmssSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b := by
  have hb : b.val.length = 1556 := by simp
  obtain ⟨rest, hrest, hrestv⟩ := array_index_range_full b
  obtain ⟨a, rest1, ha, hav, hrest1⟩ := take_spec 4#usize rest (by
    show 4 ≤ rest.val.length
    rw [hrestv, hb]; decide)
  have h4 : (4#usize).val = 4 := rfl
  rw [hrestv, h4] at hav hrest1
  have hlen1 : rest1.val.length = 1552 := by rw [hrest1, List.length_drop, hb]
  obtain ⟨rest2, hrest2, hrest2v⟩ := slice_index_range_from rest1 1552#usize (by
    show 1552 ≤ rest1.val.length
    omega)
  obtain ⟨r, hr, hrv⟩ := at_spec 16#usize rest1 0#usize (by
    show 0 + 16 ≤ rest1.val.length
    omega)
  obtain ⟨cv, hcv, hcvv⟩ := from_fn_pred 64#usize
    scheme.LeanXmssSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816 rest1
    (fun n a => a.val = (rest1.val.drop (16 + 16 * n)).take 16)
    (fun i hi => chain_value_closure rest1 (by omega) i hi)
  obtain ⟨path, hpath, hpathv⟩ := from_fn_pred 32#usize
    scheme.LeanXmssSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816
    rest1 (fun n a => a.val = (rest1.val.drop (1040 + 16 * n)).take 16)
    (fun i hi => path_node_closure rest1 (by omega) i hi)
  have hempty : core.slice.Slice.is_empty rest2 = ok true := by
    have h0 : rest2.val.length = 0 := by
      rw [hrest2v, List.length_drop, hlen1]
      rfl
    simp [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      Slice.len, h0]
    rfl
  have hle : core.num.U32.from_le_bytes a = ok (Aeneas.Std.core.num.U32.from_le_bytes a) := rfl
  refine ⟨⟨Aeneas.Std.core.num.U32.from_le_bytes a, r, cv, path⟩, ?_, ?_⟩
  · simp [scheme.LeanXmssSignature.from_bytes, hrest, ha, hle, v_eq, chain_values_size,
      path_offset, path_size, fields_size, hrest2, hr, hcv, hpath, hempty, massert]
  · have hcvl : cv.val.length = 64 := by simp
    have hpl : path.val.length = 32 := by simp
    have hidx : littleEndianBytes 4
        (BitVec.ofNat 32 (Aeneas.Std.core.num.U32.from_le_bytes a).val) = bytes a.val := by
      rw [u32_from_le_bytes_val]
      exact littleEndianBytes_leNat 4 (bytes a.val) (by simp)
    have hfc : (cv.val.map Array.val).flatten = (rest1.val.drop 16).take 1024 := by
      rw [flatten_of_chunks Array.val 16 rest1.val cv.val 16
        (fun i hi => hcvv i (by rw [hcvl] at hi; exact hi)), hcvl]
    have hfp : (path.val.map Array.val).flatten = rest1.val.drop 1040 := by
      rw [flatten_of_chunks Array.val 16 rest1.val path.val 1040
        (fun i hi => hpathv i (by rw [hpl] at hi; exact hi)), hpl]
      exact List.take_of_length_le (by rw [List.length_drop, hlen1])
    have hsplit : rest1.val =
        rest1.val.take 16 ++ ((rest1.val.drop 16).take 1024 ++ rest1.val.drop 1040) := by
      conv_lhs => rw [← List.take_append_drop 16 rest1.val,
        ← List.take_append_drop 1024 (rest1.val.drop 16), List.drop_drop]
    have hbytes : signatureBytes ⟨Aeneas.Std.core.num.U32.from_le_bytes a, r, cv, path⟩ =
        bytes b.val := by
      show littleEndianBytes 4 (BitVec.ofNat 32 (Aeneas.Std.core.num.U32.from_le_bytes a).val) ++
        bytes r.val ++ bytes ((cv.val.map Array.val).flatten) ++
        bytes ((path.val.map Array.val).flatten) = bytes b.val
      have hrv' : r.val = rest1.val.take 16 := hrv
      rw [hidx, hfc, hfp, hrv', hav]
      simp only [bytes, ← List.map_append, List.append_assoc]
      refine congrArg _ ?_
      rw [← hsplit, hrest1]
      exact List.take_append_drop 4 b.val
    simp only [toSignature, signatureOfBytes, hbytes]

/-! ## Verification, on bytes -/

/-- **The extracted verifier, on bytes, is the statement's verification of those bytes**:
parsing the public key and the signature with the crate's `from_bytes`, then `verify`, returns on
every input, and returns `LeanXmss.verifyWithKeccak` on the key, the message and the signature
that those bytes are. -/
theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 32#usize) (m : Array Std.U8 32#usize)
    (sig : Array Std.U8 1556#usize) :
    (do let pk' ← lean_xmss.scheme.LeanXmssPublicKey.from_bytes pk
        let sig' ← lean_xmss.scheme.LeanXmssSignature.from_bytes sig
        lean_xmss.scheme.verify pk' m sig') =
      ok (LeanXmss.verifyWithKeccak (publicKeyOfBytes pk) (toMessage m) (signatureOfBytes sig)) := by
  obtain ⟨pk', hpk, hpkv⟩ := publicKey_from_bytes pk
  obtain ⟨sig', hsig, hsigv⟩ := signature_from_bytes sig
  rw [hpk]
  erw [Aeneas.Std.bind_ok]
  rw [hsig]
  erw [Aeneas.Std.bind_ok]
  rw [verify_eq_verifyWithKeccak, hpkv, hsigv]

end LeanXmssProofs
