import LeanXmssProofs.Theorem
import Wire

/-!
# The byte parsers

The crate's `from_bytes` of a public key and of a signature, as extracted, read their bytes the
way the decoders of `Wire.Xmss` do (`../wire`): each returns on every input of its length, and what
it returns stands for (`toPublicKey`, `toSignature`) the decoded value. With the theorem about
`verify` (`Theorem.lean`), the extracted verifier on raw bytes is the statement's verification of
the decoded bytes, `verify_bytes_eq_verifyWithKeccak`.

`LeanXmssPublicKey::from_bytes`, `LeanXmssSignature::from_bytes` and `take` are extracted as
written; `LayerSignature::read` as the crate's patch 02 rewrites it, by offsets. `take` rests on a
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

/-- `LAYER_SIG_SIZE` is 1200. -/
theorem layer_sig_size : LAYER_SIG_SIZE = ok 1200#usize := by
  have h : LAYER_SIG_SIZE ⦃ r => r = 1200#usize ⦄ := by
    unfold LAYER_SIG_SIZE
    simp only [v_eq, Aeneas.Std.bind_ok]
    unfold hash.N internals.RANDOMIZER_LEN internals.LAYER_HEIGHT
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The closure of a layer's chain values: chain `n`'s 16 bytes, after the randomizer. -/
theorem read_chain_closure (s : Slice Std.U8) (hs : 1200 ≤ s.val.length) (n : Std.Usize)
    (hn : n.val < 58) :
    ∃ a, scheme.LayerSignature.read.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n = ok (a, s) ∧ a.val = (s.val.drop (16 + 16 * n.val)).take 16 := by
  have h : scheme.LayerSignature.read.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n ⦃ r => r.2 = s ∧ r.1.val = (s.val.drop (16 + 16 * n.val)).take 16 ⦄ := by
    unfold scheme.LayerSignature.read.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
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

/-- The closure of a layer's path: node `n`'s 16 bytes, after the randomizer and the 58 chain
values. -/
theorem read_path_closure (s : Slice Std.U8) (hs : 1200 ≤ s.val.length) (n : Std.Usize)
    (hn : n.val < 16) :
    ∃ a, scheme.LayerSignature.read.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n = ok (a, s) ∧ a.val = (s.val.drop (944 + 16 * n.val)).take 16 := by
  have h : scheme.LayerSignature.read.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      s n ⦃ r => r.2 = s ∧ r.1.val = (s.val.drop (944 + 16 * n.val)).take 16 ⦄ := by
    unfold scheme.LayerSignature.read.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    simp only [v_eq, Aeneas.Std.bind_ok]
    unfold hash.N internals.RANDOMIZER_LEN
    step*
    obtain ⟨a, ha, hav⟩ := at_spec 16#usize s i4 (by
      show i4.val + 16 ≤ s.val.length
      scalar_tac)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i4.val = 944 + 16 * n.val by scalar_tac]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- **`LayerSignature::read`** on at least 1200 bytes: the randomizer is the first 16, chain
value `i` the 16 from `16 + 16 i`, path node `j` the 16 from `944 + 16 j`, and the rest is what
follows the 1200. -/
theorem read_spec (s : Slice Std.U8) (hs : 1200 ≤ s.val.length) :
    ∃ layer rest, scheme.LayerSignature.read s = ok (layer, rest) ∧
      rest.val = s.val.drop 1200 ∧
      layer.randomizer.val = (s.val.drop 0).take 16 ∧
      (∀ i < 58, (layer.chain_values.val[i]!).val = (s.val.drop (16 + 16 * i)).take 16) ∧
      (∀ j < 16, (layer.path.val[j]!).val = (s.val.drop (944 + 16 * j)).take 16) := by
  obtain ⟨rest, hrest, hrestv⟩ := slice_index_range_from s 1200#usize hs
  obtain ⟨r, hr, hrv⟩ := at_spec 16#usize s 0#usize (by
    show 0 + 16 ≤ s.val.length
    omega)
  obtain ⟨cv, hcv, hcvv⟩ := from_fn_pred 58#usize
    scheme.LayerSignature.read.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816 s
    (fun n a => a.val = (s.val.drop (16 + 16 * n)).take 16)
    (fun i hi => read_chain_closure s hs i hi)
  obtain ⟨path, hpath, hpathv⟩ := from_fn_pred 16#usize
    scheme.LayerSignature.read.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816 s
    (fun n a => a.val = (s.val.drop (944 + 16 * n)).take 16)
    (fun i hi => read_path_closure s hs i hi)
  refine ⟨⟨r, cv, path⟩, rest, ?_, hrestv, hrv, hcvv, hpathv⟩
  simp only [scheme.LayerSignature.read, layer_sig_size, hrest, hr, hcv, hpath, Aeneas.Std.bind_ok]

/-! ## Bytes read as the decoders read them -/

/-- The decoders' little-endian number is the proofs'. -/
theorem leNatBytes_eq (l : List UInt8) : Wire.leNatBytes l = leNat l := rfl

/-- A digest read off Rust bytes at an offset is the decoders' 128-bit value at that offset. -/
theorem toDigest_slice (a : Array Std.U8 16#usize) (l : List Std.U8) (off : ℕ)
    (h : a.val = (l.drop off).take 16) :
    toDigest a = BitVec.ofNat 128 (Wire.leNatBytes (Wire.sliceBytes (bytes l) off 16)) := by
  rw [toDigest, h, leNatBytes_eq]
  simp only [bytes, Wire.sliceBytes, List.map_take, List.map_drop]
  rfl

/-- A layer read off Rust bytes at an offset is the decoders' layer at that offset. -/
theorem toLayerSignature_slice (layer : scheme.LayerSignature) (l : List Std.U8) (off : ℕ)
    (hr : layer.randomizer.val = (l.drop off).take 16)
    (hc : ∀ i < 58, (layer.chain_values.val[i]!).val = (l.drop (off + 16 + 16 * i)).take 16)
    (hp : ∀ j < 16, (layer.path.val[j]!).val = (l.drop (off + 944 + 16 * j)).take 16) :
    toLayerSignature layer =
      { randomizer := BitVec.ofNat 128 (Wire.leNatBytes (Wire.sliceBytes (bytes l) off 16))
        chainValues := fun i =>
          BitVec.ofNat 128 (Wire.leNatBytes (Wire.sliceBytes (bytes l) (off + 16 + 16 * i.val) 16))
        authenticationPath := fun j =>
          BitVec.ofNat 128
            (Wire.leNatBytes (Wire.sliceBytes (bytes l) (off + 944 + 16 * j.val) 16)) } := by
  simp only [toLayerSignature, toDigest_slice _ l off hr]
  congr 1
  · funext i
    exact toDigest_slice _ l _ (hc i.val i.isLt)
  · funext j
    exact toDigest_slice _ l _ (hp j.val j.isLt)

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

/-- **The parser of a public key returns on every 32 bytes, and what it returns stands for the
decoded key.** -/
theorem publicKey_from_bytes (b : Array Std.U8 32#usize) :
    ∃ pk, lean_xmss.scheme.LeanXmssPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = Wire.Xmss.decodePk (bytes b.val) := by
  have hb : b.val.length = 32 := by simp
  obtain ⟨s, hs, hsv⟩ := array_index_range_to b 16#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := array_index_range_from b 16#usize (by decide)
  obtain ⟨a, ha, hav⟩ := try_from_16 s (by rw [hsv]; simp [hb])
  obtain ⟨a1, ha1, ha1v⟩ := try_from_16 s1 (by rw [hs1v]; simp [hb])
  refine ⟨⟨a, a1⟩, ?_, ?_⟩
  · unfold scheme.LeanXmssPublicKey.from_bytes hash.N
    simp only [hs, hs1, ha, ha1, core.result.Result.unwrap, Aeneas.Std.bind_ok]
  · simp only [toPublicKey, Wire.Xmss.decodePk]
    rw [toDigest_slice a b.val 0 (by rw [hav, hsv]; rfl),
      toDigest_slice a1 b.val 16 (by rw [ha1v, hs1v, List.take_of_length_le (by simp [hb])]; rfl)]

/-! ## The message -/

/-- **A Rust message stands for the decoded message.** -/
theorem toMessage_eq_decodeMsg (m : Array Std.U8 32#usize) :
    toMessage m = Wire.Xmss.decodeMsg (bytes m.val) := by
  have hm : (bytes m.val).length = 32 := by simp
  rw [toMessage, Wire.Xmss.decodeMsg, leNatBytes_eq, Wire.sliceBytes, List.drop_zero,
    List.take_of_length_le (by omega)]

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

/-- **The parser of a signature returns on every 2404 bytes, and what it returns stands for the
decoded signature.** The parser's closing assertion, that no byte is left, holds. -/
theorem signature_from_bytes (b : Array Std.U8 2404#usize) :
    ∃ sig, lean_xmss.scheme.LeanXmssSignature.from_bytes b = ok sig ∧
      toSignature sig = Wire.Xmss.decodeSig (bytes b.val) := by
  have hb : b.val.length = 2404 := by simp
  obtain ⟨rest, hrest, hrestv⟩ := array_index_range_full b
  obtain ⟨a, rest1, ha, hav, hrest1⟩ := take_spec 4#usize rest (by
    show 4 ≤ rest.val.length
    rw [hrestv, hb]; decide)
  have h4 : (4#usize).val = 4 := rfl
  rw [hrestv, h4] at hav hrest1
  obtain ⟨bottom, rest2, hbottom, hrest2, hbr, hbc, hbp⟩ := read_spec rest1 (by
    rw [hrest1, List.length_drop, hb]; decide)
  obtain ⟨top, rest3, htop, hrest3, htr, htc, htp⟩ := read_spec rest2 (by
    rw [hrest2, hrest1, List.length_drop, List.length_drop, hb])
  rw [hrest2, hrest1] at htr htc htp hrest3
  rw [hrest1] at hbr hbc hbp
  simp only [List.drop_drop] at hbr hbc hbp htr htc htp hrest3
  have hempty : core.slice.Slice.is_empty rest3 = ok true := by
    have h0 : rest3.val.length = 0 := by rw [hrest3, List.length_drop, hb]
    simp [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      Slice.len, h0]
    rfl
  refine ⟨⟨Aeneas.Std.core.num.U32.from_le_bytes a, bottom, top⟩, ?_, ?_⟩
  · unfold scheme.LeanXmssSignature.from_bytes
    have hle : core.num.U32.from_le_bytes a = ok (Aeneas.Std.core.num.U32.from_le_bytes a) := rfl
    rw [hrest]
    erw [Aeneas.Std.bind_ok]
    rw [ha]
    erw [Aeneas.Std.bind_ok]
    show (do
      let leaf_index ← core.num.U32.from_le_bytes a
      let (bottom, rest2) ← scheme.LayerSignature.read rest1
      let (top, rest3) ← scheme.LayerSignature.read rest2
      let b ← core.slice.Slice.is_empty rest3
      massert b
      ok ({ leaf_index, bottom, top } : scheme.LeanXmssSignature)) = _
    rw [hle, bind_tc_ok, hbottom, bind_tc_ok]
    show (do
      let (top, rest3) ← scheme.LayerSignature.read rest2
      let b ← core.slice.Slice.is_empty rest3
      massert b
      ok ({ leaf_index := Aeneas.Std.core.num.U32.from_le_bytes a, bottom, top } :
        scheme.LeanXmssSignature)) = _
    rw [htop, bind_tc_ok]
    show (do
      let b ← core.slice.Slice.is_empty rest3
      massert b
      ok ({ leaf_index := Aeneas.Std.core.num.U32.from_le_bytes a, bottom, top } :
        scheme.LeanXmssSignature)) = _
    have hassert : massert (true = true) = ok () := rfl
    rw [hempty, bind_tc_ok, hassert, bind_tc_ok]
  · simp only [toSignature, Wire.Xmss.decodeSig]
    congr 1
    · apply Fin.ext
      have hlt := leNat_lt (bytes a.val)
      have hlen : (bytes a.val).length = 4 := by simp
      rw [hlen] at hlt
      show (Aeneas.Std.core.num.U32.from_le_bytes a).val =
        Wire.leNatBytes (Wire.sliceBytes (bytes b.val) 0 4) % 2 ^ 32
      rw [u32_from_le_bytes_val, leNatBytes_eq, Nat.mod_eq_of_lt (by
        rw [Wire.sliceBytes, List.drop_zero, bytes, ← List.map_take, ← hav]
        exact hlt), hav]
      simp only [bytes, Wire.sliceBytes, List.map_take, List.drop_zero]
    · funext l
      obtain ⟨l, hl⟩ := l
      have hl' : l = 0 ∨ l = 1 := by unfold layerCount at hl; omega
      rcases hl' with rfl | rfl
      · exact toLayerSignature_slice bottom b.val 4 hbr
          (fun i hi => (hbc i hi).trans (by rw [Nat.add_assoc]))
          (fun j hj => (hbp j hj).trans (by rw [Nat.add_assoc]))
      · exact toLayerSignature_slice top b.val 1204 htr
          (fun i hi => (htc i hi).trans
            (by rw [show 4 + 1200 + (16 + 16 * i) = 1204 + 16 + 16 * i by omega]))
          (fun j hj => (htp j hj).trans
            (by rw [show 4 + 1200 + (944 + 16 * j) = 1204 + 944 + 16 * j by omega]))

/-! ## Verification, on bytes -/

/-- **The extracted verifier, on bytes, is the statement's verification of the decoded bytes**:
parsing the public key and the signature with the crate's `from_bytes`, then `verify`, returns on
every input, and returns `LeanXmss.verifyWithKeccak` on what the decoders of `Wire.Xmss` read. -/
theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 32#usize) (m : Array Std.U8 32#usize)
    (sig : Array Std.U8 2404#usize) :
    (do let pk' ← lean_xmss.scheme.LeanXmssPublicKey.from_bytes pk
        let sig' ← lean_xmss.scheme.LeanXmssSignature.from_bytes sig
        lean_xmss.scheme.verify pk' m sig') =
      ok (LeanXmss.verifyWithKeccak (Wire.Xmss.decodePk (bytes pk.val))
        (Wire.Xmss.decodeMsg (bytes m.val)) (Wire.Xmss.decodeSig (bytes sig.val))) := by
  obtain ⟨pk', hpk, hpkv⟩ := publicKey_from_bytes pk
  obtain ⟨sig', hsig, hsigv⟩ := signature_from_bytes sig
  rw [hpk]
  erw [Aeneas.Std.bind_ok]
  rw [hsig]
  erw [Aeneas.Std.bind_ok]
  rw [verify_eq_verifyWithKeccak, hpkv, hsigv, toMessage_eq_decodeMsg]

end LeanXmssProofs

