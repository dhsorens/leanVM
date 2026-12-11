import LeanSphincsProofs.Theorem

/-!
# The byte parsers

The crate's `from_bytes` of a public key and of a signature, as extracted, return on every input
of their length, and what they return stands for (`toPublicKey`, `toSignature`) the bytes they
were given: the statement's key and signature are their bytes
(`formal/Statement/LeanSphincs.lean`). With the theorem about `verify` (`Theorem.lean`), the
extracted verifier on raw bytes is the statement's verification of those bytes,
`verify_bytes_eq_verifyWithKeccak`.

`LeanSphincsPublicKey::from_bytes` is extracted as written; `LeanSphincsSignature::from_bytes` as
the crate's patch 03 rewrites it, by offsets: every field through `at`, a layer's start from
`layer_offset`, and a path node's layer from `path_layer`, all three added by the patch.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation Sphincs
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

/-! ## The library models and `at` -/

/-- `<[u8; L]>::try_from(s)` on a slice of `L` bytes: those bytes. -/
theorem try_from_slice (L : Std.Usize) (s : Slice Std.U8) (hs : s.val.length = L.val) :
    ∃ a : Array Std.U8 L,
      core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
        L core.U8.Insts.CoreMarkerCopy s = ok (.Ok a) ∧ a.val = s.val := by
  have hgo := try_from_go L core.U8.Insts.CoreMarkerCopy L.val s (by simp [Slice.length, hs])
  have hlen : s.len = L := by
    apply UScalar.eq_of_val_eq
    simp [hs]
  have hl : (List.take L.val s.val).length = L.val := by simp [hs]
  refine ⟨Array.from _ hl, ?_, by simp [← hs]⟩
  simp [core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from,
    rust_primitives.slice.slice_length, rust_primitives.slice.array_from_fn, hlen]
  erw [hgo]
  erw [Aeneas.Std.bind_ok]
  simp only [hl, ↓reduceDIte]
  exact Aeneas.Std.bind_ok _ _

/-- `at`: the `L` bytes from `offset`. -/
theorem at_spec (L : Std.Usize) (s : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + L.val ≤ s.length) :
    ∃ a, scheme.at L s offset = ok a ∧ a.val = (s.val.drop offset.val).take L.val := by
  have h' : offset.val + L.val ≤ s.val.length := h
  have hmax : s.val.length ≤ Usize.max := by scalar_tac
  have hadd : offset + L ⦃ e => e.val = offset.val + L.val ⦄ := by step*
  obtain ⟨e, he, hev⟩ := WP.spec_imp_exists hadd
  obtain ⟨r, hr, hrv⟩ := slice_index_range s { start := offset, «end» := e }
    (by show offset.val ≤ e.val; omega) (by show e.val ≤ s.val.length; omega)
  have hrv' : r.val = (s.val.drop offset.val).take L.val := by
    rw [hrv]
    show List.slice offset.val e.val s.val = _
    rw [List.slice, hev]
    congr 1
    omega
  obtain ⟨a, ha, hav⟩ := try_from_slice L r (by
    rw [hrv', List.length_take, List.length_drop]; omega)
  refine ⟨a, ?_, by rw [hav, hrv']⟩
  simp only [scheme.at, he, hr, ha, core.result.Result.unwrap, Aeneas.Std.bind_ok]

/-- `at` on an array's bytes. -/
theorem at_array {N : Std.Usize} (L : Std.Usize) (b : Array Std.U8 N) (offset : Std.Usize)
    (h : offset.val + L.val ≤ N.val) :
    ∃ a, scheme.at L b.to_slice offset = ok a ∧ a.val = (b.val.drop offset.val).take L.val := by
  obtain ⟨a, ha, hav⟩ := at_spec L b.to_slice offset (by
    show offset.val + L.val ≤ b.to_slice.val.length
    simpa using h)
  exact ⟨a, ha, by simpa using hav⟩

/-! ## Where a layer starts -/

/-- `FORS_OPENING_SIZE` is 176: a secret and ten path nodes. -/
theorem fors_opening_size : internals.FORS_OPENING_SIZE = ok 176#usize := by
  have h : internals.FORS_OPENING_SIZE ⦃ r => r = 176#usize ⦄ := by
    unfold internals.FORS_OPENING_SIZE internals.FORS_HEIGHT internals.N
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- `layer_sig_size`: a counter, 64 chain values and the path's nodes. -/
theorem layer_sig_size_spec (height : Std.Usize) (hh : height.val ≤ 10) :
    ∃ r, internals.layer_sig_size height = ok r ∧ r.val = 1028 + 16 * height.val := by
  have h : internals.layer_sig_size height ⦃ r => r.val = 1028 + 16 * height.val ⦄ := by
    unfold internals.layer_sig_size internals.V internals.N internals.COUNTER_LEN
    step*
  exact WP.spec_imp_exists h

/-- Where layer `i` starts, and at 3 where the signature ends. -/
def layerStart (i : ℕ) : ℕ := 4240 + 1156 * i + (if i = 3 then 32 else 0)

/-- `layer_offset`: where layer `layer ≤ 3` starts. -/
theorem layer_offset_spec (layer : Std.Usize) (hl : layer.val ≤ 3) :
    ∃ r, scheme.layer_offset layer = ok r ∧ r.val = layerStart layer.val := by
  have hlen : internals.LAYER_HEIGHTS.val.length = 3 := by simp [layerHeights_val]
  have hloop : ∃ r,
      scheme.layer_offset_loop { start := 0#usize, «end» := layer } 4240#usize = ok r ∧
      r.val = layerStart layer.val := by
    unfold scheme.layer_offset_loop
    refine range_loop _ layer (fun i (acc : Std.Usize) => acc.val = layerStart i) ?_ ?_ 0#usize
      4240#usize (by simp) (by simp [layerStart])
    · intro i acc hi
      simp only [scheme.layer_offset_loop.body, range_next_ge i layer hi, Aeneas.Std.bind_ok]
      rfl
    · intro i acc hi hinv
      obtain ⟨i', hi', hnext⟩ := range_next_lt i layer hi
      have hi3 : i.val < 3 := by omega
      have hh := layerHeights_getElem i.val (by omega)
      obtain ⟨sz, hsz, hszv⟩ := layer_sig_size_spec (internals.LAYER_HEIGHTS.val[i.val]!) (by
        rw [getElem!_pos _ _ (by omega), hh]; split_ifs <;> omega)
      rw [getElem!_pos _ _ (by omega), hh] at hszv
      have hadd : acc + sz ⦃ r => r.val = acc.val + sz.val ⦄ := by
        have : acc.val + sz.val ≤ Usize.max := by
          have := numBits_ge
          split_ifs at hszv <;> simp only [layerStart] at hinv <;> split_ifs at hinv <;> scalar_tac
        step*
      obtain ⟨acc', hacc', hacc'v⟩ := WP.spec_imp_exists hadd
      refine ⟨i', acc', hi', ?_, ?_⟩
      · simp only [scheme.layer_offset_loop.body, hnext, Aeneas.Std.bind_ok]
        show (do
          let h ← internals.LAYER_HEIGHTS.index_usize i
          let sz ← internals.layer_sig_size h
          let offset1 ← acc + sz
          ok (ControlFlow.cont (({ start := i', «end» := layer } :
            core.ops.range.Range Std.Usize), offset1))) = _
        rw [array_index_eq internals.LAYER_HEIGHTS i hi3, bind_tc_ok, hsz, bind_tc_ok, hacc',
          bind_tc_ok]
      · rw [hacc'v, hinv, hi', hszv]
        simp only [layerStart]
        split_ifs <;> omega
  obtain ⟨r, hr, hrv⟩ := hloop
  refine ⟨r, ?_, hrv⟩
  have h24 : internals.FORS_TREES * 176#usize = ok 4224#usize := by
    have h : internals.FORS_TREES * 176#usize ⦃ r => r = 4224#usize ⦄ := by
      unfold internals.FORS_TREES
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  have h16 : internals.N + 4224#usize = ok 4240#usize := by
    have h : internals.N + 4224#usize ⦃ r => r = 4240#usize ⦄ := by
      unfold internals.N
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  simp only [scheme.layer_offset, fors_opening_size, h24, h16, hr, Aeneas.Std.bind_ok]

/-! ## The layer of a path node -/

/-- The layer whose path holds node `n` of the 26: 8, 8 and 10 nodes from the bottom. -/
def nodeLayer (n : ℕ) : ℕ := if n < 8 then 0 else if n < 16 then 1 else 2

/-- `path_layer`: the layer whose path holds a node. -/
theorem path_layer_spec (node : Std.Usize) (hn : node.val < 26) :
    ∃ r, scheme.path_layer node = ok r ∧ r.val = nodeLayer node.val := by
  obtain ⟨r0, hr0, -, h0⟩ := ok_of_triple (path_range_spec 0#usize (by decide))
  obtain ⟨r1, hr1, -, h1⟩ := ok_of_triple (path_range_spec 1#usize (by decide))
  obtain ⟨r2, hr2, -, h2⟩ := ok_of_triple (path_range_spec 2#usize (by decide))
  have h0' : r0.«end».val = 8 := h0
  have h1' : r1.«end».val = 16 := h1
  have h2' : r2.«end».val = 26 := h2
  have hs1 : 0#usize + 1#usize = ok 1#usize := by
    have h : 0#usize + 1#usize ⦃ r => r = 1#usize ⦄ := by step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  have hs2 : 1#usize + 1#usize = ok 2#usize := by
    have h : 1#usize + 1#usize ⦃ r => r = 2#usize ⦄ := by step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  unfold scheme.path_layer scheme.path_layer_loop
  by_cases c0 : node.val < 8
  · have : ¬ (r0.«end».val ≤ node.val) := by omega
    refine ⟨0#usize, ?_, by simp [nodeLayer, c0]⟩
    rw [loop.eq_def]
    simp [scheme.path_layer_loop.body, hr0, this]
  · have t0 : r0.«end».val ≤ node.val := by omega
    by_cases c1 : node.val < 16
    · have : ¬ (r1.«end».val ≤ node.val) := by omega
      refine ⟨1#usize, ?_, by simp [nodeLayer, c0, c1]⟩
      rw [loop.eq_def]
      simp only [scheme.path_layer_loop.body, hr0, t0, hs1, Aeneas.Std.bind_ok, UScalar.le_equiv,
        ↓reduceIte]
      rw [loop.eq_def]
      simp [hr1, this]
    · have t1 : r1.«end».val ≤ node.val := by omega
      have : ¬ (r2.«end».val ≤ node.val) := by omega
      refine ⟨2#usize, ?_, by simp [nodeLayer, c0, c1]⟩
      rw [loop.eq_def]
      simp only [scheme.path_layer_loop.body, hr0, t0, hs1, Aeneas.Std.bind_ok, UScalar.le_equiv,
        ↓reduceIte]
      rw [loop.eq_def]
      simp only [hr1, t1, hs2, Aeneas.Std.bind_ok, ↓reduceIte]
      rw [loop.eq_def]
      simp [hr2, this]

/-! ## The closures of `from_bytes` -/

/-- `a.as_slice()`. -/
theorem as_slice_eq {α : Type} {N : Std.Usize} (a : Array α N) :
    core.array.Array.as_slice a = ok a.to_slice := rfl

/-- The closure of a FORS opening's path: node `z`'s 16 bytes, after the randomizer, the openings
before this one, and its secret. -/
theorem fors_path_closure (b : Array Std.U8 7740#usize) (tree : Std.Usize) (ht : tree.val < 24)
    (z : Std.Usize) (hz : z.val < 10) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      (b, tree) z = ok (a, (b, tree)) ∧
      a.val = (b.val.drop (32 + 176 * tree.val + 16 * z.val)).take 16 := by
  have h : scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      (b, tree) z ⦃ r => r.2 = (b, tree) ∧
        r.1.val = (b.val.drop (32 + 176 * tree.val + 16 * z.val)).take 16 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    simp only [fors_opening_size, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N
    step*
    obtain ⟨a, ha, hav⟩ := at_array 16#usize b i6 (by
      show i6.val + 16 ≤ 7740
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i6.val = 32 + 176 * tree.val + 16 * z.val by omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- The closure of the FORS openings: opening `tree`'s secret, 16 bytes after the randomizer and
the openings before it, then its ten path nodes. -/
theorem fors_closure (b : Array Std.U8 7740#usize) (tree : Std.Usize) (ht : tree.val < 24) :
    ∃ o, scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
      b tree = ok (o, b) ∧
      o.secret.val = (b.val.drop (16 + 176 * tree.val)).take 16 ∧
      ∀ z < 10, (o.path.val[z]!).val = (b.val.drop (32 + 176 * tree.val + 16 * z)).take 16 := by
  obtain ⟨path, hpath, hpathv⟩ := from_fn_pred 10#usize
    scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816
    (b, tree) (fun z a => a.val = (b.val.drop (32 + 176 * tree.val + 16 * z)).take 16)
    (fun z hz => fors_path_closure b tree ht z hz)
  have h : scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
      b tree ⦃ r => r.2 = b ∧ r.1.path = path ∧
        r.1.secret.val = (b.val.drop (16 + 176 * tree.val)).take 16 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
    simp only [fors_opening_size, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N
    step*
    obtain ⟨a, ha, hav⟩ := at_array 16#usize b i2 (by
      show i2.val + 16 ≤ 7740
      omega)
    rw [ha, Aeneas.Std.bind_ok, hpath, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, by
      rw [hav, show i2.val = 16 + 176 * tree.val by omega]; rfl⟩
  obtain ⟨⟨o, c⟩, hr, hc, hp, hs⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨o, hr, hs, by rw [hp]; exact hpathv⟩

/-- The closure of a layer's chain values: chain `i`'s 16 bytes, after the layer's counter. -/
theorem layer_chain_closure (b : Array Std.U8 7740#usize) (layer : Std.Usize)
    (hl : layer.val < 3) (i : Std.Usize) (hi : i.val < 64) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      (b, layer) i = ok (a, (b, layer)) ∧
      a.val = (b.val.drop (layerStart layer.val + 4 + 16 * i.val)).take 16 := by
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  have hlt : off.val ≤ 6552 := by
    rw [hoffv, layerStart]
    split_ifs <;> omega
  have h : scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      (b, layer) i ⦃ r => r.2 = (b, layer) ∧
        r.1.val = (b.val.drop (layerStart layer.val + 4 + 16 * i.val)).take 16 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    unfold internals.N internals.COUNTER_LEN
    step*
    simp only [as_slice_eq, hoff, Aeneas.Std.bind_ok]
    step*
    obtain ⟨a, ha, hav⟩ := at_array 16#usize b i4 (by
      show i4.val + 16 ≤ 7740
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i4.val = layerStart layer.val + 4 + 16 * i.val by omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- The closure of the layers: layer `layer`'s counter, the big-endian `u32` of the 4 bytes the
layer starts with, then its 64 chain values. -/
theorem layer_closure (b : Array Std.U8 7740#usize) (layer : Std.Usize) (hl : layer.val < 3) :
    ∃ ls c, scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature.call_mut
      b layer = ok (ls, b) ∧
      c.val = (b.val.drop (layerStart layer.val)).take 4 ∧
      ls.counter = Aeneas.Std.core.num.U32.from_be_bytes c ∧
      ∀ i < 64, (ls.wots.val[i]!).val =
        (b.val.drop (layerStart layer.val + 4 + 16 * i)).take 16 := by
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  have hlt : off.val ≤ 6552 := by
    rw [hoffv, layerStart]
    split_ifs <;> omega
  obtain ⟨c, hc, hcv⟩ := at_array 4#usize b off (by
    show off.val + 4 ≤ 7740
    omega)
  obtain ⟨wots, hwots, hwotsv⟩ := from_fn_pred 64#usize
    scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816
    (b, layer) (fun i a => a.val = (b.val.drop (layerStart layer.val + 4 + 16 * i)).take 16)
    (fun i hi => layer_chain_closure b layer hl i hi)
  have hbe : core.num.U32.from_be_bytes c = ok (Aeneas.Std.core.num.U32.from_be_bytes c) := rfl
  refine ⟨⟨Aeneas.Std.core.num.U32.from_be_bytes c, wots⟩, c, ?_, by rw [hcv, hoffv]; rfl, rfl,
    hwotsv⟩
  simp only [scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature.call_mut,
    as_slice_eq, hoff, hc, hbe, hwots, Aeneas.Std.bind_ok]

/-- The closure of the path nodes: node `node` of the 26 is level `node - 8 l` of the path of its
layer `l`, 16 bytes after the layer's counter and its 64 chain values. -/
theorem path_closure (b : Array Std.U8 7740#usize) (node : Std.Usize) (hn : node.val < 26) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      b node = ok (a, b) ∧
      a.val = (b.val.drop (layerStart (nodeLayer node.val) + 1028 +
        16 * (node.val - 8 * nodeLayer node.val))).take 16 := by
  obtain ⟨layer, hlayer, hlayerv⟩ := path_layer_spec node hn
  have hl : layer.val ≤ 2 := by
    rw [hlayerv, nodeLayer]
    split_ifs <;> omega
  obtain ⟨r, hr, hrs, -⟩ := ok_of_triple (path_range_spec layer hl)
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  have hlt : off.val = 4240 + 1156 * layer.val := by
    rw [hoffv, layerStart]
    split_ifs <;> omega
  have hge : 8 * layer.val ≤ node.val ∧ node.val - 8 * layer.val < 10 ∧
      (layer.val < 2 → node.val - 8 * layer.val < 8) := by
    rw [hlayerv, nodeLayer]
    split_ifs <;> omega
  have h : scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
      b node ⦃ x => x.2 = b ∧
        x.1.val = (b.val.drop (layerStart layer.val + 1028 +
          16 * (node.val - 8 * layer.val))).take 16 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
    simp only [hlayer, hr, Aeneas.Std.bind_ok]
    step*
    simp only [hoff, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N internals.COUNTER_LEN internals.V
    step*
    obtain ⟨a, ha, hav⟩ := at_array 16#usize b i5 (by
      show i5.val + 16 ≤ 7740
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i5.val = layerStart layer.val + 1028 + 16 * (node.val - 8 * layer.val) by
        rw [hoffv] at hlt; omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hx, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hx, by rw [ha, hlayerv]⟩

/-! ## Bytes read back as they were given -/

/-- `u32::from_be_bytes`: the number its bytes spell, read backwards. -/
theorem u32_from_be_bytes_bv (a : Array Std.U8 4#usize) :
    (Aeneas.Std.core.num.U32.from_be_bytes a).bv = BitVec.ofNat 32 (leNat (bytes a.val).reverse) := by
  have h : ∀ l : List Std.U8, (l.map U8.bv).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      leNat (bytes l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, bytes, leNat_cons]; rfl
  have hlt := leNat_lt (bytes a.val).reverse
  have hlen : (bytes a.val).reverse.length = 4 := by simp
  rw [hlen] at hlt
  have key : (Aeneas.Std.core.num.U32.from_be_bytes a).bv.toNat =
      (BitVec.fromLEBytes (a.val.map U8.bv).reverse).toNat := by
    simp only [Aeneas.Std.core.num.U32.from_be_bytes, BitVec.fromBEBytes]
    rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by norm_num)), key, fromLEBytes_toNat, ← List.map_reverse, h,
    bytes, bytes, List.map_reverse]

/-! ## The public key -/

/-- `&a[..e]`. -/
theorem array_index_range_to {α : Type} {N : Std.Usize} (a : Array α N) (e : Std.Usize)
    (he : e.val ≤ N.val) :
    ∃ s, core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α))
      a { «end» := e } = ok s ∧ s.val = a.val.take e.val := by
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, he]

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

/-- **The parser of a public key returns on every 32 bytes, and what it returns stands for those
bytes.** -/
theorem publicKey_from_bytes (b : Array Std.U8 32#usize) :
    ∃ pk, lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b := by
  have hb : b.val.length = 32 := by simp
  obtain ⟨s, hs, hsv⟩ := array_index_range_to b 16#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := array_index_range_from b 16#usize (by decide)
  obtain ⟨a, ha, hav⟩ := try_from_slice 16#usize s (by rw [hsv]; simp [hb])
  obtain ⟨a1, ha1, ha1v⟩ := try_from_slice 16#usize s1 (by rw [hs1v]; simp [hb])
  refine ⟨⟨a, a1⟩, ?_, ?_⟩
  · unfold scheme.LeanSphincsPublicKey.from_bytes internals.N
    simp only [hs, hs1, ha, ha1, core.result.Result.unwrap, Aeneas.Std.bind_ok]
  · have hbytes : publicKeyBytes ⟨a, a1⟩ = bytes b.val := by
      show bytes a.val ++ bytes a1.val = bytes b.val
      rw [hav, hsv, ha1v, hs1v]
      simp only [bytes, ← List.map_append]
      exact congrArg _ (List.take_append_drop 16 b.val)
    simp only [toPublicKey, publicKeyOfBytes, hbytes]

/-! ## The signature -/

/-- `SIG_SIZE` is 7740. -/
theorem sig_size : SIG_SIZE = ok 7740#usize := by
  obtain ⟨s8, hs8, hs8v⟩ := layer_sig_size_spec 8#usize (by decide)
  obtain ⟨s10, hs10, hs10v⟩ := layer_sig_size_spec 10#usize (by decide)
  have h0 : Array.index_usize internals.LAYER_HEIGHTS 0#usize = ok 8#usize := by
    rw [array_index_eq _ _ (by decide)]
    simp [layerHeights_val]
  have h1 : Array.index_usize internals.LAYER_HEIGHTS 1#usize = ok 8#usize := by
    rw [array_index_eq _ _ (by decide)]
    simp [layerHeights_val]
  have h2 : Array.index_usize internals.LAYER_HEIGHTS 2#usize = ok 10#usize := by
    rw [array_index_eq _ _ (by decide)]
    simp [layerHeights_val]
  have h : SIG_SIZE ⦃ r => r.val = 7740 ⦄ := by
    unfold SIG_SIZE
    simp only [fors_opening_size, h0, h1, h2, hs8, hs10, Aeneas.Std.bind_ok]
    unfold internals.FORS_TREES internals.N
    step*
  obtain ⟨r, hr, hrv⟩ := WP.spec_imp_exists h
  have hr' : r = 7740#usize := UScalar.eq_of_val_eq hrv
  rw [hr, hr']

/-- A parsed FORS tree's opening is the 176 bytes it was read from. -/
theorem forsOpeningBytes_slice (B : List Std.U8) (o : fors.ForsTreeOpening) (tree : ℕ)
    (hs : o.secret.val = (B.drop (16 + 176 * tree)).take 16)
    (hp : ∀ z < 10, (o.path.val[z]!).val = (B.drop (32 + 176 * tree + 16 * z)).take 16) :
    forsOpeningBytes o = ((bytes B).drop (16 + 176 * tree)).take 176 := by
  have hpl : o.path.val.length = 10 := by simp
  have hpath : (o.path.val.map Array.val).flatten = (B.drop (16 + 176 * tree + 16)).take 160 := by
    rw [flatten_of_chunks Array.val 16 B o.path.val (16 + 176 * tree + 16) (fun z hz => by
      rw [hp z (by rw [hpl] at hz; exact hz)]
      congr 2
      omega), hpl]
  rw [forsOpeningBytes, hs, hpath]
  simp only [bytes, ← List.map_append, ← List.map_drop, ← List.map_take]
  exact congrArg _ (slice_append B (16 + 176 * tree) 16 160)

/-- The layer a path node of layer `l` is found in, and its place there. -/
theorem nodeLayer_of_layer (l : Layer) (z : ℕ) (hz : z < layerHeight l) :
    bitsBelowLayer l + z < 26 ∧ nodeLayer (bitsBelowLayer l + z) = l.val ∧
      bitsBelowLayer l + z - 8 * l.val = z := by
  have hl := l.isLt
  unfold layerHeight at hz
  unfold layerCount at hl
  unfold bitsBelowLayer nodeLayer
  split_ifs at hz ⊢ <;> omega

/-- A parsed layer is the bytes it was read from, at the layer's start. -/
theorem layerBytes_slice (B : List Std.U8) (sig : scheme.LeanSphincsSignature) (l : Layer)
    (c : Array Std.U8 4#usize) (hc : c.val = (B.drop (layerStart l.val)).take 4)
    (hcounter : (sig.layers.val[l.val]!).counter = Aeneas.Std.core.num.U32.from_be_bytes c)
    (hw : ∀ i < 64, ((sig.layers.val[l.val]!).wots.val[i]!).val =
      (B.drop (layerStart l.val + 4 + 16 * i)).take 16)
    (hp : ∀ node < 26, (sig.paths.val[node]!).val = (B.drop (layerStart (nodeLayer node) + 1028 +
      16 * (node - 8 * nodeLayer node))).take 16) :
    layerBytes sig l = ((bytes B).drop (layerStart l.val)).take (1028 + 16 * layerHeight l) := by
  have hwl : (sig.layers.val[l.val]!).wots.val.length = 64 := by simp
  have hcb : bigEndianBytes 4 (sig.layers.val[l.val]!).counter.bv = bytes c.val := by
    rw [hcounter, u32_from_be_bytes_bv]
    exact bigEndianBytes_leNat_reverse (bytes c.val) (by simp [bytes])
  have hwots : ((sig.layers.val[l.val]!).wots.val.map Array.val).flatten =
      (B.drop (layerStart l.val + 4)).take 1024 := by
    rw [flatten_of_chunks Array.val 16 B _ (layerStart l.val + 4)
      (fun i hi => hw i (by rw [hwl] at hi; exact hi)), hwl]
  have hpath : ((layerPathNodes sig l).map Array.val).flatten =
      (B.drop (layerStart l.val + 1028)).take (16 * layerHeight l) := by
    rw [flatten_of_chunks Array.val 16 B _ (layerStart l.val + 1028) (fun z hz => by
      rw [layerPathNodes_length] at hz
      obtain ⟨hlt, hnl, hsub⟩ := nodeLayer_of_layer l z hz
      rw [layerPathNodes_getElem sig l z hz, hp _ hlt, hnl, hsub]), layerPathNodes_length]
  rw [layerBytes, hcb, hwots, hpath, hc]
  simp only [bytes, ← List.map_append, ← List.map_drop, ← List.map_take]
  refine congrArg _ ?_
  have e1 := slice_append B (layerStart l.val) 4 1024
  have e2 := slice_append B (layerStart l.val) 1028 (16 * layerHeight l)
  rw [e1, e2]

/-- **The parser of a signature returns on every 7740 bytes, and what it returns stands for those
bytes.** The parser's closing assertion, that the layers end where the signature does, holds. -/
theorem signature_from_bytes (b : Array Std.U8 7740#usize) :
    ∃ sig, lean_sphincs.scheme.LeanSphincsSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b := by
  have hb : b.val.length = 7740 := by simp
  obtain ⟨r, hr, hrv⟩ := at_array 16#usize b 0#usize (by decide)
  obtain ⟨fors, hfors, hforsv⟩ := from_fn_pred 24#usize
    scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening
    b (fun tree o => o.secret.val = (b.val.drop (16 + 176 * tree)).take 16 ∧
      ∀ z < 10, (o.path.val[z]!).val = (b.val.drop (32 + 176 * tree + 16 * z)).take 16)
    (fun tree ht => fors_closure b tree ht)
  obtain ⟨layers, hlayers, hlayersv⟩ := from_fn_pred 3#usize
    scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature
    b (fun layer ls => ∃ c : Array Std.U8 4#usize,
      c.val = (b.val.drop (layerStart layer)).take 4 ∧
      ls.counter = Aeneas.Std.core.num.U32.from_be_bytes c ∧
      ∀ i < 64, (ls.wots.val[i]!).val = (b.val.drop (layerStart layer + 4 + 16 * i)).take 16)
    (fun layer hl => by
      obtain ⟨ls, c, h, hc, hcounter, hw⟩ := layer_closure b layer hl
      exact ⟨ls, h, c, hc, hcounter, hw⟩)
  obtain ⟨paths, hpaths, hpathsv⟩ := from_fn_pred 26#usize
    scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816
    b (fun node a => a.val = (b.val.drop (layerStart (nodeLayer node) + 1028 +
      16 * (node - 8 * nodeLayer node))).take 16)
    (fun node hn => path_closure b node hn)
  obtain ⟨e, he, hev⟩ := layer_offset_spec 3#usize (by decide)
  have he' : e = 7740#usize := UScalar.eq_of_val_eq hev
  subst he'
  refine ⟨⟨r, fors, layers, paths⟩, ?_, ?_⟩
  · have hassert : massert True = ok () := rfl
    have hL : internals.LAYERS = 3#usize := by unfold internals.LAYERS; rfl
    simp only [scheme.LeanSphincsSignature.from_bytes, as_slice_eq, hr, hfors, hlayers, hpaths,
      hL, he, sig_size, hassert, Aeneas.Std.bind_ok]
  · have hfl : fors.val.length = 24 := by simp
    have hrb : bytes r.val = ((bytes b.val).drop 0).take 16 := by
      rw [hrv]
      simp only [bytes, ← List.map_drop, ← List.map_take]
      rfl
    have hfb : (fors.val.map forsOpeningBytes).flatten = ((bytes b.val).drop 16).take 4224 := by
      rw [flatten_of_chunks forsOpeningBytes 176 (bytes b.val) fors.val 16 (fun i hi => by
        have hi' : i < 24 := by rw [hfl] at hi; exact hi
        obtain ⟨hs, hp⟩ := hforsv i hi'
        exact forsOpeningBytes_slice b.val _ i hs hp), hfl]
    have hlb : ∀ l : Layer, layerBytes ⟨r, fors, layers, paths⟩ l =
        ((bytes b.val).drop (layerStart l.val)).take (1028 + 16 * layerHeight l) := by
      intro l
      obtain ⟨c, hc, hcounter, hw⟩ := hlayersv l.val l.isLt
      exact layerBytes_slice b.val ⟨r, fors, layers, paths⟩ l c hc hcounter hw hpathsv
    have hbytes : signatureBytes ⟨r, fors, layers, paths⟩ = bytes b.val := by
      have hlen : (bytes b.val).length = 7740 := by simp [bytes]
      have e1 : ((bytes b.val).drop 0).take 16 ++ ((bytes b.val).drop 16).take 4224 =
          ((bytes b.val).drop 0).take 4240 := slice_append (bytes b.val) 0 16 4224
      have e2 : ((bytes b.val).drop 0).take 4240 ++ ((bytes b.val).drop 4240).take 1156 =
          ((bytes b.val).drop 0).take 5396 := slice_append (bytes b.val) 0 4240 1156
      have e3 : ((bytes b.val).drop 0).take 5396 ++ ((bytes b.val).drop 5396).take 1156 =
          ((bytes b.val).drop 0).take 6552 := slice_append (bytes b.val) 0 5396 1156
      have e4 : ((bytes b.val).drop 0).take 6552 ++ ((bytes b.val).drop 6552).take 1188 =
          ((bytes b.val).drop 0).take 7740 := slice_append (bytes b.val) 0 6552 1188
      have h0 := hlb ⟨0, by decide⟩
      have h1 := hlb ⟨1, by decide⟩
      have h2 := hlb ⟨2, by decide⟩
      rw [signatureBytes, h0, h1, h2, hrb, hfb]
      show (((bytes b.val).drop 0).take 16 ++ ((bytes b.val).drop 16).take 4224) ++
        (((bytes b.val).drop 4240).take 1156 ++ (((bytes b.val).drop 5396).take 1156 ++
          ((bytes b.val).drop 6552).take 1188)) = bytes b.val
      rw [e1, ← List.append_assoc, e2, ← List.append_assoc, e3, e4, List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hlen)
    simp only [toSignature, signatureOfBytes, hbytes]

/-! ## Verification, on bytes -/

/-- **The extracted verifier, on bytes, is the statement's verification of those bytes**:
parsing the public key and the signature with the crate's `from_bytes`, then `verify`, returns on
every input, and returns `Sphincs.verifyWithKeccak` on the key, the message and the signature
that those bytes are. -/
theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 32#usize) (m : Array Std.U8 32#usize)
    (sig : Array Std.U8 7740#usize) :
    (do let pk' ← lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes pk
        let sig' ← lean_sphincs.scheme.LeanSphincsSignature.from_bytes sig
        lean_sphincs.scheme.verify pk' m sig') =
      ok (Sphincs.verifyWithKeccak (publicKeyOfBytes pk) (toMessage m) (signatureOfBytes sig)) := by
  obtain ⟨pk', hpk, hpkv⟩ := publicKey_from_bytes pk
  obtain ⟨sig', hsig, hsigv⟩ := signature_from_bytes sig
  rw [hpk]
  erw [Aeneas.Std.bind_ok]
  rw [hsig]
  erw [Aeneas.Std.bind_ok]
  rw [verify_eq_verifyWithKeccak, hpkv, hsigv]

end LeanSphincsProofs
