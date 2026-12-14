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
the crate's patch 02 rewrites it, by offsets: every field through `at`, a layer's start from
`layer_offset`, and a path node's layer from `path_layer`, all three added by the patch.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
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

/-- `FORS_OPENING_SIZE` is 198: a secret and ten path nodes. -/
theorem fors_opening_size : internals.FORS_OPENING_SIZE = ok 198#usize := by
  have h : internals.FORS_OPENING_SIZE ⦃ r => r = 198#usize ⦄ := by
    unfold internals.FORS_OPENING_SIZE internals.FORS_HEIGHT internals.N
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- `layer_sig_size`: a counter, 36 chain values and the path's nodes. -/
theorem layer_sig_size_spec (height : Std.Usize) (hh : height.val ≤ 18) :
    ∃ r, internals.layer_sig_size height = ok r ∧ r.val = 652 + 18 * height.val := by
  have h : internals.layer_sig_size height ⦃ r => r.val = 652 + 18 * height.val ⦄ := by
    unfold internals.layer_sig_size internals.V internals.N internals.COUNTER_LEN
    step*
  exact WP.spec_imp_exists h

/-- Where layer `i` starts, and at 3 where the signature ends. -/
def layerStart (i : ℕ) : ℕ := 3186 + 652 * i + 18 * (layerHeights.take i).sum

/-- `layer_offset`: where layer `layer ≤ 3` starts. -/
theorem layer_offset_spec (layer : Std.Usize) (hl : layer.val ≤ 3) :
    ∃ r, scheme.layer_offset layer = ok r ∧ r.val = layerStart layer.val := by
  have hloop : ∃ r,
      scheme.layer_offset_loop { start := 0#usize, «end» := layer } 3186#usize = ok r ∧
      r.val = layerStart layer.val := by
    unfold scheme.layer_offset_loop
    refine range_loop (fun x => scheme.layer_offset_loop.body x.1 x.2) layer
      (fun i (acc : Std.Usize) => acc.val = layerStart i) ?_ ?_ 0#usize 3186#usize (by simp)
      (by simp [layerStart])
    · intro i acc hi
      simp only [scheme.layer_offset_loop.body,
        core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, range_next_ge i layer hi,
        Aeneas.Std.bind_ok]
      rfl
    · intro i acc hi hinv
      obtain ⟨i', hi', hnext⟩ := range_next_lt i layer hi
      obtain ⟨h, hh, hhv⟩ := layer_height i (by omega)
      have hb := Wots.heights_below_le i.val
      have hle := Wots.height_le i.val
      obtain ⟨sz, hsz, hszv⟩ := layer_sig_size_spec h (by omega)
      simp only [layerStart] at hinv
      have hus := usize_size_ge
      have hadd : acc + sz ⦃ r => r.val = acc.val + sz.val ⦄ := by step*
      obtain ⟨acc', hacc', hacc'v⟩ := WP.spec_imp_exists hadd
      refine ⟨i', acc', hi', ?_, ?_⟩
      · simp [scheme.layer_offset_loop.body,
          core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, hh, hsz, hacc']
      · rw [hacc'v, hinv, hi', hszv, layerStart, Wots.heights_below_succ i.val (by omega), hhv]
        omega
  obtain ⟨r, hr, hrv⟩ := hloop
  refine ⟨r, ?_, hrv⟩
  have h24 : internals.FORS_TREES * 198#usize = ok 3168#usize := by
    have h : internals.FORS_TREES * 198#usize ⦃ r => r = 3168#usize ⦄ := by
      unfold internals.FORS_TREES
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  have h16 : internals.N + 3168#usize = ok 3186#usize := by
    have h : internals.N + 3168#usize ⦃ r => r = 3186#usize ⦄ := by
      unfold internals.N
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  simp only [scheme.layer_offset, fors_opening_size, h24, h16, hr, Aeneas.Std.bind_ok]

/-! ## The layer of a path node -/

/-- The layer whose path holds node `n` of the 28: 5, 5 and 18 nodes from the bottom. -/
def nodeLayer (n : ℕ) : ℕ := if n < 5 then 0 else if n < 10 then 1 else 2

/-- The byte a path node starts at: in its layer, after the counter and the 36 chain values. -/
def nodeStart (n : ℕ) : ℕ :=
  layerStart (nodeLayer n) + 652 + 18 * (n - (layerHeights.take (nodeLayer n)).sum)

theorem below_0 : (layerHeights.take 0).sum = 0 := rfl
theorem below_1 : (layerHeights.take 1).sum = 5 := rfl
theorem below_2 : (layerHeights.take 2).sum = 10 := rfl

/-- `path_layer`: the layer whose path holds a node. -/
theorem path_layer_spec (node : Std.Usize) (hn : node.val < 28) :
    ∃ r, scheme.path_layer node = ok r ∧ r.val = nodeLayer node.val := by
  obtain ⟨r0, hr0, hs0, he0⟩ := Verify.path_range_eq 0#usize (by decide)
  obtain ⟨r1, hr1, hs1', he1⟩ := Verify.path_range_eq 1#usize (by decide)
  obtain ⟨r2, hr2, hs2', he2⟩ := Verify.path_range_eq 2#usize (by decide)
  have h0' : r0.«end».val = 5 := by rw [he0, hs0]; rfl
  have h1' : r1.«end».val = 10 := by rw [he1, hs1']; rfl
  have h2' : r2.«end».val = 28 := by rw [he2, hs2']; rfl
  have hs1 : 0#usize + 1#usize = ok 1#usize := by
    have h : 0#usize + 1#usize ⦃ r => r = 1#usize ⦄ := by step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  have hs2 : 1#usize + 1#usize = ok 2#usize := by
    have h : 1#usize + 1#usize ⦃ r => r = 2#usize ⦄ := by step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
    exact hr
  unfold scheme.path_layer scheme.path_layer_loop
  by_cases c0 : node.val < 5
  · have : ¬ (r0.«end».val ≤ node.val) := by omega
    refine ⟨0#usize, ?_, by simp [nodeLayer, c0]⟩
    rw [loop.eq_def]
    simp [scheme.path_layer_loop.body, hr0, this]
  · have t0 : r0.«end».val ≤ node.val := by omega
    by_cases c1 : node.val < 10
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

/-- The closure of a FORS opening's path: node `z`'s 18 bytes, after the randomizer, the openings
before this one, and its secret. -/
theorem fors_path_closure (b : Array Std.U8 5646#usize) (tree : Std.Usize) (ht : tree.val < 16)
    (z : Std.Usize) (hz : z.val < 10) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      (b, tree) z = ok (a, (b, tree)) ∧
      a.val = (b.val.drop (36 + 198 * tree.val + 18 * z.val)).take 18 := by
  have h : scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      (b, tree) z ⦃ r => r.2 = (b, tree) ∧
        r.1.val = (b.val.drop (36 + 198 * tree.val + 18 * z.val)).take 18 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
    simp only [fors_opening_size, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N
    step*
    obtain ⟨a, ha, hav⟩ := at_array 18#usize b i6 (by
      show i6.val + 18 ≤ 5646
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i6.val = 36 + 198 * tree.val + 18 * z.val by omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- The closure of the FORS openings: opening `tree`'s secret, 18 bytes after the randomizer and
the openings before it, then its ten path nodes. -/
theorem fors_closure (b : Array Std.U8 5646#usize) (tree : Std.Usize) (ht : tree.val < 16) :
    ∃ o, scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
      b tree = ok (o, b) ∧
      o.secret.val = (b.val.drop (18 + 198 * tree.val)).take 18 ∧
      ∀ z < 10, (o.path.val[z]!).val = (b.val.drop (36 + 198 * tree.val + 18 * z)).take 18 := by
  obtain ⟨path, hpath, hpathv⟩ := from_fn_pred 10#usize
    scheme.LeanSphincsSignature.from_bytes.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818
    (b, tree) (fun z a => a.val = (b.val.drop (36 + 198 * tree.val + 18 * z)).take 18)
    (fun z hz => fors_path_closure b tree ht z hz)
  have h : scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
      b tree ⦃ r => r.2 = b ∧ r.1.path = path ∧
        r.1.secret.val = (b.val.drop (18 + 198 * tree.val)).take 18 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening.call_mut
    simp only [fors_opening_size, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N
    step*
    obtain ⟨a, ha, hav⟩ := at_array 18#usize b i2 (by
      show i2.val + 18 ≤ 5646
      omega)
    rw [ha, Aeneas.Std.bind_ok, hpath, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, by
      rw [hav, show i2.val = 18 + 198 * tree.val by omega]; rfl⟩
  obtain ⟨⟨o, c⟩, hr, hc, hp, hs⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨o, hr, hs, by rw [hp]; exact hpathv⟩

/-- The closure of a layer's chain values: chain `i`'s 18 bytes, after the layer's counter. -/
theorem layer_chain_closure (b : Array Std.U8 5646#usize) (layer : Std.Usize)
    (hl : layer.val < 3) (i : Std.Usize) (hi : i.val < 36) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      (b, layer) i = ok (a, (b, layer)) ∧
      a.val = (b.val.drop (layerStart layer.val + 4 + 18 * i.val)).take 18 := by
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  have hlt : off.val ≤ 4670 := by
    rw [hoffv, layerStart]
    rcases (by omega : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2) with h | h | h <;>
      rw [h] <;> decide
  have h : scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      (b, layer) i ⦃ r => r.2 = (b, layer) ∧
        r.1.val = (b.val.drop (layerStart layer.val + 4 + 18 * i.val)).take 18 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
    unfold internals.N internals.COUNTER_LEN
    step*
    simp only [as_slice_eq, hoff, Aeneas.Std.bind_ok]
    step*
    obtain ⟨a, ha, hav⟩ := at_array 18#usize b i4 (by
      show i4.val + 18 ≤ 5646
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, show i4.val = layerStart layer.val + 4 + 18 * i.val by omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hr, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hr, ha⟩

/-- The closure of the layers: layer `layer`'s counter, the big-endian `u32` of the 4 bytes the
layer starts with, then its 36 chain values. -/
theorem layer_closure (b : Array Std.U8 5646#usize) (layer : Std.Usize) (hl : layer.val < 3) :
    ∃ ls c, scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature.call_mut
      b layer = ok (ls, b) ∧
      c.val = (b.val.drop (layerStart layer.val)).take 4 ∧
      ls.counter = Aeneas.Std.core.num.U32.from_be_bytes c ∧
      ∀ i < 36, (ls.wots.val[i]!).val =
        (b.val.drop (layerStart layer.val + 4 + 18 * i)).take 18 := by
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  have hlt : off.val ≤ 4670 := by
    rw [hoffv, layerStart]
    rcases (by omega : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2) with h | h | h <;>
      rw [h] <;> decide
  obtain ⟨c, hc, hcv⟩ := at_array 4#usize b off (by
    show off.val + 4 ≤ 5646
    omega)
  obtain ⟨wots, hwots, hwotsv⟩ := from_fn_pred 36#usize
    scheme.LeanSphincsSignature.from_bytes.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818
    (b, layer) (fun i a => a.val = (b.val.drop (layerStart layer.val + 4 + 18 * i)).take 18)
    (fun i hi => layer_chain_closure b layer hl i hi)
  have hbe : core.num.U32.from_be_bytes c = ok (Aeneas.Std.core.num.U32.from_be_bytes c) := rfl
  refine ⟨⟨Aeneas.Std.core.num.U32.from_be_bytes c, wots⟩, c, ?_, by rw [hcv, hoffv]; rfl, rfl,
    hwotsv⟩
  simp only [scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature.call_mut,
    as_slice_eq, hoff, hc, hbe, hwots, Aeneas.Std.bind_ok]

/-- The facts about a path node's layer that the offsets need. -/
theorem nodeLayer_facts (n : ℕ) (hn : n < 28) :
    nodeLayer n < 3 ∧ (layerHeights.take (nodeLayer n)).sum ≤ n ∧
      652 * nodeLayer n + 18 * n ≤ 1790 := by
  unfold nodeLayer
  split_ifs
  · rw [below_0]; omega
  · rw [below_1]; omega
  · rw [below_2]; omega

/-- The closure of the path nodes: node `node` of the 28 is a level of the path of its layer, 18
bytes after the layer's counter and its 36 chain values. -/
theorem path_closure (b : Array Std.U8 5646#usize) (node : Std.Usize) (hn : node.val < 28) :
    ∃ a, scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      b node = ok (a, b) ∧ a.val = (b.val.drop (nodeStart node.val)).take 18 := by
  obtain ⟨layer, hlayer, hlayerv⟩ := path_layer_spec node hn
  obtain ⟨hl, hge, hbound⟩ := nodeLayer_facts node.val hn
  rw [← hlayerv] at hl hge hbound
  obtain ⟨r, hr, hrs, -⟩ := Verify.path_range_eq layer hl
  obtain ⟨off, hoff, hoffv⟩ := layer_offset_spec layer (by omega)
  simp only [layerStart] at hoffv
  have hstart : nodeStart node.val = off.val + 652 + 18 * (node.val - r.start.val) := by
    rw [nodeStart, ← hlayerv, layerStart, hoffv, hrs]
  generalize (layerHeights.take layer.val).sum = below at hge hrs hoffv
  have h : scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
      b node ⦃ x => x.2 = b ∧ x.1.val = (b.val.drop (nodeStart node.val)).take 18 ⦄ := by
    unfold scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
    simp only [hlayer, hr, Aeneas.Std.bind_ok]
    step*
    simp only [hoff, as_slice_eq, Aeneas.Std.bind_ok]
    unfold internals.N internals.COUNTER_LEN internals.V
    step*
    obtain ⟨a, ha, hav⟩ := at_array 18#usize b i5 (by
      show i5.val + 18 ≤ 5646
      omega)
    rw [ha, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, by
      rw [hav, hstart, show i5.val = off.val + 652 + 18 * (node.val - r.start.val) by omega]; rfl⟩
  obtain ⟨⟨a, c⟩, hx, hc, ha⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨a, hx, ha⟩

/-! ## The public key -/

/-- `&a[..e]`. -/
theorem array_index_to {α : Type} {N : Std.Usize} (a : Array α N) (e : Std.Usize)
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
theorem array_index_from {α : Type} {N : Std.Usize} (a : Array α N) (b : Std.Usize)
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

/-- **The parser of a public key returns on every 36 bytes, and what it returns stands for those
bytes.** -/
theorem publicKey_from_bytes (b : Array Std.U8 36#usize) :
    ∃ pk, lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b := by
  have hb : b.val.length = 36 := by simp
  obtain ⟨s, hs, hsv⟩ := array_index_to b 18#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := array_index_from b 18#usize (by decide)
  obtain ⟨a, ha, hav⟩ := try_from_slice 18#usize s (by rw [hsv]; simp [hb])
  obtain ⟨a1, ha1, ha1v⟩ := try_from_slice 18#usize s1 (by rw [hs1v]; simp [hb])
  refine ⟨⟨a, a1⟩, ?_, ?_⟩
  · unfold scheme.LeanSphincsPublicKey.from_bytes internals.N
    simp only [hs, hs1, ha, ha1, core.result.Result.unwrap, Aeneas.Std.bind_ok]
  · have hbytes : publicKeyBytes ⟨a, a1⟩ = bytes b.val := by
      show bytes a.val ++ bytes a1.val = bytes b.val
      rw [hav, hsv, ha1v, hs1v]
      simp only [bytes, ← List.map_append]
      exact congrArg _ (List.take_append_drop 18 b.val)
    simp only [toPublicKey, publicKeyOfBytes, hbytes]

/-! ## The signature -/

/-- `SIG_SIZE` is 5646. -/
theorem sig_size : SIG_SIZE = ok 5646#usize := by
  obtain ⟨s5, hs5, hs5v⟩ := layer_sig_size_spec 5#usize (by decide)
  obtain ⟨s18, hs18, hs18v⟩ := layer_sig_size_spec 18#usize (by decide)
  have h : SIG_SIZE ⦃ r => r.val = 5646 ⦄ := by
    unfold SIG_SIZE
    simp only [fors_opening_size, height_0, height_1, height_2, hs5, hs18, Aeneas.Std.bind_ok]
    unfold internals.FORS_TREES internals.N
    step*
  obtain ⟨r, hr, hrv⟩ := WP.spec_imp_exists h
  have hr' : r = 5646#usize := UScalar.eq_of_val_eq hrv
  rw [hr, hr']

/-- A parsed FORS tree's opening is the 198 bytes it was read from. -/
theorem forsOpeningBytes_slice (B : List Std.U8) (o : fors.ForsTreeOpening) (tree : ℕ)
    (hs : o.secret.val = (B.drop (18 + 198 * tree)).take 18)
    (hp : ∀ z < 10, (o.path.val[z]!).val = (B.drop (36 + 198 * tree + 18 * z)).take 18) :
    forsOpeningBytes o = ((bytes B).drop (18 + 198 * tree)).take 198 := by
  have hpl : o.path.val.length = 10 := by simp
  have hpath : (o.path.val.map Array.val).flatten = (B.drop (18 + 198 * tree + 18)).take 180 := by
    rw [flatten_of_chunks Array.val 18 B o.path.val (18 + 198 * tree + 18) (fun z hz => by
      rw [hp z (by rw [hpl] at hz; exact hz)]
      congr 2
      omega), hpl]
  rw [forsOpeningBytes, flat, hs, hpath]
  simp only [bytes, ← List.map_append, ← List.map_drop, ← List.map_take]
  exact congrArg _ (slice_append B (18 + 198 * tree) 18 180)

/-- Node `z` of layer `l`'s path, among the 28, and the layer it is found in. -/
theorem nodeStart_of_layer (l z : ℕ) (hl : l < 3) (hz : z < layerHeights.getD l 0) :
    (layerHeights.take l).sum + z < 28 ∧
      nodeStart ((layerHeights.take l).sum + z) = layerStart l + 652 + 18 * z := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · have hz' : z < 5 := hz
    have hnl : nodeLayer (0 + z) = 0 := by unfold nodeLayer; split_ifs <;> omega
    rw [below_0]
    refine ⟨by omega, ?_⟩
    rw [nodeStart, hnl, below_0]
    simp
  · have hz' : z < 5 := hz
    have hnl : nodeLayer (5 + z) = 1 := by unfold nodeLayer; split_ifs <;> omega
    rw [below_1]
    refine ⟨by omega, ?_⟩
    rw [nodeStart, hnl, below_1]
    simp
  · have hz' : z < 18 := hz
    have hnl : nodeLayer (10 + z) = 2 := by unfold nodeLayer; split_ifs <;> omega
    rw [below_2]
    refine ⟨by omega, ?_⟩
    rw [nodeStart, hnl, below_2]
    simp

/-- Node `z` of layer `l`'s path is node `z` after those of the layers below. -/
theorem layerPathNodes_getElem! (sig : scheme.LeanSphincsSignature) (l z : ℕ) (hl : l < 3)
    (hz : z < layerHeights.getD l 0) :
    (layerPathNodes sig l)[z]! = sig.paths.val[(layerHeights.take l).sum + z]! := by
  have hlt := (nodeStart_of_layer l z hl hz).1
  rw [getElem!_pos _ z (by rw [layerPathNodes_length sig l hl]; exact hz),
    getElem!_pos sig.paths.val _ (by simpa using hlt)]
  simp only [layerPathNodes, List.getElem_take, List.getElem_drop]

/-- A parsed layer is the bytes it was read from, at the layer's start. -/
theorem layerBytes_slice (B : List Std.U8) (sig : scheme.LeanSphincsSignature) (l : ℕ)
    (hl : l < 3) (c : Array Std.U8 4#usize) (hc : c.val = (B.drop (layerStart l)).take 4)
    (hcounter : (sig.layers.val[l]!).counter = Aeneas.Std.core.num.U32.from_be_bytes c)
    (hw : ∀ i < 36, ((sig.layers.val[l]!).wots.val[i]!).val =
      (B.drop (layerStart l + 4 + 18 * i)).take 18)
    (hp : ∀ node < 28, (sig.paths.val[node]!).val = (B.drop (nodeStart node)).take 18) :
    layerBytes sig l =
      ((bytes B).drop (layerStart l)).take (652 + 18 * layerHeights.getD l 0) := by
  have hwl : (sig.layers.val[l]!).wots.val.length = 36 := by simp
  have hcb : bigEndian 4 (sig.layers.val[l]!).counter.val = bytes c.val := by
    rw [hcounter, u32_from_be_bytes_val, bigEndian_toNat _ (by simp)]
  have hwots : ((sig.layers.val[l]!).wots.val.map Array.val).flatten =
      (B.drop (layerStart l + 4)).take 648 := by
    rw [flatten_of_chunks Array.val 18 B _ (layerStart l + 4)
      (fun i hi => hw i (by rw [hwl] at hi; exact hi)), hwl]
  have hpath : ((layerPathNodes sig l).map Array.val).flatten =
      (B.drop (layerStart l + 652)).take (18 * layerHeights.getD l 0) := by
    rw [flatten_of_chunks Array.val 18 B _ (layerStart l + 652) (fun z hz => by
      rw [layerPathNodes_length sig l hl] at hz
      obtain ⟨hlt, hns⟩ := nodeStart_of_layer l z hl hz
      rw [layerPathNodes_getElem! sig l z hl hz, hp _ hlt, hns]), layerPathNodes_length sig l hl]
  rw [layerBytes, flat, flat, hcb, hwots, hpath, hc]
  simp only [bytes, ← List.map_append, ← List.map_drop, ← List.map_take]
  refine congrArg _ ?_
  have e1 := slice_append B (layerStart l) 4 648
  have e2 := slice_append B (layerStart l) 652 (18 * layerHeights.getD l 0)
  rw [e1, e2]

/-- **The parser of a signature returns on every 5646 bytes, and what it returns stands for those
bytes.** The parser's closing assertion, that the layers end where the signature does, holds. -/
theorem signature_from_bytes (b : Array Std.U8 5646#usize) :
    ∃ sig, lean_sphincs.scheme.LeanSphincsSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b := by
  have hb : b.val.length = 5646 := by simp
  obtain ⟨r, hr, hrv⟩ := at_array 18#usize b 0#usize (by decide)
  obtain ⟨fors, hfors, hforsv⟩ := from_fn_pred 16#usize
    scheme.LeanSphincsSignature.from_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeForsTreeOpening
    b (fun tree o => o.secret.val = (b.val.drop (18 + 198 * tree)).take 18 ∧
      ∀ z < 10, (o.path.val[z]!).val = (b.val.drop (36 + 198 * tree + 18 * z)).take 18)
    (fun tree ht => fors_closure b tree ht)
  obtain ⟨layers, hlayers, hlayersv⟩ := from_fn_pred 3#usize
    scheme.LeanSphincsSignature.from_bytes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeLayerSignature
    b (fun layer ls => ∃ c : Array Std.U8 4#usize,
      c.val = (b.val.drop (layerStart layer)).take 4 ∧
      ls.counter = Aeneas.Std.core.num.U32.from_be_bytes c ∧
      ∀ i < 36, (ls.wots.val[i]!).val = (b.val.drop (layerStart layer + 4 + 18 * i)).take 18)
    (fun layer hl => by
      obtain ⟨ls, c, h, hc, hcounter, hw⟩ := layer_closure b layer hl
      exact ⟨ls, h, c, hc, hcounter, hw⟩)
  obtain ⟨paths, hpaths, hpathsv⟩ := from_fn_pred 28#usize
    scheme.LeanSphincsSignature.from_bytes.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818
    b (fun node a => a.val = (b.val.drop (nodeStart node)).take 18)
    (fun node hn => path_closure b node hn)
  obtain ⟨e, he, hev⟩ := layer_offset_spec 3#usize (by decide)
  have he' : e = 5646#usize := UScalar.eq_of_val_eq hev
  subst he'
  refine ⟨⟨r, fors, layers, paths⟩, ?_, ?_⟩
  · have hassert : massert True = ok () := rfl
    have hL : internals.LAYERS = 3#usize := by unfold internals.LAYERS; rfl
    simp only [scheme.LeanSphincsSignature.from_bytes, as_slice_eq, hr, hfors, hlayers, hpaths,
      hL, he, sig_size, hassert, Aeneas.Std.bind_ok]
  · have hfl : fors.val.length = 16 := by simp
    have hrb : bytes r.val = ((bytes b.val).drop 0).take 18 := by
      rw [hrv]
      simp only [bytes, ← List.map_drop, ← List.map_take]
      rfl
    have hfb : (fors.val.map forsOpeningBytes).flatten = ((bytes b.val).drop 18).take 3168 := by
      rw [flatten_of_chunks forsOpeningBytes 198 (bytes b.val) fors.val 18 (fun i hi => by
        have hi' : i < 16 := by rw [hfl] at hi; exact hi
        obtain ⟨hs, hp⟩ := hforsv i hi'
        exact forsOpeningBytes_slice b.val _ i hs hp), hfl]
    have hlb : ∀ l < 3, layerBytes ⟨r, fors, layers, paths⟩ l =
        ((bytes b.val).drop (layerStart l)).take (652 + 18 * layerHeights.getD l 0) := by
      intro l hl
      obtain ⟨c, hc, hcounter, hw⟩ := hlayersv l hl
      exact layerBytes_slice b.val ⟨r, fors, layers, paths⟩ l hl c hc hcounter hw hpathsv
    have hbytes : signatureBytes ⟨r, fors, layers, paths⟩ = bytes b.val := by
      have hlen : (bytes b.val).length = 5646 := by simp [bytes]
      have e1 : ((bytes b.val).drop 0).take 18 ++ ((bytes b.val).drop 18).take 3168 =
          ((bytes b.val).drop 0).take 3186 := slice_append (bytes b.val) 0 18 3168
      have e2 : ((bytes b.val).drop 0).take 3186 ++ ((bytes b.val).drop 3186).take 742 =
          ((bytes b.val).drop 0).take 3928 := slice_append (bytes b.val) 0 3186 742
      have e3 : ((bytes b.val).drop 0).take 3928 ++ ((bytes b.val).drop 3928).take 742 =
          ((bytes b.val).drop 0).take 4670 := slice_append (bytes b.val) 0 3928 742
      have e4 : ((bytes b.val).drop 0).take 4670 ++ ((bytes b.val).drop 4670).take 976 =
          ((bytes b.val).drop 0).take 5646 := slice_append (bytes b.val) 0 4670 976
      have h0 := hlb 0 (by decide)
      have h1 := hlb 1 (by decide)
      have h2 := hlb 2 (by decide)
      rw [signatureBytes, h0, h1, h2, hrb, hfb]
      show (((bytes b.val).drop 0).take 18 ++ ((bytes b.val).drop 18).take 3168) ++
        (((bytes b.val).drop 3186).take 742 ++ (((bytes b.val).drop 3928).take 742 ++
          ((bytes b.val).drop 4670).take 976)) = bytes b.val
      rw [e1, ← List.append_assoc, e2, ← List.append_assoc, e3, e4, List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hlen)
    simp only [toSignature, signatureOfBytes, hbytes]

/-! ## Verification, on bytes -/

/-- **The extracted verifier, on bytes, is the statement's verification of those bytes**:
parsing the public key and the signature with the crate's `from_bytes`, then `verify`, returns on
every input, and returns `Sphincs.verifyWithKeccak` on the key, the message and the signature
that those bytes are. -/
theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 36#usize) (m : Array Std.U8 36#usize)
    (sig : Array Std.U8 5646#usize) :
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
