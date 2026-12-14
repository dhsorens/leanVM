import VerifierProofs.Hash.Permutation

/-!
# The verifier's `keccak_hash` is Keccak-256

`xor_block` XORs a block's 17 lanes into the state (`xor_block_lanes`), and with `keccak_f` that
is one step of the statement's sponge (`absorb_eq`). `keccak_hash` is then the whole blocks
(`hash_loop`), the padded last block (`pad_eq`) and the digest's bytes, on the lemmas of
`Keccak256Proofs.Hasher` about the statement's `absorbWith`. Its second loop is
`keccak256::digest_of`'s term for term (`digest_loop_same`), so that loop's proof is reused.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash
open Keccak256Proofs (lane64 toState bytes b8 leNat range_next_lt range_next_ge bind_of_eq)
open Keccak256Proofs.Permutation (exists_of_spec range_step range_stop loop_induct)
open Keccak256Proofs.Hasher (absorbBlock blocks)

namespace VerifierProofs.Hash

namespace Sponge
open verifier Permutation

theorem rate_lanes : hash.RATE / 8#usize = ok 17#usize := by
  obtain ⟨r, hr, hv⟩ := Keccak256Proofs.ok_of_triple (x := hash.RATE / 8#usize)
    (P := fun r => r.val = 17) (by
      hax_mvcgen
      rename_i r hr
      rw [hr]
      simp [hash.RATE])
  rw [hr]
  congr 1
  scalar_tac

/-- One turn of `xor_block`'s loop: lane `i` of the block XORed into lane `i` of the state. -/
theorem xor_body (block : Slice Std.U8) (h : 136 ≤ block.length) (i e : Std.Usize)
    (he : e.val = 17) (hi : i.val < e.val) (st : Array Std.U64 25#usize) :
    ∃ (s : Std.Usize) (st' : Array Std.U64 25#usize) (v : Std.U64), s.val = i.val + 1 ∧
      hash.xor_block_loop.body block { start := i, «end» := e } st =
        ok (.cont ({ start := s, «end» := e }, st')) ∧
      st'.val = st.val.set i.val v ∧
      lane64 v = lane64 st.val[i.val]! ^^^ littleEndianLane (bytes block.val) i.val := by
  obtain ⟨s, hs, hnext⟩ := range_next_lt i e hi
  have hmul : 8#usize * i ⦃ r => r.val = 8 * i.val ⦄ := by step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists hmul
  have hadd : i1 + 8#usize ⦃ r => r.val = 8 * i.val + 8 ⦄ := by step*
  obtain ⟨i2, hi2, hi2v⟩ := WP.spec_imp_exists hadd
  have hbl : 136 ≤ block.val.length := h
  obtain ⟨sl, hsl, hslv⟩ := Keccak256Proofs.Hasher.slice_index_range block i1 i2 (by omega)
    (by show i2.val ≤ block.val.length; omega)
  have hlen : sl.val.length = 8 := by simp [hslv, List.slice, hi1v, hi2v]; omega
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.Hasher.try_from_8 sl hlen
  have hidx := Keccak256Proofs.Hasher.array_index_usize st i (by scalar_tac)
  obtain ⟨st', hst', hst'v⟩ := Keccak256Proofs.Hasher.array_update st i
    (st.val[i.val]! ^^^ Aeneas.Std.core.num.U64.from_le_bytes a) (by scalar_tac)
  refine ⟨s, st', _, hs, ?_, hst'v, ?_⟩
  · unfold hash.xor_block_loop.body
    have hnext' : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e } =
        ok (some i, { start := s, «end» := e }) := hnext
    rw [hnext']
    erw [Aeneas.Std.bind_ok]
    refine (bind_of_eq hi1 _).trans ?_
    refine (bind_of_eq hi2 _).trans ?_
    refine (bind_of_eq hsl _).trans ?_
    refine (bind_of_eq ha _).trans ?_
    refine (bind_of_eq (v := a) rfl _).trans ?_
    refine (bind_of_eq (v := Aeneas.Std.core.num.U64.from_le_bytes a) rfl _).trans ?_
    refine (bind_of_eq hidx _).trans ?_
    refine (bind_of_eq (v := st.val[i.val]! ^^^ Aeneas.Std.core.num.U64.from_le_bytes a) rfl
      _).trans ?_
    exact (bind_of_eq hst' _).trans rfl
  · rw [Keccak256Proofs.Sponge.lane64_xor]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [Keccak256Proofs.Hasher.from_le_bytes_toNat,
      Keccak256Proofs.Hasher.lane_toNat _ _ (by simp; omega), hav, hslv, hi1v, hi2v]
    simp [List.slice, bytes, List.map_take, List.map_drop]

theorem xor_done (block : Slice Std.U8) (i e : Std.Usize) (st : Array Std.U64 25#usize)
    (hi : e.val ≤ i.val) :
    hash.xor_block_loop.body block { start := i, «end» := e } st = ok (.done st) := by
  unfold hash.xor_block_loop.body
  rw [range_stop _ _ hi]
  simp

/-- **`xor_block`**, lane by lane. -/
theorem xor_block_lanes (state : Array Std.U64 25#usize) (block : Slice Std.U8)
    (h : 136 ≤ block.length) :
    ∃ state', hash.xor_block state block = ok state' ∧
      ∀ k < 25, lane64 state'.val[k]! =
        if k < 17 then lane64 state.val[k]! ^^^ littleEndianLane (bytes block.val) k
        else lane64 state.val[k]! := by
  obtain ⟨st, hst, hlt, hge⟩ := fill_loop_pred
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize ↦
      hash.xor_block_loop.body block x.1 x.2) 17#usize 17 rfl (by simp)
    (fun k v ↦ lane64 v = lane64 state.val[k]! ^^^ littleEndianLane (bytes block.val) k) state
    (fun i acc hi ↦ xor_done block i _ acc hi) (fun i acc hi hacc ↦ by
      obtain ⟨s, st', v, hs, hb, hv, hl⟩ := xor_body block h i 17#usize rfl hi acc
      exact ⟨s, st', v, hs, hb, hv, by rw [hl, hacc]⟩)
  refine ⟨st, ?_, fun k _ ↦ ?_⟩
  · unfold hash.xor_block hash.xor_block_loop
    exact (bind_of_eq rate_lanes _).trans hst
  · split_ifs with hk
    · exact hlt k hk
    · rw [hge k (by omega)]

/-- One sponge step, `xor_block` then `keccak_f`: the statement's, on the block's bytes. -/
theorem absorb_eq (st : Array Std.U64 25#usize) (block : Slice Std.U8) (h : 136 ≤ block.length) :
    ∃ st1 st2, hash.xor_block st block = ok st1 ∧ hash.keccak_f st1 = ok st2 ∧
      toState st2 = absorbBlock keccakF1600 (toState st) (bytes block.val) := by
  obtain ⟨st1, hst1, hl⟩ := xor_block_lanes st block h
  obtain ⟨st2, hst2, hv⟩ := keccak_f_spec st1
  refine ⟨st1, st2, hst1, hst2, hv.trans (congrArg keccakF1600 ?_)⟩
  refine toState_of_lanes st1 _ fun i ↦ ?_
  rw [hl i.val i.isLt, Keccak256Proofs.Sponge.lane_toState st i.val i.isLt]

/-- One turn of `keccak_hash`'s first loop: block `k` absorbed. -/
theorem hash_body (data : Slice Std.U8) (k e : Std.Usize) (st : Array Std.U64 25#usize)
    (hk : k.val < e.val) (he : 136 * e.val ≤ data.length) :
    ∃ (k' : Std.Usize) (st' : Array Std.U64 25#usize),
      hash.keccak_hash_loop0.body data { start := k, «end» := e } st =
        ok (.cont ({ start := k', «end» := e }, st')) ∧ k'.val = k.val + 1 ∧
      toState st' = absorbBlock keccakF1600 (toState st)
        (((bytes data.val).drop (rate * k.val)).take rate) := by
  obtain ⟨k', hk', hnext⟩ := range_next_lt k e hk
  have hmax : data.val.length ≤ Usize.max := by scalar_tac
  have hdl : data.length = data.val.length := rfl
  have hm1 : k * hash.RATE ⦃ r => r.val = 136 * k.val ⦄ := by
    simp only [hash.RATE]
    step*
  obtain ⟨i, hi, hiv⟩ := WP.spec_imp_exists hm1
  have hm2 : k' * hash.RATE ⦃ r => r.val = 136 * k.val + 136 ⦄ := by
    simp only [hash.RATE]
    step*
  obtain ⟨i2, hi2, hi2v⟩ := WP.spec_imp_exists hm2
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.slice_index_range data i i2 (by omega) (by omega)
  have hlen : s.val.length = 136 := by
    simp [hsv, List.slice, hiv, hi2v]; omega
  obtain ⟨st1, st2, hst1, hst2, hv⟩ := absorb_eq st s (by show 136 ≤ s.val.length; omega)
  have hadd : k + 1#usize = ok k' := by
    have : k + 1#usize ⦃ r => r = k' ⦄ := by
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists this
    exact hr
  refine ⟨k', st2, ?_, hk', ?_⟩
  · unfold hash.keccak_hash_loop0.body
    have hnext' : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := k, «end» := e } =
        ok (some k, { start := k', «end» := e }) := hnext
    rw [hnext']
    erw [Aeneas.Std.bind_ok]
    refine (bind_of_eq hi _).trans ?_
    refine (bind_of_eq hadd _).trans ?_
    refine (bind_of_eq hi2 _).trans ?_
    refine (bind_of_eq hs _).trans ?_
    refine (bind_of_eq hst1 _).trans ?_
    exact (bind_of_eq hst2 _).trans rfl
  · rw [hv, hsv, hiv, hi2v]
    simp [List.slice, bytes, List.map_take, List.map_drop, rate]

theorem hash_done (data : Slice Std.U8) (k e : Std.Usize) (st : Array Std.U64 25#usize)
    (hk : e.val ≤ k.val) :
    hash.keccak_hash_loop0.body data { start := k, «end» := e } st = ok (.done st) := by
  unfold hash.keccak_hash_loop0.body
  rw [range_stop _ _ hk]
  simp

/-- **`keccak_hash`'s first loop**: the whole blocks absorbed. -/
theorem hash_loop (data : Slice Std.U8) (e : Std.Usize) (he : 136 * e.val ≤ data.length)
    (st : Array Std.U64 25#usize) :
    ∃ st', hash.keccak_hash_loop0 { start := 0#usize, «end» := e } data st = ok st' ∧
      toState st' = blocks keccakF1600 e.val (toState st) (bytes data.val) := by
  unfold hash.keccak_hash_loop0
  refine Keccak256Proofs.range_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize ↦
      hash.keccak_hash_loop0.body data x.1 x.2) e
    (fun i acc ↦ toState acc = blocks keccakF1600 i (toState st) (bytes data.val))
    (fun i acc hi ↦ hash_done data i e acc hi) ?_ 0#usize st (by simp) rfl
  intro i acc hi hinv
  obtain ⟨k', st', hbody, hk', hst'⟩ := hash_body data i e acc hi he
  exact ⟨k', st', hk', hbody, by rw [hk', Keccak256Proofs.Hasher.blocks_succ, ← hinv, hst']⟩

/-- `keccak_hash`'s second loop is `keccak256::digest_of`'s, term for term. -/
theorem digest_loop_same : hash.keccak_hash_loop1 = keccak256.digest_of_loop := rfl

/-- The padded last block: the tail written over zeros, `0x01` after it, `0x80` into the last
byte. -/
theorem pad_eq (tail : List Std.U8) (h : tail.length < 136) (b1 b2 b3 : List Std.U8)
    (hb1 : b1 = tail ++ List.replicate (136 - tail.length) 0#u8)
    (hb2 : b2 = b1.set tail.length (b1[tail.length]! ^^^ 1#u8))
    (hb3 : b3 = b2.set 135 (b2[135]! ^^^ 128#u8)) :
    bytes b3 = padBlock (bytes tail) := by
  have hL : bytes b1 = bytes tail ++ List.replicate (rate - (bytes tail).length) 0 := by
    rw [hb1]
    simp [bytes, rate]
    exact Or.inr rfl
  have hbl : (bytes tail).length < 136 := by simpa using h
  rw [hb3, Keccak256Proofs.Hasher.bytes_set, Keccak256Proofs.Hasher.b8_xor,
    ← Keccak256Proofs.Hasher.bytes_getElem!, hb2, Keccak256Proofs.Hasher.bytes_set,
    Keccak256Proofs.Hasher.b8_xor, ← Keccak256Proofs.Hasher.bytes_getElem!, hL,
    ← Keccak256Proofs.bytes_length tail]
  simp only [padBlock]
  rw [Keccak256Proofs.Hasher.modify_eq_set _ _ _ (by simp [rate]; omega),
    Keccak256Proofs.Hasher.modify_eq_set _ _ _ (by simp [rate]; omega)]
  have e1 : 135 = rate - 1 := by decide
  have e2 : b8 1#u8 = padFirst := by decide
  have e3 : b8 128#u8 = padLast := by decide
  rw [e1, e2, e3]

end Sponge

open Sponge Keccak256Proofs.Hasher Keccak256Proofs.Sponge in
/-- **The verifier's `keccak_hash` is Keccak-256**, over Keccak-f[1600], as bytes. -/
theorem keccak_hash_spec (data : Slice Std.U8) :
    ∃ d, verifier.hash.keccak_hash data = ok d ∧
      bytes d.val = digestBytes (keccak256 (bytes data.val)) := by
  have hrate : rate = 136 := rfl
  obtain ⟨st0, hst0, hst0v⟩ :=
    Keccak256Proofs.array_repeat 25#usize core.U64.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u64
  have hdiv : data.len / verifier.hash.RATE ⦃ r => r.val = data.val.length / 136 ⦄ := by
    simp only [verifier.hash.RATE]
    step*
  obtain ⟨n, hn, hnv⟩ := WP.spec_imp_exists hdiv
  have hle : 136 * n.val ≤ data.val.length := by rw [hnv]; exact Nat.mul_div_le _ _
  obtain ⟨st1, hst1, hst1v⟩ := hash_loop data n hle st0
  have hmul : n * verifier.hash.RATE ⦃ r => r.val = 136 * n.val ⦄ := by
    simp only [verifier.hash.RATE]
    step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists hmul
  obtain ⟨t, ht, htv⟩ := slice_index_from data i1 (by simp [Slice.length]; omega)
  have htl : t.val.length < 136 := by
    rw [htv, List.length_drop, hi1v, hnv]
    have := Nat.mod_lt data.val.length (show 0 < 136 by decide)
    have := Nat.div_add_mod data.val.length 136
    omega
  obtain ⟨z, hz, hzv⟩ :=
    Keccak256Proofs.array_repeat 136#usize core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u8
  have hlv : t.len.val = t.val.length := by simp
  obtain ⟨s, back, hidx, hsv, hback⟩ :=
    Keccak256Proofs.Hasher.array_index_mut_range_to z t.len (by simp; omega)
  have hcopy := Keccak256Proofs.copy_from_slice_u8 s t (by simp [Slice.length, hsv, hzv]; omega)
  have hbv : (back t).val = t.val ++ List.replicate (136 - t.val.length) 0#u8 := by
    rw [hback, hzv]
    exact setSlice!_zero_replicate 136 _ _ (by omega)
  have hi3 := array_index_usize (back t) t.len (by simp; omega)
  obtain ⟨b2, hb2, hb2v⟩ := array_update (back t) t.len ((back t).val[t.len.val]! ^^^ 1#u8)
    (by simp; omega)
  have hsub : verifier.hash.RATE - 1#usize = ok 135#usize := by
    have : verifier.hash.RATE - 1#usize ⦃ r => r = 135#usize ⦄ := by
      simp only [verifier.hash.RATE]
      step*
    obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists this
    exact hr
  have hi6 := array_index_usize b2 135#usize (by decide)
  obtain ⟨b3, hb3, hb3v⟩ := array_update b2 135#usize (b2.val[(135#usize).val]! ^^^ 128#u8)
    (by decide)
  have hpad : bytes b3.val = padBlock (bytes t.val) :=
    pad_eq t.val htl _ _ _ hbv (by rw [hb2v, hlv]) hb3v
  obtain ⟨st2, st3, hst2, hst3, hst3v⟩ := absorb_eq st1 b3.to_slice (by simp [Slice.length])
  obtain ⟨v0, hv0, -⟩ :=
    Keccak256Proofs.array_repeat 32#usize core.U8.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u8
  obtain ⟨d, hd, hdv⟩ := digest_loop_eq st3 4#usize (by decide) v0
  refine ⟨d, ?_, ?_⟩
  · unfold verifier.hash.keccak_hash
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice]
    refine (bind_of_eq hst0 _).trans ?_
    refine (bind_of_eq (v := data.len) rfl _).trans ?_
    refine (bind_of_eq hn _).trans ?_
    refine (bind_of_eq hst1 _).trans ?_
    refine (bind_of_eq hi1 _).trans ?_
    refine (bind_of_eq ht _).trans ?_
    refine (bind_of_eq hz _).trans ?_
    refine (bind_of_eq (v := t.len) rfl _).trans ?_
    refine (bind_of_eq hidx _).trans ?_
    refine (bind_of_eq hcopy _).trans ?_
    refine (bind_of_eq hi3 _).trans ?_
    refine (bind_of_eq (v := (back t).val[t.len.val]! ^^^ 1#u8) rfl _).trans ?_
    refine (bind_of_eq hb2 _).trans ?_
    refine (bind_of_eq hsub _).trans ?_
    refine (bind_of_eq hi6 _).trans ?_
    refine (bind_of_eq (v := b2.val[(135#usize).val]! ^^^ 128#u8) rfl _).trans ?_
    refine (bind_of_eq hb3 _).trans ?_
    refine (bind_of_eq (v := b3.to_slice) rfl _).trans ?_
    refine (bind_of_eq hst2 _).trans ?_
    refine (bind_of_eq hst3 _).trans ?_
    refine (bind_of_eq hv0 _).trans ?_
    rw [digest_loop_same]
    exact (bind_of_eq hd _).trans rfl
  · have hz0 : toState st0 = Vector.replicate 25 0 := by
      apply Vector.ext
      intro i hi
      have hst0v' : st0.val = List.replicate 25 0#u64 := hst0v
      simp only [toState, Vector.getElem_ofFn, Vector.getElem_replicate]
      rw [hst0v', List.getElem!_replicate _ hi]
      rfl
    have hfin : toState st3 = Id.run (absorbWith (fun s ↦ pure (keccakF1600 s))
        ((bytes data.val).length / 136) (Vector.replicate 25 0) (bytes data.val)) := by
      rw [← hz0]
      refine Eq.trans ?_ (Keccak256Proofs.Hasher.absorbWith_eq keccakF1600 _ _ _).symm
      have hb3s : b3.to_slice.val = b3.val := by simp
      rw [hst3v, hst1v, hb3s, hpad, htv, hi1v, hnv, hrate]
      simp [bytes, List.map_drop]
    rw [hdv, Keccak256Proofs.KeccakSpec.keccak256_unfold, ← hfin]
    simp [digestBytes, laneBytes, lane_toState, List.range_succ]

end VerifierProofs.Hash
