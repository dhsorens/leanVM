import LeanSphincsProofs.Hash

/-!
# `wots.rs`: the one-time key of an index, a chain, and the one-time leaf

`OtsKey::of_index`, `chain` and `wots_leaf` (with `encoding`, `digits`, `codeword`, `chain_ends`
and `wots_pk`), as extracted, compute the statement's `position`, `chain` and
`wotsPublicKeyFromSignature`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open LeanVM.Semantics (KeccakState)
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

variable {π : KeccakState → KeccakState}

namespace Wots

/-! ## `OtsKey::of_index` -/

/-- The heights of the layers below a layer, one more layer counted. -/
theorem heights_below_succ (l : ℕ) (hl : l < 3) :
    (layerHeights.take (l + 1)).sum = (layerHeights.take l).sum + layerHeights.getD l 0 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl

theorem heights_below_le (l : ℕ) : (layerHeights.take l).sum ≤ 28 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · rw [List.take_of_length_le (by simpa [layerHeights] using h)]
    decide

theorem height_le (l : ℕ) : layerHeights.getD l 0 ≤ 18 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · simp [layerHeights, h]

/-- The loop of `of_index`: the heights of the layers below `e`. -/
theorem of_index_loop_eq (e : Std.Usize) (he : e.val ≤ 3) :
    ∃ r : Std.Usize, wots.OtsKey.of_index_loop { start := 0#usize, «end» := e } 0#usize = ok r ∧
      r.val = (layerHeights.take e.val).sum := by
  unfold wots.OtsKey.of_index_loop
  refine range_loop (fun x => wots.OtsKey.of_index_loop.body x.1 x.2) e
    (fun n (acc : Std.Usize) => acc.val = (layerHeights.take n).sum) ?_ ?_ 0#usize 0#usize
    (by scalar_tac) (by simp)
  · intro i acc hi
    simp only [wots.OtsKey.of_index_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, range_next_ge i e hi,
      Aeneas.Std.bind_ok]
    rfl
  · intro i acc hi hacc
    obtain ⟨i', hi', hnext⟩ := range_next_lt i e hi
    obtain ⟨h, hh, hhv⟩ := layer_height i (by omega)
    have hb := heights_below_le i.val
    have hle := height_le i.val
    have hadd : acc + h ⦃ r => r.val = acc.val + h.val ⦄ := by step*
    obtain ⟨acc', hacc', hacc'v⟩ := WP.spec_imp_exists hadd
    refine ⟨i', acc', hi', ?_, ?_⟩
    · simp [wots.OtsKey.of_index_loop.body,
        core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, hh, hacc']
    · rw [hi', heights_below_succ i.val (by omega), hacc'v, hacc, hhv]

/-- **`OtsKey::of_index`** is the statement's `position` of an index at a layer. -/
theorem of_index_eq (layer : Std.Usize) (idx : Std.U64) (hl : layer.val < 3) :
    ∃ k, wots.OtsKey.of_index layer idx = ok k ∧ k.layer = layer ∧
      (k.tree.val, k.leaf.val) = position idx.val layer.val := by
  obtain ⟨height, hh, hhv⟩ := layer_height layer hl
  obtain ⟨below, hloop, hbelow⟩ := of_index_loop_eq layer (by omega)
  have hb := heights_below_le layer.val
  have hle := height_le layer.val
  have h : wots.OtsKey.of_index layer idx ⦃ k => k.layer = layer ∧
      k.tree.val = idx.val / 2 ^ below.val / 2 ^ height.val ∧
      k.leaf.val = idx.val / 2 ^ below.val % 2 ^ height.val ⦄ := by
    unfold wots.OtsKey.of_index
    simp only [hh, hloop, Aeneas.Std.bind_ok]
    have hpow : (1 : ℕ) <<< height.val % U64.size = 2 ^ height.val := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      rw [h64]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    step*
    · rw [i1_post, hpow]
      exact Nat.one_le_two_pow
    · have hi2 : i2.val = 2 ^ height.val - 1 := by rw [i2_post, i1_post, hpow]
      refine ⟨?_, ?_⟩
      · rw [i_post, e_post, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      · rw [i4_post, UScalar.cast_val_eq, i3_post, UScalar.val_and, hi2,
          Nat.and_two_pow_sub_one_eq_mod, e_post, Nat.shiftRight_eq_div_pow]
        apply Nat.mod_eq_of_lt
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; omega))
  obtain ⟨k, hk, hkl, hkt, hkf⟩ := WP.spec_imp_exists h
  refine ⟨k, hk, hkl, ?_⟩
  rw [hkt, hkf, hbelow, hhv]
  rfl


/-! ## A chain -/

/-- `CHAIN_LEN` is 16. -/
theorem chain_len : internals.CHAIN_LEN = ok 16#usize := by
  have h : internals.CHAIN_LEN ⦃ r => r = 16#usize ⦄ := by
    unfold internals.CHAIN_LEN internals.W
    step*
    · have := numBits_ge
      scalar_tac
    · have hb : (16 : ℕ) < Usize.size := Nat.lt_of_lt_of_le (by decide) usize_size_ge
      have : r.val = 16 := by rw [r_post]; exact Nat.mod_eq_of_lt hb
      scalar_tac
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- **`chain_step`**: the statement's step of chain `i` leaving position `j`. -/
theorem chain_step_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (i j : Std.Usize) (v : Array Std.U8 18#usize) (hi : i.val < 2 ^ 32) (hj : j.val < 2 ^ 32) :
    ∃ r, wots.chain_step seed k i j v = ok r ∧
      bytes r.val = Id.run (tweakableHash (inId π) (bytes seed.val)
        (address k.layer.val k.tree.val AddressType.chain k.leaf.val i.val j.val)
        (bytes v.val)) := by
  obtain ⟨a, ha, hab⟩ := key_adrs k keccak256.ADRS_CHAIN (UScalar.cast .U32 i) (UScalar.cast .U32 j)
  obtain ⟨r, hr, hrb⟩ := th_bytes H seed a v.to_slice
  refine ⟨r, ?_, ?_⟩
  · simp only [wots.chain_step, lift, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, Aeneas.Std.bind_ok]
    erw [Aeneas.Std.bind_ok, ha, Aeneas.Std.bind_ok]
    exact hr
  · rw [hrb, hab, cast_u32_val i hi, cast_u32_val j hj]
    simp [Array.to_slice, keccak256.ADRS_CHAIN, AddressType.chain]

/-- The statement's chain, walked no step. -/
theorem chain_zero (π' : KeccakState → Id KeccakState) (P : HashInput) (layer tree leaf i : ℕ)
    (value : HashInput) (start : ℕ) :
    Id.run (Sphincs.chain π' P layer tree leaf i value start start) = value := by
  rw [Sphincs.chain, Nat.sub_self]
  rfl

/-- The statement's chain, walked one more step. -/
theorem chain_succ (π' : KeccakState → Id KeccakState) (P : HashInput) (layer tree leaf i : ℕ)
    (value : HashInput) (start j : ℕ) (h : start ≤ j) :
    Id.run (Sphincs.chain π' P layer tree leaf i value start (j + 1)) =
      Id.run (tweakableHash π' P (address layer tree AddressType.chain leaf i j)
        (Id.run (Sphincs.chain π' P layer tree leaf i value start j))) := by
  simp only [Sphincs.chain, show j + 1 - start = (j - start) + 1 by omega, List.range'_concat,
    List.foldlM_append, Nat.one_mul, show start + (j - start) = j by omega]
  simp

end Wots

open Wots in
/-- **`chain`** walks the statement's chain. -/
theorem chain_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (i start steps : Std.Usize) (v : Array Std.U8 18#usize) (hi : i.val < 2 ^ 32)
    (hss : start.val + steps.val < 16) :
    ∃ r, wots.chain seed k i start steps v = ok r ∧
      bytes r.val = Id.run (Sphincs.chain (inId π) (bytes seed.val) k.layer.val k.tree.val
        k.leaf.val i.val (bytes v.val) start.val (start.val + steps.val)) := by
  have hsum : start + steps ⦃ r => r.val = start.val + steps.val ⦄ := by step*
  obtain ⟨e, he, hev⟩ := WP.spec_imp_exists hsum
  obtain ⟨r, hr, -, hinv⟩ := range_fold
    wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU818UsizeArrayU818 (seed, k, i) e
    (fun j (acc : Array Std.U8 18#usize) => start.val ≤ j ∧
      bytes acc.val = Id.run (Sphincs.chain (inId π) (bytes seed.val) k.layer.val k.tree.val
        k.leaf.val i.val (bytes v.val) start.val j))
    (by
      intro j acc hj ⟨hsj, hinv⟩
      obtain ⟨d, hd, hdb⟩ := chain_step_eq H seed k i j acc hi (by omega)
      refine ⟨d, ?_, by omega, ?_⟩
      · simp [wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU818UsizeArrayU818.call_mut, hd]
      · rw [chain_succ _ _ _ _ _ _ _ _ _ hsj, ← hinv, hdb])
    start v (by omega) ⟨Nat.le_refl _, (chain_zero _ _ _ _ _ _ _ _).symm⟩
  refine ⟨r, ?_, by rw [hinv, hev]⟩
  have h16 : e.val < 16 := by omega
  simp [wots.chain, he, chain_len, massert, h16, hr]

namespace Wots


/-! ## The encoding -/

theorem prefix_len : hash.PREFIX_LEN = ok 40#usize := by
  have h : hash.PREFIX_LEN ⦃ r => r = 40#usize ⦄ := by
    unfold hash.PREFIX_LEN internals.N keccak256.ADRS_LEN
    erw [Aeneas.Std.bind_ok]
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- Four writes that fill a buffer of 62 cells. -/
theorem four_writes {α : Type} (z : α) (a b c d : List α) (ha : a.length = 18)
    (hb : b.length = 22) (hc : c.length = 18) (hd : d.length = 4) :
    ((((List.replicate 62 z).setSlice! 0 a).setSlice! 18 b).setSlice! 40 c).setSlice! 58 d =
      a ++ b ++ c ++ d := by
  have h0 : List.replicate 62 z = List.replicate 18 z ++ List.replicate 44 z := by simp
  have h1 : List.replicate 44 z = List.replicate 22 z ++ List.replicate 22 z := by simp
  have h2 : List.replicate 22 z = List.replicate 18 z ++ List.replicate 4 z := by simp
  have e0 := setSlice!_mid' [] (List.replicate 18 z) (List.replicate 44 z) a 0 rfl (by simp [ha])
  have e1 := setSlice!_mid' a (List.replicate 22 z) (List.replicate 22 z) b 18 ha (by simp [hb])
  have e2 := setSlice!_mid' (a ++ b) (List.replicate 18 z) (List.replicate 4 z) c 40
    (by simp [ha, hb]) (by simp [hc])
  have e3 := setSlice!_mid' (a ++ b ++ c) (List.replicate 4 z) [] d 58
    (by simp [ha, hb, hc]) (by simp [hd])
  simp only [List.append_nil] at e3
  simp only [List.nil_append] at e0
  rw [h0, e0, h1, ← List.append_assoc, e1, h2, ← List.append_assoc, e2, e3]

/-- **`encoding_input`**: `P ‖ ADRS ‖ M ‖ counter`, the counter big endian. -/
theorem encoding_input_eq (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (msg : Array Std.U8 18#usize) (c : Std.U32) :
    ∃ a, wots.encoding_input seed k msg c = ok a ∧
      bytes a.val = bytes seed.val ++
        address k.layer.val k.tree.val AddressType.encoding k.leaf.val ++ bytes msg.val ++
        bigEndian 4 c.val := by
  obtain ⟨out, hout, houtv⟩ :=
    array_repeat 62#usize core.U8.Insts.CoreCloneClone (fun _ => rfl) 0#u8
  obtain ⟨s, back0, hi0, hs0, hb0⟩ := array_index_mut_range_to out 18#usize (by decide)
  have hc0 := copy_from_slice_u8 s seed.to_slice (by
    show s.val.length = seed.to_slice.val.length
    rw [hs0, houtv]; simp)
  obtain ⟨s3, back1, hi1, hs1, hb1⟩ :=
    array_index_mut_range (back0 seed.to_slice) 18#usize 40#usize (by decide) (by decide)
  obtain ⟨ad, had, hadb⟩ := key_adrs k hash.ADRS_ENCODING 0#u32 0#u32
  have hc1 := copy_from_slice_u8 s3 ad.to_slice (by
    show s3.val.length = ad.to_slice.val.length
    rw [hs1]; simp [List.slice])
  have h58 : 40#usize + 18#usize ⦃ r => r.val = 58 ⦄ := by step*
  obtain ⟨e, he, hev⟩ := WP.spec_imp_exists h58
  obtain ⟨s6, back2, hi2, hs2, hb2⟩ :=
    array_index_mut_range (back1 ad.to_slice) 40#usize e (by simp [hev]) (by simp [hev])
  have hc2 := copy_from_slice_u8 s6 msg.to_slice (by
    show s6.val.length = msg.to_slice.val.length
    rw [hs2]; simp [List.slice, hev])
  obtain ⟨s9, back3, hi3, hs3, hb3⟩ :=
    array_index_mut_range_from (back2 msg.to_slice) e (by simp [hev])
  have hc3 := copy_from_slice_u8 s9 (Aeneas.Std.core.num.U32.to_be_bytes c).to_slice (by
    show s9.val.length = (Aeneas.Std.core.num.U32.to_be_bytes c).to_slice.val.length
    rw [hs3]; simp [hev])
  refine ⟨back3 (Aeneas.Std.core.num.U32.to_be_bytes c).to_slice, ?_, ?_⟩
  · simp [wots.encoding_input, internals.N, hout, hi0, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, hc0, prefix_len, hi1, had, hc1, he, hi2, hc2, hi3,
      u32_to_be_bytes, hc3]
  · have hsl : seed.val.length = 18 := by simp
    have hal : ad.val.length = 22 := by simp
    have hml : msg.val.length = 18 := by simp
    have hbl : (Aeneas.Std.core.num.U32.to_be_bytes c).val.length = 4 := by simp
    have hval : (back3 (Aeneas.Std.core.num.U32.to_be_bytes c).to_slice).val =
        seed.val ++ ad.val ++ msg.val ++ (Aeneas.Std.core.num.U32.to_be_bytes c).val := by
      rw [hb3, hb2, hb1, hb0, houtv, hev, show (62#usize).val = 62 from rfl,
        show (18#usize).val = 18 from rfl, show (40#usize).val = 40 from rfl]
      have h := four_writes (0#u8) seed.val ad.val msg.val
        (Aeneas.Std.core.num.U32.to_be_bytes c).val hsl hal hml hbl
      have ts : ∀ {n : Std.Usize} (a : Array Std.U8 n), a.to_slice.val = a.val := by
        intro n a; simp [Array.to_slice]
      rw [ts, ts, ts, ts]
      exact h
    rw [hval, bytes_append, bytes_append, bytes_append, hadb, bytes_u32_to_be_bytes]
    simp [hash.ADRS_ENCODING, AddressType.encoding]

end Wots

open Wots in
/-- **`encoding`**: Keccak-256 of the encoding's input. -/
theorem encoding_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (msg : Array Std.U8 18#usize) (c : Std.U32) :
    ∃ d, wots.encoding seed k msg c = ok d ∧
      bytes d.val = Id.run (keccak (inId π) (bytes seed.val ++
        address k.layer.val k.tree.val AddressType.encoding k.leaf.val ++ bytes msg.val ++
        bigEndian 4 c.val)) := by
  obtain ⟨a, ha, hab⟩ := encoding_input_eq seed k msg c
  obtain ⟨d, hd, hdb⟩ := H.hash a.to_slice
  refine ⟨d, ?_, ?_⟩
  · simp [wots.encoding, ha, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hd]
  · rw [hdb, keccak_inId, ← hab]
    simp [Array.to_slice]

namespace Wots


/-! ## The codeword -/

/-- The statement's digit `i` of a hash: 4 bits, the most significant first. -/
def digit (D : HashInput) (i : ℕ) : ℕ := Sphincs.toNat D / 2 ^ (256 - 4 * (i + 1)) % 16

/-- `digits`'s closure: digit `n` of the hash, and itself. -/
theorem digits_closure (d : Array Std.U8 32#usize) (n : Std.Usize) (hn : n.val < 36) :
    ∃ r : Std.U8, wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n =
      ok (r, d) ∧ r.val = digit (bytes d.val) n.val := by
  have h : wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n
      ⦃ r => r.2 = d ∧ r.1.val = digit (bytes d.val) n.val ⦄ := by
    unfold wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    step*
    have h1 : i1 = d.val[i.val]! := by rw [i1_post1, getElem!_pos d.val i.val i1_post]
    rw [i_post] at h1
    have h4 : i4.val = 4 - 4 * (n.val % 2) := by omega
    have hb := toNat_bits (bytes d.val) 32 (n.val / 2) i4.val 4 (by simp) (by omega) (by omega)
    rw [bytes_getElem! d.val _ (by simp; omega)] at hb
    rw [digit, show 256 - 4 * (n.val + 1) = 8 * (32 - 1 - n.val / 2) + i4.val by omega,
      show (16 : ℕ) = 2 ^ 4 from rfl, hb,
      i6_post, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, i5_post, h1, Nat.shiftRight_eq_div_pow]
  obtain ⟨⟨r, c⟩, hr, hc, hv⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨r, hr, hv⟩

/-- The sum loop of `codeword`: the sum of the 36 digits. -/
theorem codeword_loop_eq (x : Array Std.U8 36#usize) (hx : ∀ n < 36, (x.val[n]!).val < 16) :
    ∃ r : Std.Usize, wots.codeword_loop { start := 0#usize, «end» := 36#usize } x 0#usize = ok r ∧
      r.val = (x.val.map (·.val)).sum := by
  have h36 : (36#usize).val = 36 := by decide
  unfold wots.codeword_loop
  obtain ⟨r, hr, hsum, -⟩ := range_loop (fun p => wots.codeword_loop.body x p.1 p.2) 36#usize
    (fun n (acc : Std.Usize) => acc.val = ((x.val.take n).map (·.val)).sum ∧ acc.val ≤ 15 * n)
    (by
      intro i acc hi
      simp only [wots.codeword_loop.body,
        core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, range_next_ge i _ hi,
        Aeneas.Std.bind_ok]
      rfl)
    (by
      intro i acc hi ⟨hacc, hb⟩
      obtain ⟨i', hi', hnext⟩ := range_next_lt i _ hi
      have hxi := hx i.val (by omega)
      have hus := usize_size_ge
      have h : wots.codeword_loop.body x { start := i, «end» := 36#usize } acc
          ⦃ r => ∃ acc' : Std.Usize, r = .cont ({ start := i', «end» := 36#usize }, acc') ∧
            acc'.val = acc.val + (x.val[i.val]!).val ⦄ := by
        unfold wots.codeword_loop.body
        simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext,
          Aeneas.Std.bind_ok, core.Usize.Insts.CoreConvertFromU8.from]
        step*
        refine ⟨sum1, rfl, ?_⟩
        rw [sum1_post, i1_post1, getElem!_pos x.val i.val i1_post, UScalar.cast_val_eq]
        congr 1
        exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨r, hr, acc', rfl, hacc'⟩ := WP.spec_imp_exists h
      refine ⟨i', acc', hi', hr, ?_, ?_⟩
      · have hil : i.val < x.val.length := by simp; omega
        rw [hi', List.take_succ_eq_append_getElem hil, List.map_append, List.sum_append, hacc',
          hacc, getElem!_pos x.val i.val hil]
        simp
      · omega)
    0#usize 0#usize (by scalar_tac) (by simp)
  refine ⟨r, hr, ?_⟩
  rw [hsum, h36, List.take_of_length_le (by simp)]

/-- **`codeword`**: the hash's digits, if they sum to the target. -/
theorem codeword_eq (d : Array Std.U8 32#usize) :
    ∃ o, wots.codeword d = ok o ∧
      (((List.range 36).map (digit (bytes d.val))).sum = 340 →
        ∃ x : Array Std.U8 36#usize, o = .Some x ∧
          ∀ n < 36, (x.val[n]!).val = digit (bytes d.val) n) ∧
      (((List.range 36).map (digit (bytes d.val))).sum ≠ 340 → o = .None) := by
  have h36 : (36#usize).val = 36 := by decide
  obtain ⟨x, hx, hxv⟩ := from_fn_pred 36#usize
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 d
    (fun n (r : Std.U8) => r.val = digit (bytes d.val) n)
    (fun i hi => digits_closure d i (by omega))
  rw [h36] at hxv
  obtain ⟨s, hs, hsv⟩ := codeword_loop_eq x (fun n hn => by
    rw [hxv n hn, digit]
    exact Nat.mod_lt _ (by decide))
  have hmap : x.val.map (·.val) = (List.range 36).map (digit (bytes d.val)) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < 36 := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hxv n hn,
        getElem!_pos x.val n (by simpa using hn)]
  rw [hmap] at hsv
  have hrun : wots.codeword d = ok (if s = 340#usize then .Some x else .None) := by
    simp [wots.codeword, wots.digits, hx, internals.V, hs, internals.TARGET_SUM,
      core.bool.Bool.then_some]
  refine ⟨_, hrun, ?_, ?_⟩
  · intro h
    have : s = 340#usize := (UScalar.eq_equiv _ _).2 (by rw [hsv, h]; rfl)
    exact ⟨x, by simp [this], hxv⟩
  · intro h
    have : s ≠ 340#usize := fun e => h (by rw [← hsv, e]; rfl)
    simp [this]

/-! ## The chains' ends and the leaf -/

end Wots

open Wots in
/-- **`chain_ends`**: each chain walked from its digit to its end. -/
theorem chain_ends_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (x : Array Std.U8 36#usize) (values : Array (Array Std.U8 18#usize) 36#usize)
    (hx : ∀ n < 36, (x.val[n]!).val < 16) :
    ∃ ends, wots.chain_ends seed k x values = ok ends ∧
      ∀ n < 36, bytes (ends.val[n]!).val = Id.run (Sphincs.chain (inId π) (bytes seed.val)
        k.layer.val k.tree.val k.leaf.val n (bytes (values.val[n]!).val) (x.val[n]!).val 15) := by
  have h36 : (36#usize).val = 36 := by decide
  have hus := usize_size_ge
  obtain ⟨ends, he, hev⟩ := from_fn_pred 36#usize
    wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818 (x, seed, k, values)
    (fun n (r : Array Std.U8 18#usize) => bytes r.val = Id.run (Sphincs.chain (inId π)
      (bytes seed.val) k.layer.val k.tree.val k.leaf.val n (bytes (values.val[n]!).val)
      (x.val[n]!).val 15))
    (by
      intro i hi
      rw [h36] at hi
      have hxi := hx i.val hi
      have hc : (UScalar.cast .Usize (x.val[i.val]!)).val = (x.val[i.val]!).val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      have h15 : 16#usize - 1#usize ⦃ r => r.val = 15 ⦄ := by step*
      obtain ⟨f, hf, hfv⟩ := WP.spec_imp_exists h15
      have hsub : f - UScalar.cast .Usize (x.val[i.val]!) ⦃ r =>
          r.val = 15 - (x.val[i.val]!).val ⦄ := by
        step*
      obtain ⟨g, hg, hgv⟩ := WP.spec_imp_exists hsub
      obtain ⟨r, hr, hrb⟩ := chain_eq H seed k i (UScalar.cast .Usize (x.val[i.val]!)) g
        (values.val[i.val]!) (by omega) (by omega)
      have hix := array_index_eq x i (by omega)
      have hiv := array_index_eq values i (by omega)
      generalize x.val[i.val]! = xi at *
      generalize values.val[i.val]! = vi at *
      refine ⟨r, ?_, ?_⟩
      · simp [wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut,
          hix, hiv, lift, chain_len, hf, hg, hr]
      · rw [hrb, hc, hgv, show xi.val + (15 - xi.val) = 15 by omega])
  exact ⟨ends, by simpa [wots.chain_ends] using he, by simpa [h36] using hev⟩

/-- **`wots_pk`**: the hash of the chains' ends at the key's `WOTS_PK` address. -/
theorem wots_pk_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (ends : Array (Array Std.U8 18#usize) 36#usize) :
    ∃ r, wots.wots_pk seed k ends = ok r ∧
      bytes r.val = Id.run (tweakableHash (inId π) (bytes seed.val)
        (address k.layer.val k.tree.val AddressType.wotsPublicKey k.leaf.val) (flat ends.val)) := by
  obtain ⟨a, ha, hab⟩ := key_adrs k keccak256.ADRS_WOTS_PK 0#u32 0#u32
  obtain ⟨r, hr, hrb⟩ := th_digests_bytes H seed a ends (by
    have := usize_size_ge
    scalar_tac)
  refine ⟨r, ?_, ?_⟩
  · unfold wots.wots_pk
    erw [Aeneas.Std.bind_ok]
    rw [ha, Aeneas.Std.bind_ok]
    exact hr
  · rw [hrb, hab]
    simp [keccak256.ADRS_WOTS_PK, AddressType.wotsPublicKey]

namespace Wots


/-- The statement's leaf from a signature, in `Id`, by cases on the digits' sum. -/
theorem wotsPublicKeyFromSignature_run (P : HashInput) (layer tree leaf : ℕ)
    (M counter values : HashInput) (hc : counter.length = 4) :
    Id.run (wotsPublicKeyFromSignature (inId π) P layer tree leaf M (counter ++ values)) =
      let D := hashBytes π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)
      let x := (List.range 36).map (digit D)
      if x.sum = 340 then
        some (Id.run (tweakableHash (inId π) P
          (address layer tree AddressType.wotsPublicKey leaf)
          (((chunks values 18).zipIdx.map fun p : HashInput × ℕ =>
            Id.run (Sphincs.chain (inId π) P layer tree leaf p.2 p.1 (x.getD p.2 0) 15)).flatten)))
      else none := by
  have ht : (counter ++ values).take 4 = counter := by rw [← hc, List.take_left]
  have hd : (counter ++ values).drop 4 = values := by rw [← hc, List.drop_left]
  have hdig : Id.run (digits (inId π) P layer tree leaf M counter) =
      (List.range 36).map
        (digit (hashBytes π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter))) :=
    rfl
  unfold wotsPublicKeyFromSignature
  rw [ht, hd]
  simp only [Id.run_bind, hdig, targetSum, valueBytes, Sphincs.chainLength]
  split
  · simp
  · next h =>
    have h' : ((List.range 36).map
        (digit (hashBytes π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)))).sum
          = 340 := by simpa using h
    simp only [h', ↓reduceIte, Id.run_bind, Id.run_map, id_mapM]

end Wots

open Wots in
/-- **`wots_leaf`**: the leaf the statement's `wotsPublicKeyFromSignature` reaches from the
counter and the values, or neither. -/
theorem wots_leaf_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (msg : Array Std.U8 18#usize) (c : Std.U32) (sig : Array (Array Std.U8 18#usize) 36#usize) :
    ∃ o, wots.wots_leaf seed k msg c sig = ok o ∧
      (ofOption o).map (fun p => bytes p.2.val) =
        Id.run (wotsPublicKeyFromSignature (inId π) (bytes seed.val) k.layer.val k.tree.val
          k.leaf.val (bytes msg.val) (bigEndian 4 c.val ++ flat sig.val)) := by
  obtain ⟨d, hd, hdb⟩ := encoding_eq H seed k msg c
  obtain ⟨o, ho, hsome, hnone⟩ := codeword_eq d
  rw [wotsPublicKeyFromSignature_run _ _ _ _ _ _ _ (bigEndian_length _ _), ← keccak_inId, ← hdb]
  by_cases hs : ((List.range 36).map (digit (bytes d.val))).sum = 340
  · obtain ⟨x, rfl, hx⟩ := hsome hs
    obtain ⟨ends, he, hev⟩ := chain_ends_eq H seed k x sig (fun n hn => by
      rw [hx n hn, digit]
      exact Nat.mod_lt _ (by decide))
    obtain ⟨r, hr, hrb⟩ := wots_pk_eq H seed k ends
    have hflat : flat ends.val = ((chunks (flat sig.val) 18).zipIdx.map
        fun p : HashInput × ℕ => Id.run (Sphincs.chain (inId π) (bytes seed.val) k.layer.val
          k.tree.val k.leaf.val p.2 p.1 (((List.range 36).map (digit (bytes d.val))).getD p.2 0)
          15)).flatten := by
      rw [flat_eq, chunks_flat]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun n h1 h2 => ?_)
      have hn : n < 36 := by simpa using h1
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [← getElem!_pos ends.val n (by simpa using hn),
        ← getElem!_pos sig.val n (by simpa using hn), hev n hn, hx n hn]
      simp [hn]
    rw [hflat] at hrb
    refine ⟨.Some (x, r), ?_, ?_⟩
    · simp [wots.wots_leaf, hd, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, he, hr]
    · simp only [ofOption, Option.map_some, hs, ↓reduceIte, hrb]
  · have := hnone hs
    subst this
    refine ⟨.None, ?_, ?_⟩
    · simp [wots.wots_leaf, hd, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · simp [ofOption, hs]

namespace Wots

end Wots

end LeanSphincsProofs
