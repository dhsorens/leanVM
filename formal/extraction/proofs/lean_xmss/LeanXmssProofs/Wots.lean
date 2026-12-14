import LeanXmssProofs.Hash
import LeanXmssProofs.Codeword

/-!
# `wots.rs`: a chain, the codeword, and the one-time leaf

`chain`, `chain_ends`, `value_lanes`, `is_codeword`, `digits`, `codeword`, `digest_input`,
`message_digest` and `wots_leaf` (with `chain_adrs`, `chain_step`, `wots_pk_adrs` and `wots_pk`),
as extracted, compute the statement's `Verification.chainWalk`, `recoverChain`, `Codeword.decode`,
`digestInput`, `messageDigest` and `otsLeaf`.

`chain` is a `fold` over a range and `chain_ends`, `value_lanes` and `digits` are `from_fn`s of
closures: they are proved as extracted. `is_codeword` sums the digits of three lanes with two
population counts each, whose library model is a loop over the 64 bits (`Codeword.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig HashSig.OverPermutation LeanXmss
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)
open lean_xmss
open Keccak256Proofs

namespace LeanXmssProofs

/-! ## The constants -/

/-- `CHAIN_LEN` is 4. -/
theorem chain_len : internals.CHAIN_LEN = ok 4#usize := by
  have h : internals.CHAIN_LEN ⦃ r => r = 4#usize ⦄ := by
    unfold internals.CHAIN_LEN internals.W
    step*
    · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> scalar_tac
    · have hb : (4 : Nat) < Usize.size := by
        rw [Usize.size_def]; cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
      have : r.val = 4 := by rw [r_post]; exact Nat.mod_eq_of_lt hb
      scalar_tac
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- `V` is 72. -/
theorem v_eq : internals.V = ok 72#usize := by
  have h : internals.V ⦃ r => r = 72#usize ⦄ := by
    unfold internals.V hash.N internals.W
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- A `usize` below `2^32` cast to `u32` keeps its value. -/
theorem cast_u32_val (x : Std.Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-! ## A chain -/

/-- `chain_adrs`: the address of the step leaving position `j` of chain `i` of key `e`. -/
theorem chain_adrs_eq (e : Std.U32) (i j : Std.Usize) (key : LeafIndex) (ci : ChainIndex)
    (st : ChainStep) (he : e.val = key.val) (hi : i.val = ci.val) (hj : j.val = st.val) :
    ∃ a, wots.chain_adrs e i j = ok a ∧ bytes a.val = hashDomainAddress (.chain key ci st) := by
  obtain ⟨a, ha, hv⟩ := adrs_eq keccak256.ADRS_CHAIN e (UScalar.cast .U32 i) (UScalar.cast .U32 j)
  have hp : (pure keccak256.ADRS_CHAIN : RustM Std.U8) = ok keccak256.ADRS_CHAIN := rfl
  refine ⟨a, by simp only [wots.chain_adrs, lift, hp, Aeneas.Std.bind_ok, ha], ?_⟩
  have hci : ci.val < 72 := ci.isLt
  have hst : st.val < 3 := st.isLt
  rw [hv, cast_u32_val i (by omega), cast_u32_val j (by omega), he, hi, hj]
  simp [hashDomainAddress, keccak256.ADRS_CHAIN]

section
variable {π : KeccakState → KeccakState}

/-- `chain_step`: the statement's hash of a value at a chain step. -/
theorem chain_step_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize) (e : Std.U32)
    (i j : Std.Usize) (value : Array Std.U8 18#usize) (key : LeafIndex) (ci : ChainIndex)
    (st : ChainStep) (he : e.val = key.val) (hi : i.val = ci.val) (hj : j.val = st.val) :
    ∃ r, wots.chain_step pp e i j value = ok r ∧
      toDigest r = Id.run (Verification.tweakableHash (inId π) (toDigest pp) (.chain key ci st)
        (littleEndianBytes 18 (toDigest value))) := by
  obtain ⟨a, ha, hav⟩ := chain_adrs_eq e i j key ci st he hi hj
  obtain ⟨d, hd, hdv⟩ := th_at H pp a (.chain key ci st) value.to_slice hav
  refine ⟨d, ?_, ?_⟩
  · simp [wots.chain_step, ha, core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
      hd]
  · rw [hdv, littleEndianBytes_toDigest]
    simp [Array.to_slice]

/-- **`chain`** walks the statement's chain. -/
theorem chain_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize)
    (e : Std.U32) (i start steps : Std.Usize) (v : Array Std.U8 18#usize)
    (key : LeafIndex) (ci : ChainIndex) (he : e.val = key.val)
    (hi : i.val = ci.val) (hss : start.val + steps.val ≤ 3) :
    ∃ r, wots.chain pp e i start steps v = ok r ∧
      toDigest r = Id.run (Verification.chainWalk (inId π) (toDigest pp) key ci start.val
        steps.val (toDigest v)) := by
  have hsum : start + steps ⦃ r => r.val = start.val + steps.val ⦄ := by step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists hsum
  have hfold := range_fold
    wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU818UsizeArrayU818 (pp, e, i) i1
    (fun j (acc : Array Std.U8 18#usize) => start.val ≤ j ∧
      toDigest acc = Id.run (Verification.chainWalk (inId π)
        (toDigest pp) key ci start.val (j - start.val) (toDigest v)))
    ?_ start v (by omega) ⟨Nat.le_refl _, by simp [Verification.chainWalk, walkChain]⟩
  · obtain ⟨r, hr, -, hinv⟩ := hfold
    refine ⟨r, ?_, by rw [hinv, hi1v]; congr 2; omega⟩
    have h4 : i1.val < 4 := by omega
    unfold wots.chain
    simp [hi1, chain_len, hr, massert, h4]
  · intro j acc hj ⟨hsj, hinv⟩
    have hlt : start.val + (j.val - start.val) < chainLength - 1 := by
      simp only [chainLength, winternitzBits]; omega
    have hjj : start.val + (j.val - start.val) = j.val := by omega
    obtain ⟨d, hd, hdv⟩ := chain_step_spec H pp e i j acc key ci
      ⟨start.val + (j.val - start.val), hlt⟩ he hi hjj.symm
    refine ⟨d, ?_, by omega, ?_⟩
    · simp [wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU818UsizeArrayU818.call_mut, hd]
    · rw [hdv, show j.val + 1 - start.val = (j.val - start.val) + 1 by omega, hinv]
      simp only [Verification.chainWalk, walkChain, dite_eq_left_of_eq_true (eq_true hlt)]
      rfl

/-- **`chain_ends`** walks each chain from its digit to its end. -/
theorem chain_ends_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize)
    (e : Std.U32) (x : Array Std.U8 72#usize) (values : Array (Array Std.U8 18#usize) 72#usize)
    (key : LeafIndex) (enc : Encoding) (he : e.val = key.val)
    (hx : ∀ i : ChainIndex, (x.val[i.val]!).val = (enc i).val) :
    ∃ ends, wots.chain_ends pp e x values = ok ends ∧
      ∀ n (hn : n < 72), toDigest ends.val[n]! = Id.run (Verification.recoverChain (inId π)
        (toDigest pp) key ⟨n, hn⟩ (enc ⟨n, hn⟩) (toDigest values.val[n]!)) := by
  have h72 : (72#usize).val = 72 := by decide
  obtain ⟨ends, hends, hendsv⟩ := from_fn_pred 72#usize
    wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818 (x, pp, e, values)
    (fun n r => ∀ hn : n < 72, toDigest r = Id.run (Verification.recoverChain (inId π)
      (toDigest pp) key ⟨n, hn⟩ (enc ⟨n, hn⟩) (toDigest values.val[n]!)))
    (by
      intro n hn0
      have hi72 : n.val < 72 := by omega
      have hstart := hx ⟨n.val, hi72⟩
      have he4 : (enc ⟨n.val, hi72⟩).val < 4 := (enc ⟨n.val, hi72⟩).isLt
      simp only at hstart
      have hc : wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
          (x, pp, e, values) n ⦃ r => r.2 = (x, pp, e, values) ∧
            ∀ hn : n.val < 72, toDigest r.1 = Id.run (Verification.recoverChain (inId π)
              (toDigest pp) key ⟨n.val, hn⟩ (enc ⟨n.val, hn⟩)
              (toDigest values.val[n.val]!)) ⦄ := by
        unfold wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
        simp only [chain_len, Aeneas.Std.bind_ok]
        step*
        · have h1 : start.val = i1.val := by
            rw [start_post, UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have h2 : i1.val = (enc ⟨n.val, hi72⟩).val := by
            rw [i1_post1, ← hstart, getElem!_pos x.val n.val i1_post]
          omega
        · have h1 : start.val = i1.val := by
            rw [start_post, UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have h2 : i1.val = (enc ⟨n.val, hi72⟩).val := by
            rw [i1_post1, ← hstart, getElem!_pos x.val n.val i1_post]
          obtain ⟨r, hr, hrv⟩ := chain_spec H pp e n start i4 a3 key ⟨n.val, hi72⟩ he
            rfl (by omega)
          rw [hr]
          simp only [Aeneas.Std.bind_ok]
          refine (WP.spec_ok _).2 ⟨rfl, fun hn => ?_⟩
          rw [hrv]
          unfold Verification.recoverChain
          rw [i4_post, i3_post, h1, h2, a3_post1, getElem!_pos values.val n.val a3_post]
          rfl
      obtain ⟨⟨r, c'⟩, hr, hc', hrv⟩ := WP.spec_imp_exists hc
      simp only at hc' hrv
      subst hc'
      exact ⟨r, hr, hrv⟩)
  exact ⟨ends, hends, fun n hn => hendsv n (by omega) hn⟩

end

/-! ## The codeword -/

/-- `LOW` is `0b0101…01`: the low bit of each of a lane's 32 digits. -/
theorem low_eq : ∃ L, wots.is_codeword.LOW = ok L ∧ L.val = lowBits 32 := by
  have h : wots.is_codeword.LOW ⦃ L => L.val = lowBits 32 ⦄ := by
    unfold wots.is_codeword.LOW
    step*
    rw [L_post]
    decide
  exact WP.spec_imp_exists h

/-- `is_codeword`'s closure: the sum of a lane's 32 base-4 digits. -/
@[step]
theorem digit_sum_spec (c : wots.is_codeword.closure) (x : Std.U64) :
    wots.is_codeword.closure.Insts.CoreOpsFunctionFnTupleU64U32.call c x
      ⦃ r => r.val = digits4 x.val 32 ⦄ := by
  obtain ⟨L, hL, hLv⟩ := low_eq
  obtain ⟨c1, hc1, hc1v⟩ := count_ones_eq (x &&& L)
  obtain ⟨c2, hc2, hc2v⟩ := count_ones_eq (x &&& ~~~ L)
  have hle1 := popcount_le (x &&& L).val 64
  have hle2 := popcount_le (x &&& ~~~ L).val 64
  have hlo : ∀ j < 2 * 32, L.val.testBit j = decide (j % 2 = 0) := by
    intro j hj
    rw [hLv, testBit_lowBits]
    apply decide_eq_decide.mpr
    omega
  have hhi : ∀ j < 2 * 32, (~~~ L).val.testBit j = decide (j % 2 = 1) := by
    intro j hj
    have hb : (~~~ L).val.testBit j = (~~~ L.bv).getLsbD j := rfl
    have hb' : L.bv.getLsbD j = L.val.testBit j := rfl
    rw [hb, BitVec.getLsbD_not, hb', hlo j hj]
    have : j < 64 := by omega
    by_cases h0 : j % 2 = 0
    · simp [h0, this]
    · have h1 : j % 2 = 1 := by omega
      simp [h1, this]
  have hsum : c1.val + 2 * c2.val = digits4 x.val 32 := by
    rw [hc1v, hc2v, UScalar.val_and, UScalar.val_and]
    exact popcount_digits x.val L.val (~~~ L).val 32 hlo hhi
  unfold wots.is_codeword.closure.Insts.CoreOpsFunctionFnTupleU64U32.call
  simp only [hL, lift, hc1, hc2, Aeneas.Std.bind_ok]
  step*

/-- **`is_codeword`**: the digits of the first two lanes and of the third's low two bytes sum to
147. -/
theorem is_codeword_eq (lanes : Array Std.U64 3#usize) :
    ∃ b, wots.is_codeword lanes = ok b ∧
      (b = true ↔ digits4 (lanes.val[0]!).val 32 + digits4 (lanes.val[1]!).val 32 +
        digits4 ((lanes.val[2]!).val % 2 ^ 16) 8 = 147) := by
  apply WP.spec_imp_exists
  unfold wots.is_codeword wots.VALUE_LANES hash.N
  step*
  · have := digits4_le a.val 32
    have := digits4_le b.val 32
    scalar_tac
  · have := digits4_le a.val 32
    have := digits4_le b.val 32
    have := digits4_le i5.val 32
    scalar_tac
  · have ht : (UScalar.cast UScalarTy.U32 internals.TARGET_SUM).val = 147 := by
      rw [UScalar.cast_val_eq]
      simp [internals.TARGET_SUM]
    have h5 : i5.val = c.val % 2 ^ 16 * 2 ^ (2 * 24) := by
      have hsz : U64.size = 2 ^ 16 * 2 ^ 48 := by simp [U64.size, U64.numBits]
      rw [i5_post, past_post, i1_post, i_post, Nat.shiftLeft_eq, hsz]
      exact Nat.mul_mod_mul_right (2 ^ 48) c.val (2 ^ 16)
    have hs := digits4_shift (c.val % 2 ^ 16) 24 8
    rw [decide_eq_true_iff, UScalar.eq_equiv, i8_post, ht, i7_post, i4_post, i2_post, i3_post,
      i6_post, h5, hs, a_post1, b_post1, c_post1, getElem!_pos lanes.val 0 a_post,
      getElem!_pos lanes.val 1 b_post, getElem!_pos lanes.val 2 c_post]

/-! ## The lanes of a digest -/

/-- The number a hash output's first 18 bytes spell: its truncation to a digest, as a number. -/
def digestNat (d : Array Std.U8 32#usize) : ℕ := leNat (bytes (d.val.take 18))

/-- A hash output's truncation, the statement's digest. -/
def digestOf (d : Array Std.U8 32#usize) : Digest := BitVec.ofNat 144 (digestNat d)

theorem digestNat_lt (d : Array Std.U8 32#usize) : digestNat d < 2 ^ 144 := by
  have h := leNat_lt (bytes (d.val.take 18))
  have hl : (bytes (d.val.take 18)).length = 18 := by simp [bytes]
  rw [hl] at h
  exact Nat.lt_of_lt_of_le h (by norm_num)

theorem digestOf_toNat (d : Array Std.U8 32#usize) : (digestOf d).toNat = digestNat d :=
  Nat.mod_eq_of_lt (digestNat_lt d)

/-- `value_lanes`' closure: lane `n` of the 24 bytes. -/
theorem value_lanes_closure (c : Array Std.U8 24#usize) (n : Std.Usize) (hn : n.val < 3) :
    ∃ r, wots.value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut c n =
        ok (r, c) ∧ r.val = leNat (bytes c.val) / 256 ^ (8 * n.val) % 256 ^ 8 := by
  have hmul : 8#usize * n ⦃ i => i.val = 8 * n.val ⦄ := by step*
  obtain ⟨i, hi, hiv⟩ := WP.spec_imp_exists hmul
  obtain ⟨s, hs, hsv⟩ := array_index_range_from c i (by simp; omega)
  have hlen : 8 ≤ s.val.length := by
    rw [hsv, List.length_drop, hiv]
    simp
    omega
  obtain ⟨a, ha, hav⟩ : ∃ a : Array Std.U8 8#usize,
      core.slice.Slice.first_chunk 8#usize s = ok (.Some a) ∧ a.val = s.val.take 8 := by
    simp [core.slice.Slice.first_chunk, hlen]
  refine ⟨Aeneas.Std.core.num.U64.from_le_bytes a, ?_, ?_⟩
  · simp [wots.value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut, hi, hs, ha,
      core.option.Option.unwrap, core.num.U64.from_le_bytes,
      rust_primitives.arithmetic.from_le_bytes_u64]
  · rw [u64_from_le_bytes_val, hav, hsv, hiv, bytes, List.map_take, List.map_drop, leNat_take,
      leNat_drop]
    rfl

/-- **`value_lanes`**: the three 64-bit lanes of a hash output's first 18 bytes. -/
theorem value_lanes_eq (d : Array Std.U8 32#usize) :
    ∃ lanes, wots.value_lanes d = ok lanes ∧
      ∀ n < 3, (lanes.val[n]!).val = digestNat d / 2 ^ (64 * n) % 2 ^ 64 := by
  obtain ⟨out, hout, houtv⟩ := array_repeat 24#usize core.U8.Insts.CoreCloneClone (fun _ => rfl)
    0#u8
  obtain ⟨s, back, hidx, hsv, hback⟩ := array_index_mut_range_to out 18#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := array_index_range_to d 18#usize (by decide)
  have hcopy := copy_from_slice_u8 s s1 (by
    show s.val.length = s1.val.length
    rw [hsv, hs1v, houtv]; simp)
  have hout1 : (back s1).val = d.val.take 18 ++ List.replicate 6 0#u8 := by
    rw [hback, houtv, hs1v]
    exact setSlice!_mid' [] (List.replicate 18 0#u8) (List.replicate 6 0#u8) (d.val.take 18) 0
      rfl (by simp)
  have hnat : leNat (bytes (back s1).val) = digestNat d := by
    rw [hout1, bytes_append, bytes_replicate_zero, leNat_append]
    simp [digestNat, leNat]
  obtain ⟨lanes, hl, hlv⟩ := from_fn_pred 3#usize
    wots.value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (back s1)
    (fun n r => r.val = digestNat d / 2 ^ (64 * n) % 2 ^ 64)
    (fun i hi => by
      obtain ⟨r, hr, hrv⟩ := value_lanes_closure (back s1) i hi
      refine ⟨r, hr, ?_⟩
      rw [hrv, hnat, show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc])
  refine ⟨lanes, ?_, hlv⟩
  unfold wots.value_lanes hash.N
  simp only [hout, hidx, hs1, Aeneas.Std.bind_ok]
  show (do
    let s2 ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s s1
    core.array.from_fn 3#usize wots.value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (back s2)) = ok lanes
  simp only [hcopy, hl, Aeneas.Std.bind_ok]

/-! ## The digits -/

/-- `digits`' closure: digit `n`, two bits of byte `n / 4`, the most significant first. -/
theorem digits_closure (d : Array Std.U8 32#usize) (n : Std.Usize) (hn : n.val < 72) :
    ∃ r, wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n = ok (r, d) ∧
      r.val = (d.val[n.val / 4]!).val / 2 ^ (6 - 2 * (n.val % 4)) % 4 := by
  have h : wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n
      ⦃ r => r.2 = d ∧ r.1.val = (d.val[n.val / 4]!).val / 2 ^ (6 - 2 * (n.val % 4)) % 4 ⦄ := by
    unfold wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    step*
    have h3 : i6.val = i5.val % 4 := by
      rw [i6_post, UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 2
    rw [h3, i5_post, Nat.shiftRight_eq_div_pow, i4_post, i3_post, i2_post, i1_post1,
      ← getElem!_pos d.val i.val i1_post, i_post]
  obtain ⟨⟨r, c⟩, hr, hc, hv⟩ := WP.spec_imp_exists h
  cases hc
  exact ⟨r, hr, hv⟩

/-- A digest's base-4 digit at the place of the statement's digit `i` is two bits of its byte
`i / 4`, the most significant first. -/
theorem digit_of_byte (d : Array Std.U8 32#usize) (i : ℕ) (hi : i < 72) :
    digestNat d / 2 ^ (2 * digitPlace i) % 4 =
      (d.val[i / 4]!).val / 2 ^ (6 - 2 * (i % 4)) % 4 := by
  have hl : (bytes (d.val.take 18)).length = 18 := by simp [bytes]
  have hb := leNat_byte (bytes (d.val.take 18)) (i / 4) (by omega)
  have hbyte : (bytes (d.val.take 18))[i / 4].toNat = (d.val[i / 4]!).val := by
    have hd : i / 4 < d.val.length := by simp; omega
    simp only [bytes, List.getElem_map, List.getElem_take, getElem!_pos d.val (i / 4) hd]
    rfl
  rw [hbyte] at hb
  have hexp : 2 * digitPlace i = 8 * (i / 4) + (6 - 2 * (i % 4)) := by
    simp only [digitPlace]; omega
  rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul, ← hb]
  show leNat (bytes (d.val.take 18)) / 256 ^ (i / 4) / _ % 4 = _
  generalize leNat (bytes (d.val.take 18)) / 256 ^ (i / 4) = X
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
    rw [h] <;> norm_num <;> omega

/-- **`digits`**: the 72 digits of a hash output's first 18 bytes, the statement's
`digestDigits` of its truncation. -/
theorem digits_eq (d : Array Std.U8 32#usize) :
    ∃ x, wots.digits d = ok x ∧
      ∀ i : ChainIndex, (x.val[i.val]!).val = (digestDigits (digestOf d) i).val := by
  obtain ⟨x, hx, hxv⟩ := from_fn_pred 72#usize
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 d
    (fun n r => r.val = (d.val[n / 4]!).val / 2 ^ (6 - 2 * (n % 4)) % 4)
    (fun i hi => digits_closure d i hi)
  refine ⟨x, hx, fun i => ?_⟩
  rw [hxv i.val i.isLt, digestDigits_val, digestOf_toNat, digit_of_byte d i.val i.isLt]

/-- **`codeword`** decodes as the statement's `Codeword.decode`: the same digits, or neither a
codeword. -/
theorem codeword_eq (d : Array Std.U8 32#usize) :
    ∃ o, wots.codeword d = ok o ∧
      (ofOption o).map (fun (x : Array Std.U8 72#usize) (i : ChainIndex) => (x.val[i.val]!).val) =
        (Codeword.decode (digestOf d)).map (fun e i => (e i).val) := by
  obtain ⟨lanes, hl, hlv⟩ := value_lanes_eq d
  obtain ⟨b, hb, hbv⟩ := is_codeword_eq lanes
  obtain ⟨x, hx, hdig⟩ := digits_eq d
  have hvalid : b = true ↔ Codeword.Valid (digestOf d) := by
    rw [hbv, hlv 0 (by decide), hlv 1 (by decide), hlv 2 (by decide), ← digits4_lanes,
      ← digestOf_toNat, ← digitSum_digestDigits]
    rfl
  have hrun : wots.codeword d = ok (if b then .Some x else .None) := by
    simp only [wots.codeword, hl, hb, core.bool.Bool.then,
      wots.codeword.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU872.call_once, hx,
      Aeneas.Std.bind_ok]
    cases b <;> rfl
  by_cases hv : Codeword.Valid (digestOf d)
  · have hdec : Codeword.decode (digestOf d) = some (digestDigits (digestOf d)) := by
      unfold Codeword.decode
      split
      · rfl
      · next h => exact absurd hv h
    refine ⟨.Some x, by rw [hrun, hvalid.mpr hv]; rfl, ?_⟩
    rw [hdec]
    exact congrArg some (funext hdig)
  · have hdec : Codeword.decode (digestOf d) = none := by
      unfold Codeword.decode
      split
      · next h => exact absurd h hv
      · rfl
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hvalid.mp rfl) hv
    refine ⟨.None, by rw [hrun, hbf]; rfl, ?_⟩
    rw [hdec]
    rfl

/-! ## The message digest -/

/-- `digest_input`'s loop: the parts left, written one after the other from `at`. -/
theorem digest_input_loop_eq (iter : core.array.iter.IntoIter (Slice Std.U8) 6#usize)
    (out : Array Std.U8 122#usize) («at» : Std.Usize)
    (hlen : «at».val + ((iter.val.map Slice.val).flatten).length = 122) :
    ∃ r, wots.digest_input_loop iter out «at» = ok r ∧
      r.val = out.val.take «at».val ++ (iter.val.map Slice.val).flatten := by
  unfold wots.digest_input_loop
  refine loop_induct
    (fun x : core.array.iter.IntoIter (Slice Std.U8) 6#usize × Array Std.U8 122#usize × Std.Usize ↦
      wots.digest_input_loop.body x.1 x.2.1 x.2.2)
    (fun x ↦ x.2.2.val + ((x.1.val.map Slice.val).flatten).length = 122 ∧
      x.2.1.val.take x.2.2.val ++ (x.1.val.map Slice.val).flatten =
        out.val.take «at».val ++ (iter.val.map Slice.val).flatten)
    (fun r ↦ r.val = out.val.take «at».val ++ (iter.val.map Slice.val).flatten)
    (fun x ↦ x.1.val.length) ?_ (iter, out, «at») ⟨hlen, rfl⟩
  rintro ⟨it, o, a⟩ ⟨hl, hinv⟩
  simp only at hl hinv ⊢
  have hol : o.val.length = 122 := by simp
  obtain hit | ⟨p, ps, hit⟩ : it.val = [] ∨ ∃ p ps, it.val = p :: ps := by
    cases it.val <;> simp
  · refine ⟨.done o, ?_, ?_⟩
    · simp [wots.digest_input_loop.body, into_iter_next_nil it hit]
    · rw [hit] at hl hinv
      simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero,
        List.append_nil] at hl hinv
      show o.val = _
      rw [← hinv, hl]
      exact (List.take_of_length_le (by omega)).symm
  · obtain ⟨it', hnext, hit'⟩ := into_iter_next_cons it p ps hit
    rw [hit] at hl hinv
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hl hinv
    have hadd : a + p.len ⦃ i => i.val = a.val + p.val.length ⦄ := by
      step*
    obtain ⟨a1, ha1, ha1v⟩ := WP.spec_imp_exists hadd
    obtain ⟨s, back, hidx, hsv, hback⟩ := array_index_mut_range o a a1 (by omega) (by simp; omega)
    have hcopy := copy_from_slice_u8 s p (by
      show s.val.length = p.val.length
      rw [hsv]; simp [List.slice]; omega)
    refine ⟨.cont (it', back p, a1), ?_, ⟨?_, ?_⟩, ?_⟩
    · simp [wots.digest_input_loop.body, hnext, core.slice.Slice.len,
        rust_primitives.slice.slice_length, ha1, hidx, hcopy]
    · rw [hit', ha1v]; omega
    · rw [hit', hback, ha1v, take_setSlice! o.val p.val a.val (by omega), ← hinv,
        List.append_assoc]
    · rw [hit', hit]; simp

/-- `FRAME`: FIPS 205's pure framing of the statement's context. -/
theorem frame_eq : ∃ a, wots.FRAME = ok a ∧
    bytes a.val = [0, UInt8.ofNat context.length] ++ context := by
  have hctx : bytes wots.CONTEXT.val = context := by
    unfold wots.CONTEXT
    rfl
  obtain ⟨a, ha, hav⟩ := frame_spec 28#usize wots.CONTEXT.to_slice (by simp) (by simp)
  refine ⟨a, ?_, ?_⟩
  · simpa [wots.FRAME, core.array.Array.as_slice, rust_primitives.slice.array_as_slice] using ha
  · rw [hav]
    simp [Array.to_slice, hctx, context]

/-- **`digest_input`** lays out the statement's `digestInput`, `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`. -/
theorem digest_input_eq (randomizer pp root : Array Std.U8 18#usize) (e : Std.U32)
    (message : Array Std.U8 36#usize) (key : LeafIndex) (he : e.val = key.val) :
    ∃ a, wots.digest_input randomizer pp root e message = ok a ∧
      bytes a.val = digestInput (toDigest randomizer) (toDigest pp) (toDigest root)
        (toMessage message) key := by
  obtain ⟨out, hout, houtv⟩ := array_repeat 122#usize core.U8.Insts.CoreCloneClone (fun _ => rfl)
    0#u8
  obtain ⟨f, hf, hfv⟩ := frame_eq
  have hfl : f.val.length = 28 := by simp
  obtain ⟨r, hr, hrv⟩ := digest_input_loop_eq
    (Array.make 6#usize [randomizer.to_slice, pp.to_slice, root.to_slice, f.to_slice,
      message.to_slice, (Aeneas.Std.core.num.U32.to_be_bytes e).to_slice] (by rfl)).to_slice
    out 0#usize (by simp [Array.to_slice])
  refine ⟨r, ?_, ?_⟩
  · simp only [wots.digest_input, hout, hf, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, u32_to_be_bytes,
      core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      rust_primitives.sequence.seq_from_array, Aeneas.Std.bind_ok]
    erw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact hr
  · rw [hrv]
    simp [Array.to_slice, bytes_append, hfv, bytes_u32_to_be_bytes, digestInput, framedMessage,
      littleEndianBytes_toDigest, toMessage_bytes, he]

section
variable {π : KeccakState → KeccakState}

/-- **`message_digest`**: all 32 bytes of the hash whose truncation is the statement's digest of a
message under a key, its root and a randomizer. -/
theorem message_digest_spec (H : HasherSpec π) (randomizer pp root : Array Std.U8 18#usize)
    (e : Std.U32) (message : Array Std.U8 36#usize) (key : LeafIndex) (he : e.val = key.val) :
    ∃ d, wots.message_digest randomizer pp root e message = ok d ∧
      digestOf d = Id.run (Verification.messageDigest (inId π) (toDigest pp) (toDigest root) key
        (toMessage message) (toDigest randomizer)) := by
  obtain ⟨a, ha, hav⟩ := digest_input_eq randomizer pp root e message key he
  obtain ⟨d, hd, hdv⟩ := H.hash a.to_slice
  refine ⟨d, ?_, ?_⟩
  · simp only [wots.message_digest, ha, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, Aeneas.Std.bind_ok, hd]
  · have hrun : Id.run (Verification.messageDigest (inId π) (toDigest pp) (toDigest root) key
        (toMessage message) (toDigest randomizer)) =
        truncateHash (Id.run (keccakHash (inId π) (digestInput (toDigest randomizer)
          (toDigest pp) (toDigest root) (toMessage message) key))) := rfl
    have hs : a.to_slice.val = a.val := by simp [Array.to_slice]
    rw [hrun, keccakHash_inId, truncateHash_leNat, ← hav, ← hs, ← hdv, digestOf, digestNat, bytes,
      List.map_take]
    rfl

/-! ## The one-time leaf -/

/-- `wots_pk`: the statement's leaf of a key's chain ends. -/
theorem wots_pk_spec (H : HasherSpec π) (pp : Array Std.U8 18#usize)
    (e : Std.U32) (ends : Array (Array Std.U8 18#usize) 72#usize) (key : LeafIndex)
    (he : e.val = key.val) :
    ∃ d, wots.wots_pk pp e ends = ok d ∧
      toDigest d = Id.run (Verification.leafHash (inId π) (toDigest pp) key
        (fun i => toDigest ends.val[i.val]!)) := by
  obtain ⟨a, ha, hav⟩ := adrs_eq keccak256.ADRS_WOTS_PK e 0#u32 0#u32
  have hp : (pure keccak256.ADRS_WOTS_PK : RustM Std.U8) = ok keccak256.ADRS_WOTS_PK := rfl
  obtain ⟨d, hd, hdv⟩ := th_digests_at H pp a (.leaf key) ends
    (by rw [hav, he]; simp [hashDomainAddress, keccak256.ADRS_WOTS_PK]) (by scalar_tac)
  refine ⟨d, ?_, ?_⟩
  · simp only [wots.wots_pk, wots.wots_pk_adrs, hp, Aeneas.Std.bind_ok, ha, hd]
  · have hof : List.ofFn (fun i : ChainIndex => toDigest ends.val[i.val]!) =
        ends.val.map toDigest := by
      have hlen : ends.val.length = 72 := by simp
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, hlen]; rfl
      · intro n h1 h2
        rw [List.getElem_ofFn, List.getElem_map, getElem!_pos ends.val n (by simpa using h2)]
    have hpay : bytes ((ends.val.map Array.val).flatten) = digestsPayload
        (fun i : ChainIndex => toDigest ends.val[i.val]!) := by
      rw [bytes_flatten, digestsPayload, hof]
      exact (flatMap_map' toDigest (littleEndianBytes 18) ends.val).symm
    rw [hdv, hpay]
    rfl

/-- The statement's `otsLeaf` where the digest is a codeword: the leaf of the chains' ends. -/
theorem otsLeaf_some (P : PublicParameter) (root : Digest) (key : LeafIndex) (m : Message)
    (r : Randomizer) (v : ChainIndex → Digest) (enc : Encoding)
    (h : Codeword.decode (Id.run (Verification.messageDigest (inId π) P root key m r)) =
      some enc) :
    Id.run (Verification.otsLeaf (inId π) P root key m r v) =
      some (Id.run (Verification.leafHash (inId π) P key
        (fun i => Id.run (Verification.recoverChain (inId π) P key i (enc i) (v i))))) := by
  simp only [Verification.otsLeaf, Id.run_bind]
  rw [h]
  simp only [Id.run_bind, Id.run_pure, sequenceFin_id]

/-- The statement's `otsLeaf` where the digest is not a codeword: nothing. -/
theorem otsLeaf_none (P : PublicParameter) (root : Digest) (key : LeafIndex) (m : Message)
    (r : Randomizer) (v : ChainIndex → Digest)
    (h : Codeword.decode (Id.run (Verification.messageDigest (inId π) P root key m r)) = none) :
    Id.run (Verification.otsLeaf (inId π) P root key m r v) = none := by
  simp only [Verification.otsLeaf, Id.run_bind]
  rw [h]
  rfl

/-- **`wots_leaf`** recovers the statement's one-time leaf, or like it finds no codeword. -/
theorem wots_leaf_spec (H : HasherSpec π) (pp root : Array Std.U8 18#usize)
    (e : Std.U32) (message : Array Std.U8 36#usize) (randomizer : Array Std.U8 18#usize)
    (values : Array (Array Std.U8 18#usize) 72#usize) (key : LeafIndex)
    (he : e.val = key.val) :
    ∃ o, wots.wots_leaf pp root e message randomizer values = ok o ∧
      (ofOption o).map toDigest =
        Id.run (Verification.otsLeaf (inId π) (toDigest pp) (toDigest root) key
          (toMessage message) (toDigest randomizer) (fun i ↦ toDigest values.val[i.val]!)) := by
  obtain ⟨dg, hdg, hdgv⟩ := message_digest_spec H randomizer pp root e message key he
  obtain ⟨o, ho, hov⟩ := codeword_eq dg
  rw [hdgv] at hov
  match o, ho, hov with
  | .None, ho, hov =>
    refine ⟨.None, ?_, ?_⟩
    · simp [wots.wots_leaf, hdg, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · have hnone : Codeword.decode (Id.run (Verification.messageDigest (inId π) (toDigest pp)
          (toDigest root) key (toMessage message) (toDigest randomizer))) = none := by
        simpa [ofOption] using hov.symm
      rw [otsLeaf_none _ _ _ _ _ _ hnone]
      rfl
  | .Some x, ho, hov =>
    obtain ⟨enc, henc, hev⟩ : ∃ enc, Codeword.decode (Id.run (Verification.messageDigest (inId π)
        (toDigest pp) (toDigest root) key (toMessage message) (toDigest randomizer))) = some enc ∧
        ∀ i : ChainIndex, (x.val[i.val]!).val = (enc i).val := by
      cases hd : Codeword.decode (Id.run (Verification.messageDigest (inId π)
          (toDigest pp) (toDigest root) key (toMessage message) (toDigest randomizer))) with
      | none => rw [hd] at hov; simp [ofOption] at hov
      | some enc =>
        rw [hd] at hov
        simp only [ofOption, Option.map_some, Option.some.injEq] at hov
        exact ⟨enc, rfl, fun i => congrFun hov i⟩
    obtain ⟨ends, hends, hendsv⟩ := chain_ends_spec H pp e x values key enc he hev
    obtain ⟨d, hd, hdv⟩ := wots_pk_spec H pp e ends key he
    refine ⟨.Some d, ?_, ?_⟩
    · simp [wots.wots_leaf, hdg, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hends, hd]
    · rw [otsLeaf_some _ _ _ _ _ _ enc henc]
      simp only [ofOption, Option.map_some]
      refine congrArg some ?_
      rw [hdv]
      exact congrArg (fun f => Id.run (Verification.leafHash (inId π) (toDigest pp) key f))
        (funext fun i => hendsv i.val i.isLt)

end

end LeanXmssProofs
