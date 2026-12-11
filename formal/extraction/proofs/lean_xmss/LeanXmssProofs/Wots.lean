import LeanXmssProofs.Hash
import LeanXmssProofs.Popcount

/-!
# `wots.rs`: a chain, the codeword, and the one-time leaf

`chain`, `chain_ends`, `is_codeword`, `codeword`, `message_digest` and `wots_leaf` (with
`chain_input`, `wots_leaf_hash`, `digits`, and `tweak` and `Tweak::step` of `hash.rs`), as
extracted, compute the statement's `Verification.chainWalk`, `recoverChain`, `Codeword.decode`,
`messageDigest` and `otsLeaf`.

`chain` is a `fold` over a range and `chain_ends` and `digits` are `from_fn`s of closures: they
are proved as extracted. `is_codeword` sums the digits with two population counts, whose library
model is a loop over the 128 bits (`Popcount.lean`).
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

/-- `V` is 64. -/
theorem v_eq : internals.V = ok 64#usize := by
  have h : internals.V ⦃ r => r = 64#usize ⦄ := by
    unfold internals.V hash.N internals.W
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-! ## Addresses -/

/-- `tweak`: an address of a type below 32 with `hi` below `2^24`, at step 0. -/
theorem tweak_eq (t : Std.U8) (hi lo : Std.U32) (ht : t.val < 32) (hh : hi.val < 2 ^ 24) :
    hash.tweak t hi lo = ok { t, step := 0#u8, hi, lo } := by
  have h : hash.tweak t hi lo ⦃ r => r = { t, step := 0#u8, hi, lo } ⦄ := by
    unfold hash.tweak
    step*
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- `Tweak::step`: the same address at a step below 8. -/
theorem tweak_step_eq (tw : hash.Tweak) (s : Std.Usize) (hs : s.val < 8) :
    ∃ tw', hash.Tweak.impl.step tw s = ok tw' ∧ tw'.t = tw.t ∧ tw'.hi = tw.hi ∧ tw'.lo = tw.lo ∧
      tw'.step.val = s.val := by
  have h : hash.Tweak.impl.step tw s ⦃ tw' => tw'.t = tw.t ∧ tw'.hi = tw.hi ∧ tw'.lo = tw.lo ∧
      tw'.step.val = s.val ⦄ := by
    unfold hash.Tweak.impl.step
    step*
  exact WP.spec_imp_exists h

/-- The fields of an address built by `tweak`, then `step`. -/
theorem toFields_eq (tw : hash.Tweak) (t s hi lo : ℕ) (ht : tw.t.val = t) (hs : tw.step.val = s)
    (hh : tw.hi.val = hi) (hl : tw.lo.val = lo) : toFields tw = tweakFields t s hi lo := by
  rw [toFields, ht, hs, hh, hl]

/-! ## A chain -/

/-- `chain_input`: the address of a chain step and its payload, the value then the chain. -/
theorem chain_input_eq (e : Std.U32) (i frm : Std.Usize)
    (value : Array Std.U8 16#usize) (hf : frm.val < 8) :
    ∃ tw p, wots.chain_input e i frm value = ok (tw, p) ∧ tw.t.val = 1 ∧
      toFields tw = tweakFields 1 frm.val 0 e.val ∧
      ∃ a : Array Std.U8 16#usize, p.val = [value, a] ∧
        bytes a.val = littleEndianBytes 16 (BitVec.ofNat 128 i.val) := by
  have htw := tweak_eq hash.TWEAK_CHAIN 0#u32 e (by simp [hash.TWEAK_CHAIN]) (by decide)
  obtain ⟨tw, htw', ht, hh, hlo, hst⟩ :=
    tweak_step_eq { t := hash.TWEAK_CHAIN, step := 0#u8, hi := 0#u32, lo := e } frm hf
  obtain ⟨a, ha, hab⟩ := u128_to_le_bytes (UScalar.cast .U128 i)
  refine ⟨tw, Array.make 2#usize [value, a] (by rfl), ?_, by rw [ht]; simp [hash.TWEAK_CHAIN], ?_, a, rfl, ?_⟩
  · simp [wots.chain_input, htw, htw', lift, ha]
  · exact toFields_eq tw _ _ _ _ (by rw [ht]; simp [hash.TWEAK_CHAIN]) hst (by rw [hh]; rfl)
      (by rw [hlo])
  · rw [hab]
    congr 2
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.hBounds (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]))

section
variable {π : KeccakState → KeccakState}

/-- **`chain`** walks the statement's chain. -/
theorem chain_spec (H : HasherSpec π) (pp : Array Std.U8 16#usize)
    (e : Std.U32) (i start steps : Std.Usize) (v : Array Std.U8 16#usize)
    (key : LeafIndex) (ci : ChainIndex) (he : e.val = key.val)
    (hi : i.val = ci.val) (hss : start.val + steps.val ≤ 3) :
    ∃ r, wots.chain pp e i start steps v = ok r ∧
      toDigest r = Id.run (Verification.chainWalk (inId π) (toDigest pp) key ci start.val
        steps.val (toDigest v)) := by
  have hsum : start + steps ⦃ r => r.val = start.val + steps.val ⦄ := by step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists hsum
  have hfold := range_fold
    wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU816UsizeArrayU816 (e, i, pp) i1
    (fun j (acc : Array Std.U8 16#usize) => start.val ≤ j ∧
      toDigest acc = Id.run (Verification.chainWalk (inId π)
        (toDigest pp) key ci start.val (j - start.val) (toDigest v)))
    ?_ start v (by omega) ⟨Nat.le_refl _, by simp [Verification.chainWalk, walkChain]⟩
  · obtain ⟨r, hr, -, hinv⟩ := hfold
    refine ⟨r, ?_, by rw [hinv, hi1v]; congr 2; omega⟩
    have h4 : i1.val < 4 := by omega
    unfold wots.chain
    simp [hi1, chain_len, hr, massert, h4]
  · intro j acc hj ⟨hsj, hinv⟩
    obtain ⟨tw, p, hin, ht, hF, a, hp, ha⟩ := chain_input_eq e i j acc (by omega)
    obtain ⟨d, hd, hdig⟩ := th_digests_spec H pp tw p.to_slice (by omega)
      (by simp [Slice.length]; scalar_tac)
    have hlt : start.val + (j.val - start.val) < chainLength - 1 := by
      simp only [chainLength, winternitzBits]; omega
    refine ⟨d, ?_, by omega, ?_⟩
    · simp [wots.chain.closure.Insts.CoreOpsFunctionFnMutPairArrayU816UsizeArrayU816.call_mut,
        hin, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hd]
    · have hprev : Id.run (Verification.chainWalk (inId π) (toDigest pp) key ci
          start.val (j.val - start.val + 1) (toDigest v)) =
          Id.run (Verification.tweakableHash (inId π) (toDigest pp)
            (.chain key ⟨start.val + (j.val - start.val), hlt⟩)
            (Verification.chainPayload ci (toDigest acc))) := by
        rw [hinv]
        simp only [Verification.chainWalk, walkChain, dite_eq_left_of_eq_true (eq_true hlt)]
        rfl
      rw [hdig, show j.val + 1 - start.val = (j.val - start.val) + 1 by omega, hprev, hF]
      have hjj : start.val + (j.val - start.val) = j.val := by omega
      have hpay : bytes ((p.to_slice.val.map Array.val).flatten) =
          Verification.chainPayload ci (toDigest acc) := by
        simp [Array.to_slice, hp, Verification.chainPayload, littleEndianBytes_toDigest, ha, hi]
      rw [hpay]
      simp only [Verification.tweakableHash, hashDomainFields, hjj, he]

/-- **`chain_ends`** walks each chain from its digit to its end. -/
theorem chain_ends_spec (H : HasherSpec π) (pp : Array Std.U8 16#usize)
    (e : Std.U32) (x : Array Std.U8 64#usize) (values : Array (Array Std.U8 16#usize) 64#usize)
    (key : LeafIndex) (enc : Encoding) (he : e.val = key.val)
    (hx : ∀ i : ChainIndex, (x.val[i.val]!).val = (enc i).val) :
    ∃ ends, wots.chain_ends pp e x values = ok ends ∧
      ∀ n (hn : n < 64), toDigest ends.val[n]! = Id.run (Verification.recoverChain (inId π)
        (toDigest pp) key ⟨n, hn⟩ (enc ⟨n, hn⟩) (toDigest values.val[n]!)) := by
  have h64 : (64#usize).val = 64 := by decide
  obtain ⟨ends, hends, hendsv⟩ := from_fn_pred 64#usize
    wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816 (x, pp, e, values)
    (fun n r => ∀ hn : n < 64, toDigest r = Id.run (Verification.recoverChain (inId π)
      (toDigest pp) key ⟨n, hn⟩ (enc ⟨n, hn⟩) (toDigest values.val[n]!)))
    (by
      intro n hn0
      have hi64 : n.val < 64 := by omega
      have hstart := hx ⟨n.val, hi64⟩
      have he4 : (enc ⟨n.val, hi64⟩).val < 4 := (enc ⟨n.val, hi64⟩).isLt
      simp only at hstart
      have hc : wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
          (x, pp, e, values) n ⦃ r => r.2 = (x, pp, e, values) ∧
            ∀ hn : n.val < 64, toDigest r.1 = Id.run (Verification.recoverChain (inId π)
              (toDigest pp) key ⟨n.val, hn⟩ (enc ⟨n.val, hn⟩)
              (toDigest values.val[n.val]!)) ⦄ := by
        unfold wots.chain_ends.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU816.call_mut
        simp only [chain_len, Aeneas.Std.bind_ok]
        step*
        · have h1 : start.val = i1.val := by
            rw [start_post, UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have h2 : i1.val = (enc ⟨n.val, hi64⟩).val := by
            rw [i1_post1, ← hstart, getElem!_pos x.val n.val i1_post]
          omega
        · have h1 : start.val = i1.val := by
            rw [start_post, UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have h2 : i1.val = (enc ⟨n.val, hi64⟩).val := by
            rw [i1_post1, ← hstart, getElem!_pos x.val n.val i1_post]
          obtain ⟨r, hr, hrv⟩ := chain_spec H pp e n start i4 a3 key ⟨n.val, hi64⟩ he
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

/-- `LOW` is `0b0101…01`: the low bit of each of the 64 digits. -/
theorem low_eq : ∃ L, wots.is_codeword.LOW = ok L ∧ L.val = lowBits 64 := by
  have h : wots.is_codeword.LOW ⦃ L => L.val = lowBits 64 ⦄ := by
    unfold wots.is_codeword.LOW
    step*
    rw [L_post]
    decide
  exact WP.spec_imp_exists h

/-- **`is_codeword`**: the 64 digits sum to 133. -/
theorem is_codeword_eq (d : Std.U128) :
    ∃ b, wots.is_codeword d = ok b ∧
      (b = true ↔ ∑ i ∈ Finset.range 64, d.val / 2 ^ (2 * i) % 4 = 133) := by
  obtain ⟨L, hL, hLv⟩ := low_eq
  obtain ⟨c1, hc1, hc1v⟩ := count_ones_eq (d &&& L)
  obtain ⟨c2, hc2, hc2v⟩ := count_ones_eq (d &&& ~~~ L)
  have hle1 := popcount_le (d &&& L).val 128
  have hle2 := popcount_le (d &&& ~~~ L).val 128
  have hlo : ∀ j < 2 * 64, L.val.testBit j = decide (j % 2 = 0) := by
    intro j hj
    rw [hLv, testBit_lowBits]
    apply decide_eq_decide.mpr
    omega
  have hhi : ∀ j < 2 * 64, (~~~ L).val.testBit j = decide (j % 2 = 1) := by
    intro j hj
    have hb : (~~~ L).val.testBit j = (~~~ L.bv).getLsbD j := rfl
    have hb' : L.bv.getLsbD j = L.val.testBit j := rfl
    rw [hb, BitVec.getLsbD_not, hb', hlo j hj]
    have : j < 128 := by omega
    by_cases h0 : j % 2 = 0
    · simp [h0, this]
    · have h1 : j % 2 = 1 := by omega
      simp [h1, this]
  have hsum : c1.val + 2 * c2.val = ∑ i ∈ Finset.range 64, d.val / 2 ^ (2 * i) % 4 := by
    rw [hc1v, hc2v, UScalar.val_and, UScalar.val_and]
    exact popcount_digits d.val L.val (~~~ L).val 64 hlo hhi
  have h : wots.is_codeword d ⦃ r => r = true ↔
      ∑ i ∈ Finset.range 64, d.val / 2 ^ (2 * i) % 4 = 133 ⦄ := by
    unfold wots.is_codeword
    simp only [hL, lift, hc1, hc2, Aeneas.Std.bind_ok]
    step*
    have ht : (UScalar.cast UScalarTy.U32 internals.TARGET_SUM).val = 133 := by
      rw [UScalar.cast_val_eq]
      simp [internals.TARGET_SUM]
    rw [decide_eq_true_iff, UScalar.eq_equiv, ht, i7_post, i6_post, hsum]
  exact WP.spec_imp_exists h

/-- `u128::from_le_bytes` of a digest: the number its bytes spell, the statement's digest. -/
theorem from_le_bytes_val (a : Array Std.U8 16#usize) :
    (Aeneas.Std.core.num.U128.from_le_bytes a).val = (toDigest a).toNat := by
  have h : ∀ l : List Std.U8, (l.map U8.bv).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      leNat (bytes l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, bytes, leNat_cons]; rfl
  rw [toDigest_toNat]
  simp only [Aeneas.Std.core.num.U128.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat, h]

/-- The digit `digits` reads at `n` from the number `d`, as a byte. -/
def digitU8 (d : Std.U128) (n : ℕ) : Std.U8 := ⟨BitVec.ofNat 8 (d.val >>> (2 * n) % 4)⟩

theorem digitU8_val (d : Std.U128) (n : ℕ) : (digitU8 d n).val = d.val >>> (2 * n) % 4 := by
  simp only [digitU8, UScalar.val]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- `digits`' closure: digit `n`, and itself. -/
theorem digits_closure (d : Std.U128) (n : Std.Usize) (hn : n.val < 64) :
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n =
      ok (digitU8 d n.val, d) := by
  have h : wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut d n
      ⦃ r => r = (digitU8 d n.val, d) ⦄ := by
    unfold wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    simp only [internals.W, chain_len, Aeneas.Std.bind_ok]
    step*
    have h3 : i3.val = 4 := by rw [i3_post, UScalar.cast_val_eq]; rfl
    have h4 : i4.val = 2 ^ 2 - 1 := by rw [i4_post, h3]; rfl
    have hv : i6.val = (digitU8 d n.val).val := by
      rw [digitU8_val, i6_post, UScalar.cast_val_eq, i5_post, UScalar.val_and, h4,
        Nat.and_two_pow_sub_one_eq_mod, i1_post, i_post]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    exact (UScalar.eq_equiv _ _).2 hv
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists h
  exact hr

/-- The digit `digits` reads is the statement's digit of the digest. -/
theorem digitU8_digestDigits (a : Array Std.U8 16#usize) (i : ChainIndex) :
    (digitU8 (Aeneas.Std.core.num.U128.from_le_bytes a) i.val).val =
      (digestDigits (toDigest a) i).val := by
  rw [digitU8_val, from_le_bytes_val]
  simp [digestDigits, winternitzBits]

/-- **`digits`**: the 64 digits of a digest, the statement's `digestDigits`. -/
theorem digits_eq (a : Array Std.U8 16#usize) :
    ∃ x, wots.digits a = ok x ∧
      ∀ i : ChainIndex, (x.val[i.val]!).val = (digestDigits (toDigest a) i).val := by
  have h64 : (64#usize).val = 64 := by decide
  obtain ⟨x, hx, hxv⟩ := from_fn_eq 64#usize
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8
    (Aeneas.Std.core.num.U128.from_le_bytes a)
    (digitU8 (Aeneas.Std.core.num.U128.from_le_bytes a))
    (fun i hi => digits_closure _ i (by omega))
  refine ⟨x, ?_, fun i => ?_⟩
  · simp only [wots.digits, core.num.U128.from_le_bytes,
      rust_primitives.arithmetic.from_le_bytes_u128, hx, Aeneas.Std.bind_ok]
  · have hxn : x.val[i.val]! = digitU8 (Aeneas.Std.core.num.U128.from_le_bytes a) i.val := by
      have hi : i.val < 64 := i.isLt
      rw [hxv, h64]
      simp [hi]
    rw [hxn]
    exact digitU8_digestDigits a i

/-- **`codeword`** decodes as the statement's `Codeword.decode`: the same digits, or neither a
codeword. -/
theorem codeword_eq (a : Array Std.U8 16#usize) :
    ∃ o, wots.codeword a = ok o ∧
      (ofOption o).map (fun (x : Array Std.U8 64#usize) (i : ChainIndex) => (x.val[i.val]!).val) =
        (Codeword.decode (toDigest a)).map (fun e i => (e i).val) := by
  have hdv := from_le_bytes_val a
  obtain ⟨x, hx, hdig⟩ := digits_eq a
  have hvalid : (∑ i ∈ Finset.range 64,
      (Aeneas.Std.core.num.U128.from_le_bytes a).val / 2 ^ (2 * i) % 4 = 133) ↔
      Codeword.Valid (toDigest a) := by
    have hs : digitSum (digestDigits (toDigest a) : Encoding) =
        ∑ i ∈ Finset.range 64, (toDigest a).toNat / 2 ^ (2 * i) % 4 := by
      rw [← sum_ofFn_range 64 (fun i => (toDigest a).toNat / 2 ^ (2 * i) % 4), digitSum]
      refine congrArg (fun f : Fin 64 → ℕ => (List.ofFn f).sum) (funext fun i => ?_)
      simp [digestDigits, winternitzBits, Nat.shiftRight_eq_div_pow]
    rw [hdv]
    show _ ↔ digitSum (digestDigits (toDigest a) : Encoding) = targetSum
    rw [hs]
    rfl
  obtain ⟨b, hb, hbv⟩ := is_codeword_eq (Aeneas.Std.core.num.U128.from_le_bytes a)
  have hrun : wots.codeword a = ok (if b then .Some x else .None) := by
    simp only [wots.codeword, core.num.U128.from_le_bytes,
      rust_primitives.arithmetic.from_le_bytes_u128, hb, core.bool.Bool.then,
      wots.codeword.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU864.call_once, hx,
      Aeneas.Std.bind_ok]
    cases b <;> rfl
  by_cases hv : Codeword.Valid (toDigest a)
  · have hdec : Codeword.decode (toDigest a) = some (digestDigits (toDigest a)) := by
      unfold Codeword.decode
      split
      · rfl
      · next h => exact absurd hv h
    have hbt : b = true := hbv.mpr (hvalid.mpr hv)
    refine ⟨.Some x, by rw [hrun, hbt]; rfl, ?_⟩
    rw [hdec]
    exact congrArg some (funext hdig)
  · have hdec : Codeword.decode (toDigest a) = none := by
      unfold Codeword.decode
      split
      · next h => exact absurd h hv
      · rfl
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hvalid.mp (hbv.mp rfl)) hv
    refine ⟨.None, by rw [hrun, hbf]; rfl, ?_⟩
    rw [hdec]
    rfl

/-! ## The one-time leaf -/

section
variable {π : KeccakState → KeccakState}

/-- **`message_digest`**: the statement's digest of a message under a key and a randomizer. -/
theorem message_digest_spec (H : HasherSpec π) (pp : Array Std.U8 16#usize)
    (e : Std.U32) (randomizer : Array Std.U8 16#usize) (message : Array Std.U8 32#usize)
    (key : LeafIndex) (he : e.val = key.val) :
    ∃ d, wots.message_digest pp e randomizer message = ok d ∧
      toDigest d = Id.run (Verification.messageDigest (inId π) (toDigest pp) key
        (toMessage message) (toDigest randomizer)) := by
  have htw := tweak_eq hash.TWEAK_MSG 0#u32 e (by simp [hash.TWEAK_MSG]) (by decide)
  obtain ⟨h, hh, habs⟩ := hasher_absorbed H pp
    { t := hash.TWEAK_MSG, step := 0#u8, hi := 0#u32, lo := e } (by simp [hash.TWEAK_MSG])
  obtain ⟨h1, b1, hu1, habs1, -⟩ := H.update h _ message.to_slice habs
  obtain ⟨h2, b2, hu2, habs2, -⟩ := H.update h1 _ randomizer.to_slice habs1
  obtain ⟨d, hf, hd⟩ := H.finalize h2 _ habs2
  obtain ⟨r, hr, hrv⟩ := truncate_eq d
  refine ⟨r, ?_, ?_⟩
  · simp [wots.message_digest, htw, hh, hu1, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, hu2, hf, hr]
  · rw [toDigest_th pp _ (bytes message.val ++ bytes randomizer.val) d r
      (by simpa [Array.to_slice, List.append_assoc] using hd) hrv]
    simp only [Verification.messageDigest, Verification.tweakableHash, hashDomainFields,
      littleEndianBytes_toDigest, toMessage_bytes]
    congr 2
    exact toFields_eq _ _ _ _ _ (by simp [hash.TWEAK_MSG]) rfl rfl (by rw [he])

/-- `wots_leaf_hash`: the statement's leaf of a key's chain ends. -/
theorem wots_leaf_hash_spec (H : HasherSpec π) (pp : Array Std.U8 16#usize)
    (e : Std.U32) (ends : Array (Array Std.U8 16#usize) 64#usize) (key : LeafIndex)
    (he : e.val = key.val) :
    ∃ d, wots.wots_leaf_hash pp e ends = ok d ∧
      toDigest d = Id.run (Verification.leafHash (inId π) (toDigest pp) key
        (fun i => toDigest ends.val[i.val]!)) := by
  have htw := tweak_eq hash.TWEAK_LEAF 0#u32 e (by simp [hash.TWEAK_LEAF]) (by decide)
  obtain ⟨d, hd, hdv⟩ := th_digests_spec H pp
    { t := hash.TWEAK_LEAF, step := 0#u8, hi := 0#u32, lo := e }
    ends.to_slice (by simp [hash.TWEAK_LEAF]) (by simp [Slice.length]; scalar_tac)
  refine ⟨d, ?_, ?_⟩
  · simp [wots.wots_leaf_hash, wots.leaf_tweak, htw, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, hd]
  · have hof : List.ofFn (fun i : ChainIndex => toDigest ends.val[i.val]!) =
        ends.val.map toDigest := by
      have hlen : ends.val.length = 64 := by simp
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, hlen]; rfl
      · intro n h1 h2
        rw [List.getElem_ofFn, List.getElem_map, getElem!_pos ends.val n (by simpa using h2)]
    have hpay : bytes ((ends.to_slice.val.map Array.val).flatten) = digestsPayload
        (fun i : ChainIndex => toDigest ends.val[i.val]!) := by
      have hs : ends.to_slice.val = ends.val := by simp [Array.to_slice]
      rw [bytes_flatten, digestsPayload, hof, hs]
      exact (flatMap_map' toDigest (littleEndianBytes 16) ends.val).symm
    rw [hdv, hpay]
    simp only [Verification.leafHash, Verification.tweakableHash, hashDomainFields]
    congr 2
    exact toFields_eq _ _ _ _ _ (by simp [hash.TWEAK_LEAF]) rfl rfl (by rw [he])

/-- The statement's `otsLeaf` where the digest is a codeword: the leaf of the chains' ends. -/
theorem otsLeaf_some (P : PublicParameter) (key : LeafIndex) (m : Message)
    (r : Randomizer) (v : ChainIndex → Digest) (enc : Encoding)
    (h : Codeword.decode (Id.run (Verification.messageDigest (inId π) P key m r)) = some enc) :
    Id.run (Verification.otsLeaf (inId π) P key m r v) =
      some (Id.run (Verification.leafHash (inId π) P key
        (fun i => Id.run (Verification.recoverChain (inId π) P key i (enc i) (v i))))) := by
  simp only [Verification.otsLeaf, Id.run_bind]
  rw [h]
  simp only [Id.run_bind, Id.run_pure, sequenceFin_id]

/-- The statement's `otsLeaf` where the digest is not a codeword: nothing. -/
theorem otsLeaf_none (P : PublicParameter) (key : LeafIndex) (m : Message)
    (r : Randomizer) (v : ChainIndex → Digest)
    (h : Codeword.decode (Id.run (Verification.messageDigest (inId π) P key m r)) = none) :
    Id.run (Verification.otsLeaf (inId π) P key m r v) = none := by
  simp only [Verification.otsLeaf, Id.run_bind]
  rw [h]
  rfl

/-- **`wots_leaf`** recovers the statement's one-time leaf, or like it finds no codeword. -/
theorem wots_leaf_spec (H : HasherSpec π) (pp : Array Std.U8 16#usize)
    (e : Std.U32) (message : Array Std.U8 32#usize) (randomizer : Array Std.U8 16#usize)
    (values : Array (Array Std.U8 16#usize) 64#usize) (key : LeafIndex)
    (he : e.val = key.val) :
    ∃ o, wots.wots_leaf pp e message randomizer values = ok o ∧
      (ofOption o).map toDigest =
        Id.run (Verification.otsLeaf (inId π) (toDigest pp) key (toMessage message)
          (toDigest randomizer) (fun i ↦ toDigest values.val[i.val]!)) := by
  obtain ⟨dg, hdg, hdgv⟩ := message_digest_spec H pp e randomizer message key he
  obtain ⟨o, ho, hov⟩ := codeword_eq dg
  rw [hdgv] at hov
  match o, ho, hov with
  | .None, ho, hov =>
    refine ⟨.None, ?_, ?_⟩
    · simp [wots.wots_leaf, hdg, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · have hnone : Codeword.decode (Id.run (Verification.messageDigest (inId π) (toDigest pp) key
          (toMessage message) (toDigest randomizer))) = none := by
        simpa [ofOption] using hov.symm
      rw [otsLeaf_none _ _ _ _ _ hnone]
      rfl
  | .Some x, ho, hov =>
    obtain ⟨enc, henc, hev⟩ : ∃ enc, Codeword.decode (Id.run (Verification.messageDigest (inId π)
        (toDigest pp) key (toMessage message) (toDigest randomizer))) = some enc ∧
        ∀ i : ChainIndex, (x.val[i.val]!).val = (enc i).val := by
      cases hd : Codeword.decode (Id.run (Verification.messageDigest (inId π)
          (toDigest pp) key (toMessage message) (toDigest randomizer))) with
      | none => rw [hd] at hov; simp [ofOption] at hov
      | some enc =>
        rw [hd] at hov
        simp only [ofOption, Option.map_some, Option.some.injEq] at hov
        exact ⟨enc, rfl, fun i => congrFun hov i⟩
    obtain ⟨ends, hends, hendsv⟩ := chain_ends_spec H pp e x values key enc he hev
    obtain ⟨d, hd, hdv⟩ := wots_leaf_hash_spec H pp e ends key he
    refine ⟨.Some d, ?_, ?_⟩
    · simp [wots.wots_leaf, hdg, ho, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hends, hd]
    · rw [otsLeaf_some _ _ _ _ _ enc henc]
      simp only [ofOption, Option.map_some]
      refine congrArg some ?_
      rw [hdv]
      exact congrArg (fun f => Id.run (Verification.leafHash (inId π) (toDigest pp) key f))
        (funext fun i => hendsv i.val i.isLt)

end

end LeanXmssProofs
