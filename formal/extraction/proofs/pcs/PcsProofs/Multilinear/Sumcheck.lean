import PcsProofs.Multilinear.Fold
import PcsProofs.Transcript

/-!
# `multilinear::product_sumcheck`, at width one and scale one

A round adds, over the pairs of entries, the products at zero and at infinity, sends the two
(`add_round_poly` leaves the linear coefficient out), samples the challenge and folds both
tables at it. That is the script's `prodRound` on the wire and `prodFold`
(`formal/Statement/Prover/Mle.lean`), against a round of the program's plain sumcheck of degree
two: `sumcheck_rounds` is the loop, by induction on the rounds left.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open Keccak256Proofs.Hasher (loop_induct)
open stable_primitives

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The statement's round -/

/-- A sum of polynomials of three coefficients, coefficient by coefficient. -/
theorem sumCoeffs_three (n : ℕ) (c0 c1 c2 : ℕ → E) :
    sumCoeffs 3 n (fun u ↦ [c0 u, c1 u, c2 u]) =
      [∑ u ∈ Finset.range n, c0 u, ∑ u ∈ Finset.range n, c1 u, ∑ u ∈ Finset.range n, c2 u] := by
  unfold sumCoeffs
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    rfl

/-- **What a round of the script sends**: the round polynomial's constant and leading
coefficients, the sums over the pairs of the products at zero and at infinity. -/
theorem wire_prodRound (w p : Array E) :
    wire none (prodRound (w, p)) =
      [∑ u ∈ Finset.range (w.size / 2), w.getD (2 * u) 0 * p.getD (2 * u) 0,
        ∑ u ∈ Finset.range (w.size / 2),
          (w.getD (2 * u) 0 + w.getD (2 * u + 1) 0) *
            (p.getD (2 * u) 0 + p.getD (2 * u + 1) 0)] := by
  unfold prodRound
  rw [sumCoeffs_three]
  rfl

variable {α β : Type}

/-- **A round of the program's plain sumcheck of degree two**: two scalars read, the challenge
sampled, the rest from the round polynomial's value there. -/
theorem sumcheck_cons (claim : E) (eqs : List (Option E)) (kP : List E × E → VerifierProgram α) :
    (sumcheck claim 3 (none :: eqs)).bind kP =
      (VerifierProgram.readScalars 2).bind fun xs ↦ .sample fun c ↦
        (sumcheck (polyEval (xs.headD 0 :: (claim + sumE (xs.drop 1)) :: xs.drop 1) c) 3 eqs).bind
          fun r ↦ kP (c :: r.1, r.2) := by
  rw [sumcheck]
  refine congrArg VerifierProgram.read (funext fun x ↦ congrArg VerifierProgram.read
    (funext fun y ↦ congrArg VerifierProgram.sample (funext fun c ↦ ?_)))
  exact program_bind_assoc (sumcheck _ 3 eqs) _ kP

/-- **A round of the script's sumcheck**: the round polynomial on the wire, the challenge, the
rest from the folded state. -/
theorem sumcheckBy_cons (modes : List (Option E)) (st : Array E × Array E)
    (kS : List E × (Array E × Array E) → Script β) :
    (sumcheckBy prodRound prodFold (none :: modes) st).bind kS =
      (Script.sendList (wire none (prodRound st))).bind fun _ ↦ .sample fun c ↦
        (sumcheckBy prodRound prodFold modes (prodFold st c)).bind fun r ↦ kS (c :: r.1, r.2) := by
  rw [sumcheckBy, script_bind_assoc]
  congr 1
  funext _
  show Script.sample _ = Script.sample _
  congr 1
  funext c
  exact script_bind_assoc (sumcheckBy prodRound prodFold modes (prodFold st c)) _ kS

/-! ## The round's sums -/

/-- **A pair of entries**: the innermost loop, at width one. -/
theorem round_pair (a b : alloc.vec.Vec F192) (pair : Std.Usize) (zero inf : F192)
    (ha : pair.val + 1 < a.length) (hb : pair.val + 1 < b.length) :
    ∃ z i, multilinear.product_sumcheck_loop0_loop0_loop0 a b 1#usize zero inf pair 0#usize =
        ok (z, i) ∧
      toE z = toE zero + (tableE a.val).getD pair.val 0 * (tableE b.val).getD pair.val 0 ∧
      toE i = toE inf +
        ((tableE a.val).getD pair.val 0 + (tableE a.val).getD (pair.val + 1) 0) *
          ((tableE b.val).getD pair.val 0 + (tableE b.val).getD (pair.val + 1) 0) := by
  have hmax := a.property
  obtain ⟨i0, hi0, hi0v⟩ := VerifierProofs.Multilinear.usize_add pair 0#usize (by scalar_tac)
  obtain rfl : pair = i0 := (UScalar.eq_equiv _ _).2 (by rw [hi0v]; rfl)
  clear hi0v
  obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index a pair (by omega)
  obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.vec_index b pair (by omega)
  obtain ⟨f2, hf2, hf2v⟩ := Field.mul_spec f f1
  obtain ⟨z, hz, hzv⟩ := Field.add_assign_spec zero f2
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add pair 1#usize (by scalar_tac)
  have hi1v' : i1.val = pair.val + 1 := hi1v
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 0#usize (by scalar_tac)
  obtain rfl : i1 = i2 := (UScalar.eq_equiv _ _).2 (by rw [hi2v]; rfl)
  clear hi2v
  obtain ⟨f4, hf4, hf4v⟩ := VerifierProofs.Library.vec_index a i1 (by omega)
  obtain ⟨f5, hf5, hf5v⟩ := Field.add_spec f f4
  obtain ⟨f7, hf7, hf7v⟩ := VerifierProofs.Library.vec_index b i1 (by omega)
  obtain ⟨f8, hf8, hf8v⟩ := Field.add_spec f1 f7
  obtain ⟨f9, hf9, hf9v⟩ := Field.mul_spec f5 f8
  obtain ⟨i, hi, hiv⟩ := Field.add_assign_spec inf f9
  obtain ⟨j1, hj1, hj1v⟩ := VerifierProofs.Multilinear.usize_add 0#usize 1#usize (by scalar_tac)
  obtain rfl : j1 = 1#usize := (UScalar.eq_equiv _ _).2 (by rw [hj1v]; rfl)
  clear hj1v
  have h01 : (0#usize : Std.Usize) < 1#usize := by scalar_tac
  have h11 : ¬ (1#usize : Std.Usize) < 1#usize := by scalar_tac
  refine ⟨z, i, ?_, ?_, ?_⟩
  · unfold multilinear.product_sumcheck_loop0_loop0_loop0
    rw [loop.eq_def]
    simp only [multilinear.product_sumcheck_loop0_loop0_loop0.body, h01, ↓reduceIte, hi0, hf, hf1,
      hf2, hz, hi1, hi2, hf4, hf5, hf7, hf8, hf9, hi, hj1, Aeneas.Std.bind_ok]
    rw [loop.eq_def]
    simp only [h11, ↓reduceIte, Aeneas.Std.bind_ok]
  · rw [hzv, hf2v, tableE_getD _ _ _ hfv, tableE_getD _ _ _ hf1v]
  · rw [hiv, hf9v, hf5v, hf8v, tableE_getD _ _ _ hfv, tableE_getD _ _ _ hf1v, ← hi1v',
      tableE_getD _ _ _ hf4v, tableE_getD _ _ _ hf7v]

/-- **A round's two sums**: over the pairs, the products at zero and at infinity. -/
theorem round_sums (a b : alloc.vec.Vec F192) (pairs : Std.Usize)
    (ha : 2 * pairs.val ≤ a.length) (hb : 2 * pairs.val ≤ b.length) :
    ∃ z i, multilinear.product_sumcheck_loop0_loop0 a b 1#usize ⟨0#u64, 0#u64, 0#u64⟩
        ⟨0#u64, 0#u64, 0#u64⟩ pairs 0#usize = ok (z, i) ∧
      toE z = ∑ u ∈ Finset.range pairs.val,
        (tableE a.val).getD (2 * u) 0 * (tableE b.val).getD (2 * u) 0 ∧
      toE i = ∑ u ∈ Finset.range pairs.val,
        ((tableE a.val).getD (2 * u) 0 + (tableE a.val).getD (2 * u + 1) 0) *
          ((tableE b.val).getD (2 * u) 0 + (tableE b.val).getD (2 * u + 1) 0) := by
  have hmax := a.property
  obtain ⟨two, htwo, htwov⟩ := VerifierProofs.Multilinear.usize_mul 2#usize 1#usize (by scalar_tac)
  obtain rfl : two = 2#usize := (UScalar.eq_equiv _ _).2 (by rw [htwov]; rfl)
  clear htwov
  unfold multilinear.product_sumcheck_loop0_loop0
  suffices hloop : ∃ r : F192 × F192, loop (fun x : F192 × F192 × Std.Usize ↦
      multilinear.product_sumcheck_loop0_loop0.body a b 1#usize pairs x.1 x.2.1 x.2.2)
        (⟨0#u64, 0#u64, 0#u64⟩, ⟨0#u64, 0#u64, 0#u64⟩, 0#usize) = ok r ∧
      toE r.1 = ∑ u ∈ Finset.range pairs.val,
        (tableE a.val).getD (2 * u) 0 * (tableE b.val).getD (2 * u) 0 ∧
      toE r.2 = ∑ u ∈ Finset.range pairs.val,
        ((tableE a.val).getD (2 * u) 0 + (tableE a.val).getD (2 * u + 1) 0) *
          ((tableE b.val).getD (2 * u) 0 + (tableE b.val).getD (2 * u + 1) 0) by
    obtain ⟨⟨z, i⟩, h, hz, hi⟩ := hloop
    exact ⟨z, i, h, hz, hi⟩
  refine loop_induct _
    (fun x : F192 × F192 × Std.Usize ↦ x.2.2.val ≤ pairs.val ∧
      toE x.1 = ∑ u ∈ Finset.range x.2.2.val,
        (tableE a.val).getD (2 * u) 0 * (tableE b.val).getD (2 * u) 0 ∧
      toE x.2.1 = ∑ u ∈ Finset.range x.2.2.val,
        ((tableE a.val).getD (2 * u) 0 + (tableE a.val).getD (2 * u + 1) 0) *
          ((tableE b.val).getD (2 * u) 0 + (tableE b.val).getD (2 * u + 1) 0))
    _ (fun x ↦ pairs.val - x.2.2.val) ?_ (⟨0#u64, 0#u64, 0#u64⟩, ⟨0#u64, 0#u64, 0#u64⟩, 0#usize)
    ⟨by scalar_tac, rfl, rfl⟩
  rintro ⟨zero, inf, p⟩ ⟨hp, hzero, hinf⟩
  replace hp : p.val ≤ pairs.val := hp
  by_cases hlt : p < pairs
  · have hpp : p.val < pairs.val := by scalar_tac
    obtain ⟨pair, hpair, hpairv⟩ := VerifierProofs.Multilinear.usize_mul 2#usize p (by scalar_tac)
    have hpairv' : pair.val = 2 * p.val := hpairv
    obtain ⟨z, i, hzi, hzv, hiv⟩ := round_pair a b pair zero inf (by omega) (by omega)
    obtain ⟨p', hp', hp'v⟩ := VerifierProofs.Multilinear.usize_add p 1#usize (by scalar_tac)
    have hp1 : p'.val = p.val + 1 := hp'v
    refine ⟨.cont (z, i, p'), ?_, ⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
    · simp only [multilinear.product_sumcheck_loop0_loop0.body, hlt, ↓reduceIte, htwo, hpair, hzi,
        hp', Aeneas.Std.bind_ok]
      rfl
    · show toE z = ∑ u ∈ Finset.range p'.val, _
      rw [hzv, hzero, hp1, Finset.sum_range_succ, hpairv']
    · show toE i = ∑ u ∈ Finset.range p'.val, _
      rw [hiv, hinf, hp1, Finset.sum_range_succ, hpairv']
  · have hpe : p.val = pairs.val := by scalar_tac
    refine ⟨.done (zero, inf), ?_, ?_, ?_⟩
    · simp only [multilinear.product_sumcheck_loop0_loop0.body, hlt, ↓reduceIte]
    · show toE zero = _
      rw [hzero, hpe]
    · show toE inf = _
      rw [hinf, hpe]

/-! ## The rounds -/

/-- `fold` at width one, on tables: `foldPairsA`. -/
theorem fold_one (table : Slice F192) (r : F192) :
    ∃ v, multilinear.fold table 1#usize r = ok v ∧
      tableE v.val = foldPairsA (toE r) (tableE table.val) := by
  obtain ⟨v, hv, hvv⟩ := fold_eq table 1#usize r (by decide) (by scalar_tac)
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  rw [h1, Nat.mul_one, Nat.mul_one] at hvv
  have hsz : (tableE table.val).size = table.length := by simp [tableE, es]
  refine ⟨v, hv, array_ext_getD _ _ ?_ fun j hj ↦ ?_⟩
  · rw [foldPairsA_size, hsz]
    simp [tableE, hvv]
  · have hj' : j < table.length / 2 := by simpa [tableE, hvv] using hj
    rw [foldPairsA_getD _ _ _ (by rw [hsz]; exact hj')]
    have : (tableE v.val).getD j 0 = foldAt (tableE table.val) 1 (toE r) j := by
      simp [tableE, hvv, Array.getD_eq_getD_getElem?, hj']
    rw [this, foldAt, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Nat.mul_one]

/-- **`product_sumcheck`'s loop at width one and scale one**: the script's rounds on the two
tables against the program's plain sumcheck, a round per variable. -/
theorem sumcheck_rounds (fuel : Nat) (one : F192) (hone : toE one = 1) (cs : List (Tree × Nat))
    (proof : Bytes) : ∀ (mu : ℕ) (ps : PS) (a b point : alloc.vec.Vec F192) (claim : E)
      (kP : List E × E → VerifierProgram α) (kS : List E × (Array E × Array E) → Script β),
      a.length = 2 ^ mu → b.length = 2 ^ mu → point.length + mu < Usize.max →
      At fuel ps ((sumcheck claim 3 (List.replicate mu none)).bind kP)
        ((sumcheckBy prodRound prodFold (List.replicate mu none)
          (tableE b.val, tableE a.val)).bind kS) cs proof →
      ∃ r out st, multilinear.product_sumcheck_loop0 ps a b 1#usize one point = ok r ∧
        At fuel r.1 (kP out) (kS st) cs proof := by
  intro mu
  induction mu with
  | zero =>
    intro ps a b point claim kP kS ha hb _ h
    have hle : ¬ Slice.len a > 1#usize := by
      have : (Slice.len a).val = 1 := ha
      scalar_tac
    refine ⟨(ps, a, b, point), ([], claim), ([], (tableE b.val, tableE a.val)), ?_, h⟩
    unfold multilinear.product_sumcheck_loop0
    rw [loop.eq_def]
    simp only [multilinear.product_sumcheck_loop0.body, VerifierProofs.Library.vec_len, hle,
      ↓reduceIte, Aeneas.Std.bind_ok]
  | succ m ih =>
    intro ps a b point claim kP kS ha hb hpt h
    have hmax := a.property
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos _
    have hal : (Slice.len a).val = 2 * 2 ^ m := by rw [← hpow]; exact ha
    have hbl : (Slice.len b).val = 2 * 2 ^ m := by rw [← hpow]; exact hb
    have hgt : Slice.len a > 1#usize := by scalar_tac
    -- The round's sums.
    obtain ⟨two, htwo, htwov⟩ := VerifierProofs.Multilinear.usize_mul 2#usize 1#usize
      (by scalar_tac)
    obtain rfl : two = 2#usize := (UScalar.eq_equiv _ _).2 (by rw [htwov]; rfl)
    clear htwov
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_div_two (Slice.len a)
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Multilinear.usize_div_two (Slice.len b)
    obtain ⟨pairs, hpairs, hpairsv⟩ := VerifierProofs.Whir.Queries.usize_min i2 i4
    have hpv : pairs.val = 2 ^ m := by
      rw [hpairsv, hi2v, hi4v, hal, hbl]
      omega
    obtain ⟨z, i, hzi, hzv, hiv⟩ := round_sums a b pairs
      (by rw [hpv]; exact hal.ge) (by rw [hpv]; exact hbl.ge)
    obtain ⟨f, hf, hfv⟩ := Field.mul_spec one z
    obtain ⟨f1, hf1, hf1v⟩ := Field.mul_spec one i
    rw [hone, one_mul] at hfv hf1v
    -- What it sends.
    obtain ⟨coeffs, hcoeffs, hcoeffsv⟩ := Keccak256Proofs.array_as_slice
      (Array.make 3#usize [f, (⟨0#u64, 0#u64, 0#u64⟩ : F192), f1])
    obtain ⟨sent, hsentv, hsent⟩ := Transcript.add_round_poly_eq ps coeffs false (by
      show 2 ≤ coeffs.val.length
      rw [hcoeffsv]
      exact (by decide : 2 ≤ 3))
    have hsv : sent.val = [f, f1] := by
      rw [hsentv, hcoeffsv]
      rfl
    have hbsz : (tableE b.val).size / 2 = pairs.val := by
      have : (tableE b.val).size = 2 * 2 ^ m := by simpa [tableE, es] using hbl
      rw [this, hpv]
      omega
    have hwire : wire none (prodRound (tableE b.val, tableE a.val)) = es sent.val := by
      rw [wire_prodRound, hbsz, hsv]
      show _ = [toE f, toE f1]
      rw [hfv, hf1v, hzv, hiv]
      congr 1
      · exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
      · congr 1
        exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    rw [List.replicate_succ, sumcheck_cons, sumcheckBy_cons, hwire] at h
    have hsl : sent.length = 2 := by
      show sent.val.length = 2
      rw [hsv]
      rfl
    rw [← hsl] at h
    obtain ⟨ps1, hps1, h1⟩ := Transcript.add_scalars_at fuel ps sent _ _ cs proof h
    obtain ⟨c, ps2, hc, h2⟩ := Transcript.sample_at fuel ps1 _ _ cs proof h1.1
    -- The fold.
    obtain ⟨point1, hpoint1, hpoint1v⟩ := VerifierProofs.Loops.vec_push point c (by omega)
    obtain ⟨a1, ha1, ha1v⟩ := fold_one a c
    obtain ⟨b1, hb1, hb1v⟩ := fold_one b c
    have hlen1 : ∀ (t t1 : alloc.vec.Vec F192), t.length = 2 ^ (m + 1) →
        tableE t1.val = foldPairsA (toE c) (tableE t.val) → t1.length = 2 ^ m := by
      intro t t1 ht ht1
      have := congrArg Array.size ht1
      rw [foldPairsA_size] at this
      have hts : (tableE t.val).size = 2 * 2 ^ m := by
        rw [← hpow, ← ht]
        simp [tableE, es]
      rw [hts] at this
      have ht1s : (tableE t1.val).size = t1.length := by simp [tableE, es]
      omega
    have hfold :
        prodFold (tableE b.val, tableE a.val) (toE c) = (tableE b1.val, tableE a1.val) := by
      rw [prodFold, hb1v, ha1v]
    rw [hfold] at h2
    obtain ⟨r, out, st, hr, hat⟩ := ih ps2 a1 b1 point1 _ _ _ (hlen1 a a1 ha ha1v)
      (hlen1 b b1 hb hb1v) (by
        have : point1.length = point.length + 1 := by
          show point1.val.length = _
          rw [hpoint1v, List.length_append]
          rfl
        omega) h2
    have hbody : multilinear.product_sumcheck_loop0.body 1#usize one ps a b point =
        ok (.cont (ps2, a1, b1, point1)) := by
      simp only [multilinear.product_sumcheck_loop0.body, VerifierProofs.Library.vec_len, hgt,
        ↓reduceIte, Field.zero_eq, htwo, hi2, hi4, hpairs, hzi, Aeneas.Std.bind_ok]
      refine (bind_of_eq hf _).trans ((bind_of_eq hf1 _).trans ((bind_of_eq hcoeffs _).trans ?_))
      refine (bind_of_eq (hsent.trans hps1) _).trans ((bind_of_eq hc _).trans ?_)
      refine (bind_of_eq hpoint1 _).trans ?_
      refine (bind_of_eq (VerifierProofs.Library.vec_deref a) _).trans ((bind_of_eq ha1 _).trans ?_)
      exact (bind_of_eq (VerifierProofs.Library.vec_deref b) _).trans ((bind_of_eq hb1 _).trans rfl)
    refine ⟨r, _, _, ?_, hat⟩
    unfold multilinear.product_sumcheck_loop0
    rw [loop.eq_def]
    exact (bind_of_eq hbody _).trans hr

end PcsProofs.Multilinear
