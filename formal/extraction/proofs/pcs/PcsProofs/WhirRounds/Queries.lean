import PcsProofs.Transcript
import PcsProofs.Ntt.Lib
import VerifierProofs.Whir.Queries

/-!
# `whir::sample_queries`

`sample_queries` runs the statement's `sampleQueries` (`formal/Statement/Verifier/Whir.lean`),
as the verifier's does: each challenge sampled gives up to `192 / depth` positions of `depth`
bits, low bits first, from the 192-bit integer of its three limbs.

The window the Rust reads through a `u128` of two limbs, the second zero past the third limb,
is the statement's on naturals (`VerifierProofs.Whir.Queries.window_nat`, which the verifier's
proof shares). The inner loop pushes one sample's windows (`inner_loop`), and the outer loop is
the statement's `sampleQueriesAux` with any fuel that covers the positions left (`outer_loop`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes bind_of_eq)
open VerifierProofs.Whir.Queries (chunkOf)
open stable_pcs
open PcsProofs.Ntt

namespace PcsProofs.WhirRounds

/-! ## The integers of a window -/

/-- `s.get(i)`, on the slice's list. -/
theorem slice_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i =
      ok s.val[i.val]? := by
  unfold core.slice.Slice.get
  show core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get i s = _
  unfold core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
  refine (bind_of_eq (v := Slice.len s) rfl _).trans ?_
  by_cases h : i.val < s.length
  · obtain ⟨x, hx, hxv⟩ := VerifierProofs.Library.slice_index s i h
    have hlt : i < Slice.len s := by scalar_tac
    rw [ite_eq_left hlt, hxv]
    exact (bind_of_eq hx _).trans rfl
  · have hlt : ¬ i < Slice.len s := by scalar_tac
    rw [ite_eq_right hlt, List.getElem?_eq_none (by scalar_tac)]

/-- The window's high limb: the limb shifted up by 64 bits, zero where there is none. -/
theorem high_val (o : Option Std.U64) :
    ∃ hi : Std.U128, core.option.Option.map_or
        whir.sample_queries.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64U128 o 0#u128 () =
          ok hi ∧ hi.val = 2 ^ 64 * (o.map (·.val)).getD 0 := by
  cases o with
  | none => exact ⟨0#u128, rfl, rfl⟩
  | some x =>
    have : (UScalar.cast .U128 x <<< 64#i32) ⦃ w => w.val = 2 ^ 64 * x.val ⦄ := by
      step*
    obtain ⟨w, hw, hwv⟩ := WP.spec_imp_exists this
    refine ⟨w, ?_, hwv⟩
    show (do
      let i ← core.U128.Insts.CoreConvertFromU64.from x
      i <<< 64#i32) = _
    exact (bind_of_eq (v := UScalar.cast .U128 x) rfl _).trans hw

/-- A `u128` shifted right by less than a limb. -/
theorem shr_val (x : Std.U128) (s : Std.Usize) (hs : s.val < 64) :
    ∃ w : Std.U128, x >>> s = ok w ∧ w.val = x.val >>> s.val := by
  have : (x >>> s) ⦃ w => w.val = x.val >>> s.val ⦄ := by
    step*
  exact WP.spec_imp_exists this

/-- A `u128` as a `usize`: its low bits. -/
theorem cast_usize_val (x : Std.U128) :
    (UScalar.cast .Usize x).val = x.val % 2 ^ System.Platform.numBits := by
  simp

/-- A `usize` masked by `2^d - 1`: its low `d` bits. -/
theorem and_val (x m : Std.Usize) (d : ℕ) (hm : m.val = 2 ^ d - 1) :
    (x &&& m).val = x.val % 2 ^ d := by
  show (x.bv &&& m.bv).toNat = _
  rw [BitVec.toNat_and, show m.bv.toNat = 2 ^ d - 1 from hm, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Two limbs joined in a `u128`. -/
theorem or_val (a b : Std.U128) (k : ℕ) (ha : a.val < 2 ^ 64) (hb : b.val = 2 ^ 64 * k) :
    (a ||| b).val = a.val + 2 ^ 64 * k := by
  show (a.bv ||| b.bv).toNat = _
  rw [BitVec.toNat_or, show b.bv.toNat = 2 ^ 64 * k from hb, Nat.add_comm, Nat.lor_comm]
  exact (Nat.two_pow_add_eq_or_of_lt ha _).symm

/-- The 192-bit integer of a Rust `F192`'s limbs. -/
theorem eToNat_toE (x : F192) :
    eToNat (toE x) = x.c0.val + 2 ^ 64 * x.c1.val + 2 ^ 128 * x.c2.val := rfl

/-! ## The inner loop -/

/-- **The position `sample_queries` pushes for `j`**: the `depth` bits at `j * depth` of the
192-bit integer of the limbs. -/
theorem window_push {γ : Type} (it : core.ops.range.Range Std.Usize) (block_len d j : Std.Usize)
    (depth : ℕ) (hdv : d.val = depth) (hb : block_len.val = 2 ^ depth) (c0 c1 c2 : Std.U64)
    (out : alloc.vec.Vec Std.Usize) (hd0 : 0 < depth) (hd : depth < 64)
    (hc : j.val * depth + depth ≤ 192) (hr : out.length < Usize.max) :
    ∃ r x, (do
      let i ← j * d
      let limb ← i / 64#usize
      let shift ← i % 64#usize
      let s ← core.array.Array.as_slice (Array.make 3#usize [c0, c1, c2])
      let i1 ← limb + 1#usize
      let o1 ← core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT Std.U64) s i1
      let high ← core.option.Option.map_or
        whir.sample_queries.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64U128 o1 0#u128 ()
      let i2 ← Array.index_usize (Array.make 3#usize [c0, c1, c2]) limb
      let i3 ← core.U128.Insts.CoreConvertFromU64.from i2
      let i4 ← lift (i3 ||| high)
      let window ← i4 >>> shift
      let i5 ← lift (UScalar.cast .Usize window)
      let i6 ← block_len - 1#usize
      let i7 ← lift (i5 &&& i6)
      let out1 ← alloc.vec.Vec.push out i7
      (ok (ControlFlow.cont (it, out1)) :
        RustM (ControlFlow (core.ops.range.Range Std.Usize × alloc.vec.Vec Std.Usize) γ))) =
        ok (ControlFlow.cont (it, r)) ∧
      r.val = out.val ++ [x] ∧
      x.val = ((c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) >>> (j.val * depth)) %
        2 ^ depth := by
  have hjd : j.val * depth ≤ 192 := by omega
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul j d (by
    rw [hdv]; have := Keccak256Proofs.numBits_ge; scalar_tac)
  have hiv' : i.val = j.val * depth := by rw [hiv, hdv]
  obtain ⟨limb, hlimb, hlimbv⟩ := VerifierProofs.KeccakGkr.usize_div i 64#usize (by decide)
  have hlimbv' : limb.val = j.val * depth / 64 := by rw [hlimbv, hiv']; rfl
  obtain ⟨shift, hshift, hshiftv⟩ := VerifierProofs.KeccakGkr.usize_mod i 64#usize (by decide)
  have hshiftv' : shift.val = j.val * depth % 64 := by rw [hshiftv, hiv']; rfl
  have hl : limb.val ≤ 2 := by omega
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice (Array.make 3#usize [c0, c1, c2])
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add limb 1#usize (by
    have := Keccak256Proofs.numBits_ge; scalar_tac)
  have hi1v' : i1.val = limb.val + 1 := hi1v
  obtain ⟨high, hhigh, hhighv⟩ := high_val s.val[i1.val]?
  have hhighv' : high.val = 2 ^ 64 * [c0.val, c1.val, c2.val, 0][limb.val + 1]! := by
    rw [hhighv, hsv, hi1v']
    obtain h | h | h : limb.val = 0 ∨ limb.val = 1 ∨ limb.val = 2 := by omega
    all_goals simp [h, Array.make]
  have hi2 := Keccak256Proofs.array_index_eq (Array.make 3#usize [c0, c1, c2]) limb (by
    show limb.val < 3; omega)
  set i2 : Std.U64 := (Array.make 3#usize [c0, c1, c2]).val[limb.val]! with hi2d
  have hi2v : i2.val = [c0.val, c1.val, c2.val, 0][limb.val]! := by
    rw [hi2d]
    obtain h | h | h : limb.val = 0 ∨ limb.val = 1 ∨ limb.val = 2 := by omega
    all_goals simp [h, Array.make]
  have hi3v : (UScalar.cast .U128 i2).val = i2.val := by
    show (BitVec.setWidth 128 i2.bv).toNat = i2.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := i2.hBounds; scalar_tac)
  have hi4v := or_val (UScalar.cast .U128 i2) high _ (by rw [hi3v]; exact i2.hBounds) hhighv'
  obtain ⟨window, hwindow, hwindowv⟩ := shr_val (UScalar.cast .U128 i2 ||| high) shift (by omega)
  obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Multilinear.usize_sub block_len 1#usize (by
    show 1 ≤ block_len.val
    rw [hb]
    exact Nat.one_le_two_pow)
  have hi6v' : i6.val = 2 ^ depth - 1 := by rw [hi6v, hb]; rfl
  obtain ⟨r, hr', hrv⟩ := VerifierProofs.Loops.vec_push out
    (UScalar.cast .Usize window &&& i6) hr
  refine ⟨r, _, ?_, hrv, ?_⟩
  · rsteps [hi, hlimb, hshift, hs, hi1, slice_get s i1, hhigh, hi2]
    refine (bind_of_eq (v := UScalar.cast .U128 i2) rfl _).trans ?_
    refine (bind_of_eq (v := UScalar.cast .U128 i2 ||| high) rfl _).trans ?_
    rsteps [hwindow]
    refine (bind_of_eq (v := UScalar.cast .Usize window) rfl _).trans ?_
    rsteps [hi6]
    refine (bind_of_eq (v := UScalar.cast .Usize window &&& i6) rfl _).trans ?_
    rsteps [hr']
    rfl
  · have hdb : depth < System.Platform.numBits := pow_lt_bits block_len depth hb.ge
    rw [and_val _ _ depth hi6v', cast_usize_val, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hdb.le),
      ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd.le), hwindowv, hi4v, hi3v, hi2v, hshiftv',
      hlimbv']
    exact VerifierProofs.Whir.Queries.window_nat _ _ _ _ _ c0.hBounds c1.hBounds c2.hBounds
      hd0 hd hc

/-- **The inner loop of `sample_queries`** pushes the first `e` windows of the sample's
limbs. -/
theorem inner_loop (block_len d e : Std.Usize) (depth : ℕ) (hdv : d.val = depth)
    (hb : block_len.val = 2 ^ depth) (c0 c1 c2 : Std.U64) (out : alloc.vec.Vec Std.Usize)
    (hd0 : 0 < depth) (hd : depth < 64) (he : e.val ≤ 192 / depth)
    (hr : out.length + e.val ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.Usize,
      whir.sample_queries_loop0_loop0 { start := 0#usize, «end» := e } block_len d out
          (Array.make 3#usize [c0, c1, c2]) = ok r ∧
      ∃ l : List Std.Usize, r.val = out.val ++ l ∧
        nats l = chunkOf depth (c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) e.val := by
  unfold whir.sample_queries_loop0_loop0
  refine Keccak256Proofs.range_loop _ e
    (fun i r ↦ ∃ l : List Std.Usize, r.val = out.val ++ l ∧
      nats l = chunkOf depth (c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) i)
    ?_ ?_ 0#usize out (by scalar_tac) ⟨[], by simp, rfl⟩
  · intro i acc hi
    simp only [whir.sample_queries_loop0_loop0.body, Keccak256Proofs.range_next_ge i e hi,
      Aeneas.Std.bind_ok]
    rfl
  · rintro i acc hi ⟨l, hacc, hl⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    have hlen : l.length = i.val := by
      simpa [nats, chunkOf] using congrArg List.length hl
    have hc : i.val * depth + depth ≤ 192 := by
      have h1 : (i.val + 1) * depth ≤ 192 / depth * depth :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self 192 depth
      rw [Nat.succ_mul] at h1
      omega
    have hroom : acc.length < Usize.max := by
      have : acc.length = out.length + l.length := by
        show acc.val.length = out.val.length + l.length
        rw [hacc, List.length_append]
      omega
    obtain ⟨r, x, hpush, hr', hx⟩ :=
      window_push { start := i', «end» := e } block_len d i depth hdv hb c0 c1 c2 acc hd0 hd hc
        hroom
    refine ⟨i', r, hi', ?_, l ++ [x], by rw [hr', hacc, List.append_assoc], ?_⟩
    · simp only [whir.sample_queries_loop0_loop0.body, hnext, Aeneas.Std.bind_ok]
      exact hpush
    · rw [hi']
      simp only [nats, chunkOf, List.map_append, List.range_succ, List.map_cons, List.map_nil]
      rw [hx]
      exact congrArg (· ++ _) hl

/-! ## The statement's loop -/

/-- No position left: the statement's loop returns none. -/
theorem aux_zero (depth n : ℕ) : sampleQueriesAux depth n 0 = .ret [] := by
  cases n <;> rfl

/-- A turn of the statement's loop: a sample, its positions, then the rest. -/
theorem aux_succ (depth n rem : ℕ) (h : rem ≠ 0) :
    sampleQueriesAux depth (n + 1) rem = .sample fun c ↦
      (sampleQueriesAux depth n (rem - min (192 / depth) rem)).bind fun rest ↦
        .ret (chunkOf depth (eToNat c) (min (192 / depth) rem) ++ rest) := by
  rw [sampleQueriesAux]
  simp only [h, ↓reduceIte]
  rfl

/-- The script that follows the statement's loop and maps its result maps the script that
follows the loop. -/
theorem follow_bind (depth : ℕ) : ∀ (n rem : ℕ) (f : List ℕ → List ℕ),
    Script.follow ((sampleQueriesAux depth n rem).bind fun r ↦ .ret (f r)) =
      (Script.follow (sampleQueriesAux depth n rem)).bind fun r ↦ .ret (f r)
  | 0, _, _ => rfl
  | n + 1, rem, f => by
    by_cases h : rem = 0
    · subst h
      rw [aux_zero]
      rfl
    · rw [aux_succ depth n rem h]
      show Script.sample _ = Script.sample _
      refine congrArg Script.sample (funext fun c ↦ ?_)
      beta_reduce
      rw [program_bind_assoc]
      show Script.follow ((sampleQueriesAux depth n _).bind fun rest ↦ .ret (f (_ ++ rest))) =
        (Script.follow ((sampleQueriesAux depth n _).bind fun rest ↦ .ret (_ ++ rest))).bind _
      rw [follow_bind depth n _ fun rest ↦ f (_ ++ rest), follow_bind depth n _ fun rest ↦ _ ++ rest,
        script_bind_assoc]
      rfl

variable {α β : Type}

/-- A turn of the program's loop, before a continuation. -/
theorem aux_program (depth n rem : ℕ) (h : rem ≠ 0) (kP : List ℕ → VerifierProgram α) :
    (sampleQueriesAux depth (n + 1) rem).bind kP = .sample fun c ↦
      (sampleQueriesAux depth n (rem - min (192 / depth) rem)).bind fun rest ↦
        kP (chunkOf depth (eToNat c) (min (192 / depth) rem) ++ rest) := by
  rw [aux_succ depth n rem h]
  exact congrArg VerifierProgram.sample (funext fun c ↦ program_bind_assoc _ _ kP)

/-- A turn of the script that follows the loop, before a continuation. -/
theorem aux_script (depth n rem : ℕ) (h : rem ≠ 0) (kS : List ℕ → Script β) :
    (Script.follow (sampleQueriesAux depth (n + 1) rem)).bind kS = .sample fun c ↦
      (Script.follow (sampleQueriesAux depth n (rem - min (192 / depth) rem))).bind fun rest ↦
        kS (chunkOf depth (eToNat c) (min (192 / depth) rem) ++ rest) := by
  rw [aux_succ depth n rem h]
  show Script.sample _ = Script.sample _
  refine congrArg Script.sample (funext fun c ↦ ?_)
  show (Script.follow ((sampleQueriesAux depth n _).bind fun rest ↦ .ret (_ ++ rest))).bind kS = _
  rw [follow_bind depth n _ fun rest ↦ _ ++ rest, script_bind_assoc]
  rfl

/-! ## The outer loop -/

/-- **The outer loop of `sample_queries`** is the statement's loop with any fuel that covers
the positions left: each turn draws at least one. The ground challenge of a grind may wait
where a position is left to draw. -/
theorem outer_loop (fuel : Nat) (block_len count d : Std.Usize) (depth : ℕ) (hdv : d.val = depth)
    (hb : block_len.val = 2 ^ depth) (hd0 : 0 < depth) (hd : depth < 64) (cs : List (Tree × Nat))
    (proof : Bytes) :
    ∀ (n rem : ℕ) (ps : PS) (out : alloc.vec.Vec Std.Usize) (kP : List ℕ → VerifierProgram α)
      (kS : List ℕ → Script β), rem ≤ n → out.length + rem = count.val →
      (rem = 0 → ps.fs.ground = none) →
      AtG fuel ps ((sampleQueriesAux depth n rem).bind kP)
        ((Script.follow (sampleQueriesAux depth n rem)).bind kS) cs proof →
      ∃ queries ps' l, whir.sample_queries_loop0 ps block_len count d out = ok (queries, ps') ∧
        queries.val = out.val ++ l ∧ l.length = rem ∧ (∀ q ∈ l, q.val < 2 ^ depth) ∧
        At fuel ps' (kP (nats l)) (kS (nats l)) cs proof := by
  have hdone : ∀ (n : ℕ) (ps : PS) (out : alloc.vec.Vec Std.Usize)
      (kP : List ℕ → VerifierProgram α) (kS : List ℕ → Script β), out.length + 0 = count.val →
      ps.fs.ground = none →
      AtG fuel ps ((sampleQueriesAux depth n 0).bind kP)
        ((Script.follow (sampleQueriesAux depth n 0)).bind kS) cs proof →
      ∃ queries ps' l, whir.sample_queries_loop0 ps block_len count d out = ok (queries, ps') ∧
        queries.val = out.val ++ l ∧ l.length = 0 ∧ (∀ q ∈ l, q.val < 2 ^ depth) ∧
        At fuel ps' (kP (nats l)) (kS (nats l)) cs proof := by
    intro n ps out kP kS hlen hground h
    rw [aux_zero] at h
    have hnlt : ¬ Slice.len out < count := by scalar_tac
    refine ⟨out, ps, [], ?_, by simp, rfl, by simp, h, hground⟩
    unfold whir.sample_queries_loop0
    refine Keccak256Proofs.Permutation.loop_done _ _ _ ?_
    simp only [whir.sample_queries_loop0.body, VerifierProofs.Library.vec_len,
      Aeneas.Std.bind_ok, hnlt, ↓reduceIte]
  intro n
  induction n with
  | zero =>
    intro rem ps out kP kS hrem hlen hground h
    obtain rfl : rem = 0 := by omega
    exact hdone 0 ps out kP kS hlen (hground rfl) h
  | succ m ih =>
    intro rem ps out kP kS hrem hlen hground h
    by_cases h0 : rem = 0
    · subst h0
      exact hdone (m + 1) ps out kP kS hlen (hground rfl) h
    have hcount : count.val ≤ Usize.max := by scalar_tac
    have hlen' : out.val.length + rem = count.val := hlen
    rw [aux_program depth m rem h0, aux_script depth m rem h0] at h
    obtain ⟨c, ps1, hc, h1⟩ := Transcript.sample_at fuel ps _ _ cs proof h
    obtain ⟨per, hper, hperv⟩ := VerifierProofs.KeccakGkr.usize_div 192#usize d (by omega)
    have hperv' : per.val = 192 / depth := by rw [hperv, hdv]; rfl
    obtain ⟨left, hleft, hleftv⟩ := VerifierProofs.Multilinear.usize_sub count (Slice.len out) (by
      show out.val.length ≤ count.val; omega)
    have hleftv' : left.val = rem := by
      rw [hleftv]
      show count.val - out.val.length = rem
      omega
    obtain ⟨e, he, hev⟩ := VerifierProofs.Whir.Queries.usize_min per left
    have hev' : e.val = min (192 / depth) rem := by rw [hev, hperv', hleftv']
    have hper3 : 3 ≤ 192 / depth := (Nat.le_div_iff_mul_le hd0).2 (by omega)
    obtain ⟨out1, hinner, l1, hout1, hl1⟩ := inner_loop block_len d e depth hdv hb c.c0 c.c1 c.c2
      out hd0 hd (by omega) (by show out.val.length + e.val ≤ _; omega)
    have hl1len : l1.length = e.val := by
      simpa [nats, chunkOf] using congrArg List.length hl1
    obtain ⟨queries, ps', l2, hloop, hq, hl2len, hl2b, hat⟩ := ih (rem - min (192 / depth) rem)
      ps1 out1 _ _ (by omega) (by
        show out1.val.length + _ = _
        rw [hout1, List.length_append, hl1len]
        omega) (fun _ ↦ h1.2) h1.1
    have hlt : Slice.len out < count := by scalar_tac
    have hbody : whir.sample_queries_loop0.body block_len count d ps out =
        ok (.cont (ps1, out1)) := by
      simp only [whir.sample_queries_loop0.body, VerifierProofs.Library.vec_len,
        Aeneas.Std.bind_ok, hlt, ↓reduceIte]
      rsteps [hc]
      refine (bind_of_eq (v := Array.make 3#usize [c.c0, c.c1, c.c2]) rfl _).trans ?_
      rsteps [hper, hleft, he, hinner]
      rfl
    refine ⟨queries, ps', l1 ++ l2, ?_, by rw [hq, hout1, List.append_assoc],
      by rw [List.length_append, hl1len, hl2len]; omega, ?_, ?_⟩
    · unfold whir.sample_queries_loop0 at hloop ⊢
      exact (Keccak256Proofs.Permutation.loop_cont _ _ _ hbody).trans hloop
    · intro q hq
      rcases List.mem_append.1 hq with hq1 | hq2
      · have : q.val ∈ nats l1 := List.mem_map_of_mem hq1
        rw [hl1] at this
        obtain ⟨j, -, hj⟩ := List.mem_map.1 this
        rw [← hj]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact hl2b q hq2
    · have hn : nats (l1 ++ l2) =
          chunkOf depth (eToNat (toE c)) (min (192 / depth) rem) ++ nats l2 := by
        rw [nats, List.map_append, ← nats, ← nats, hl1, hev', eToNat_toE]
      rw [hn]
      exact hat

/-- **`sample_queries` is the program's `sampleQueries`**, which the script follows. -/
theorem sample_queries_eq (fuel : Nat) (ps : PS) (block_len count : Std.Usize) (depth : Nat)
    (hblock : block_len.val = 2 ^ depth) (hdepth : 0 < depth ∧ depth < 64)
    (hcount : 0 < count.val) (kP : List Nat → VerifierProgram α) (kS : List Nat → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : AtG fuel ps ((sampleQueries depth count.val).bind kP)
      ((Script.follow (sampleQueries depth count.val)).bind kS) cs proof) :
    ∃ queries ps', whir.sample_queries ps block_len count = ok (queries, ps') ∧
      queries.length = count.val ∧ (∀ q ∈ queries.val, q.val < 2 ^ depth) ∧
      At fuel ps' (kP (nats queries.val)) (kS (nats queries.val)) cs proof := by
  obtain ⟨z, hz, hzv⟩ := trailing_zeros_pow block_len depth hblock
  obtain ⟨queries, ps', l, hloop, hq, hlen, hbound, hat⟩ := outer_loop fuel block_len count
    (UScalar.cast .Usize z) depth (by rw [cast_u32, hzv]) hblock hdepth.1 hdepth.2 cs proof
    count.val count.val ps (Slice.new Std.Usize) kP kS le_rfl (by simp)
    (fun h0 ↦ absurd h0 (by omega)) h
  have hql : queries.val = l := by simpa using hq
  refine ⟨queries, ps', ?_, by show queries.val.length = _; rw [hql, hlen], by rw [hql]; exact hbound,
    by rw [hql]; exact hat⟩
  unfold whir.sample_queries
  rsteps [hz]
  refine (bind_of_eq (v := UScalar.cast .Usize z) rfl _).trans ?_
  rsteps [with_capacity_eq Std.Usize count]
  exact hloop

end PcsProofs.WhirRounds
