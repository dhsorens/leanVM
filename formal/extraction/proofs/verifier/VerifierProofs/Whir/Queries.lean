import VerifierProofs.Whir.Defs

/-!
# The query positions: `sample_queries`

`sample_queries` of `crates/verifier/src/whir.rs` runs the statement's `sampleQueries`
(`formal/Statement/Verifier/Whir.lean`): each challenge sampled gives `192 / depth` positions of
`depth` bits, low bits first, from the 192-bit integer of its three limbs.

The window the Rust reads through a `u128` of two limbs is first shown, on naturals, to be the
statement's (`Queries.window_nat`); then the inner loop pushes one sample's windows
(`Queries.inner_loop`), and the outer loop is the statement's `sampleQueriesAux` with any fuel
that covers the positions left (`Queries.outer_loop`): each turn draws at least one.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Whir.Queries

/-- Reading `d` bits at `sh` of the low 128 bits through a `u64`, where they lie below bit 128. -/
theorem window_low (X sh d : ℕ) (hd : d ≤ 64) (hs : sh + d ≤ 128) :
    ((X % 2 ^ 128) >>> sh) % 2 ^ 64 % 2 ^ d = (X >>> sh) % 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < d
  · have h1 : i < 64 := by omega
    have h2 : sh + i < 128 := by omega
    simp [hi, h1, h2]
  · simp [hi]

/-- The two limbs at `limb` of the 192-bit integer of three limbs. -/
theorem two_limbs (a0 a1 a2 limb : ℕ) (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (h2 : a2 < 2 ^ 64)
    (hl : limb ≤ 2) :
    [a0, a1, a2, 0][limb]! + 2 ^ 64 * [a0, a1, a2, 0][limb + 1]! =
      ((a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) >>> (64 * limb)) % 2 ^ 128 := by
  rw [Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl | rfl : limb = 0 ∨ limb = 1 ∨ limb = 2 := by omega
  all_goals norm_num at h0 h1 h2 ⊢; omega

/-- **The window of a query position**, on naturals. -/
theorem window_nat (a0 a1 a2 c d : ℕ) (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (h2 : a2 < 2 ^ 64)
    (hd0 : 0 < d) (hd : d < 64) (hc : c * d + d ≤ 192) :
    (([a0, a1, a2, 0][c * d / 64]! + 2 ^ 64 * [a0, a1, a2, 0][c * d / 64 + 1]!) >>>
        (c * d % 64)) % 2 ^ 64 % 2 ^ d =
      ((a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) >>> (c * d)) % 2 ^ d := by
  rw [two_limbs a0 a1 a2 _ h0 h1 h2 (by omega), window_low _ _ _ hd.le (by omega),
    ← Nat.shiftRight_add, Nat.mul_comm 64, Nat.div_add_mod']

/-- The 192-bit integer of a Rust `E`'s limbs. -/
theorem eToNat_toE (x : field.E) :
    eToNat (toE x) = x.c0.val + 2 ^ 64 * x.c1.val + 2 ^ 128 * x.c2.val := rfl

/-- `min` on `usize`. -/
theorem usize_min (a b : Std.Usize) :
    ∃ m, core.Usize.Insts.CoreCmpOrd.min a b = ok m ∧ m.val = min a.val b.val := by
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [core.cmp.Ord.min, core.cmp.min, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_lt.2 h, h.le]
  · simp [core.cmp.Ord.min, core.cmp.min, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_eq.2 h, h.le]
  · simp [core.cmp.Ord.min, core.cmp.min, core.Usize.Insts.CoreCmpOrd, core.mkUOrd,
      Nat.compare_eq_gt.2 h, h.le]

/-- A loop body proved to continue, as the state it continues with. -/
theorem cont_of_spec {α β γ : Type} {m : RustM (ControlFlow (α × β) γ)} {a : α} {Q : β → Prop}
    (h : m ⦃ out => ∃ r, out = ControlFlow.cont (a, r) ∧ Q r ⦄) :
    ∃ r, m = ok (ControlFlow.cont (a, r)) ∧ Q r := by
  obtain ⟨_, hm, r, rfl, hr⟩ := Keccak256Proofs.Permutation.exists_of_spec h
  exact ⟨r, hm, hr⟩

/-- The position `sample_queries` pushes for `chunk`: the `depth` bits at `chunk * depth` of the
192-bit integer of the limbs. Nothing overflows where the bits lie in the 192. -/
theorem window_push {γ : Type} (it : core.ops.range.Range Std.Usize) (depth chunk : Std.Usize)
    (c0 c1 c2 : Std.U64) (result : alloc.vec.Vec Std.U64)
    (hd0 : 0 < depth.val) (hd : depth.val < 64) (hc : chunk.val * depth.val + depth.val ≤ 192)
    (hr : result.length < Usize.max) :
    ∃ r, (do
      let i ← chunk * depth
      let limb ← i / 64#usize
      let shift ← i % 64#usize
      let i1 ← Array.index_usize (Array.make 4#usize [c0, c1, c2, 0#u64]) limb
      let i2 ← lift (UScalar.cast .U128 i1)
      let i3 ← limb + 1#usize
      let i4 ← Array.index_usize (Array.make 4#usize [c0, c1, c2, 0#u64]) i3
      let i5 ← lift (UScalar.cast .U128 i4)
      let i6 ← i5 <<< 64#i32
      let i7 ← lift (i2 ||| i6)
      let window ← i7 >>> shift
      let i8 ← lift (UScalar.cast .U64 window)
      let i9 ← 1#u64 <<< depth
      let i10 ← i9 - 1#u64
      let i11 ← lift (i8 &&& i10)
      let result1 ← alloc.vec.Vec.push result i11
      (ok (ControlFlow.cont (it, result1)) :
        RustM (ControlFlow (core.ops.range.Range Std.Usize × alloc.vec.Vec Std.U64) γ))) =
        ok (ControlFlow.cont (it, r)) ∧
      ∃ x : Std.U64, r.val = result.val ++ [x] ∧
        x.val = ((c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) >>>
          (chunk.val * depth.val)) % 2 ^ depth.val := by
  apply cont_of_spec
  step*
  · have h9 : i9.val = 2 ^ depth.val := by
      rw [i9_post, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right Nat.one_lt_two hd; scalar_tac)
    have := Nat.one_le_two_pow (n := depth.val)
    scalar_tac
  · obtain ⟨r, hr, hv⟩ := Loops.vec_push result i11 hr
    simp only [hr, Aeneas.Std.bind_ok]
    refine (WP.spec_ok _).2 ⟨r, rfl, i11, hv, ?_⟩
    have h9 : i9.val = 2 ^ depth.val := by
      rw [i9_post, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right Nat.one_lt_two hd; scalar_tac)
    have hl : limb.val ≤ 2 := by omega
    have h2 : i2.val = [c0.val, c1.val, c2.val, 0][limb.val]! := by
      have h1 : i1.val = [c0.val, c1.val, c2.val, 0][limb.val]! := by
        rw [i1_post1]
        obtain h | h | h : limb.val = 0 ∨ limb.val = 1 ∨ limb.val = 2 := by omega
        all_goals simp [h, Array.make]
      rw [i2_post, ← h1]
      show (BitVec.setWidth 128 i1.bv).toNat = i1.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := i1.hBounds; scalar_tac)
    have h5 : i5.val = [c0.val, c1.val, c2.val, 0][limb.val + 1]! := by
      have h4 : i4.val = [c0.val, c1.val, c2.val, 0][limb.val + 1]! := by
        rw [i4_post1]
        obtain h | h | h : limb.val = 0 ∨ limb.val = 1 ∨ limb.val = 2 := by omega
        all_goals simp [i3_post, h, Array.make]
      rw [i5_post, ← h4]
      show (BitVec.setWidth 128 i4.bv).toNat = i4.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := i4.hBounds; scalar_tac)
    have h5lt : i5.val < 2 ^ 64 := by
      rw [i5_post]
      show (BitVec.setWidth 128 i4.bv).toNat < 2 ^ 64
      rw [BitVec.toNat_setWidth]
      exact lt_of_le_of_lt (Nat.mod_le _ _) i4.hBounds
    have h6 : i6.val = 2 ^ 64 * i5.val := by
      rw [i6_post, Nat.shiftLeft_eq, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have h2lt : i2.val < 2 ^ 64 := by
      rw [i2_post]
      show (BitVec.setWidth 128 i1.bv).toNat < 2 ^ 64
      rw [BitVec.toNat_setWidth]
      exact lt_of_le_of_lt (Nat.mod_le _ _) i1.hBounds
    have h7 : i7.val = i2.val + 2 ^ 64 * i5.val := by
      rw [i7_post]
      show (i2.bv ||| i6.bv).toNat = _
      rw [BitVec.toNat_or, show i6.bv.toNat = 2 ^ 64 * i5.val from h6, Nat.add_comm]
      rw [Nat.lor_comm]
      exact (Nat.two_pow_add_eq_or_of_lt h2lt _).symm
    have h8 : i8.val = window.val % 2 ^ 64 := by
      rw [i8_post]
      show (BitVec.setWidth 64 window.bv).toNat = _
      rw [BitVec.toNat_setWidth]
      rfl
    have h11 : i11.val = i8.val % 2 ^ depth.val := by
      rw [i11_post]
      show (i8.bv &&& i10.bv).toNat = _
      rw [BitVec.toNat_and, show i10.bv.toNat = 2 ^ depth.val - 1 by rw [← h9]; exact i10_post,
        Nat.and_two_pow_sub_one_eq_mod]
      rfl
    rw [h11, h8, window_post, h7, h2, h5, shift_post, limb_post, i_post]
    exact window_nat _ _ _ _ _ c0.hBounds c1.hBounds c2.hBounds hd0 hd hc

/-- The positions one sample gives: the first `n` windows of `depth` bits of `bits`. -/
def chunkOf (depth bits n : ℕ) : List ℕ :=
  (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth

/-- **The inner loop of `sample_queries`** pushes the first `e` windows of the sample's limbs. -/
theorem inner_loop (t1 : transcript.Transcript) (depth e : Std.Usize) (c0 c1 c2 : Std.U64)
    (result : alloc.vec.Vec Std.U64) (hd0 : 0 < depth.val) (hd : depth.val < 64)
    (he : e.val ≤ 192 / depth.val) (hr : result.length + e.val ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.U64,
      whir.sample_queries_loop0_loop0 { start := 0#usize, «end» := e } t1 depth result
          (Array.make 4#usize [c0, c1, c2, 0#u64]) =
        ok (t1.proof, t1.sponge, t1.read, t1.checked, r) ∧
      ∃ l : List Std.U64, r.val = result.val ++ l ∧
        toQueries l = chunkOf depth.val (c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) e.val := by
  unfold whir.sample_queries_loop0_loop0
  refine Field.range_loop_of _ e
    (fun r : alloc.vec.Vec Std.U64 ↦ (t1.proof, t1.sponge, t1.read, t1.checked, r))
    (fun i r ↦ ∃ l : List Std.U64, r.val = result.val ++ l ∧
      toQueries l = chunkOf depth.val (c0.val + 2 ^ 64 * c1.val + 2 ^ 128 * c2.val) i)
    ?_ ?_ 0#usize result (by scalar_tac) ⟨[], by simp, rfl⟩
  · intro i acc hi
    simp only [whir.sample_queries_loop0_loop0.body, Keccak256Proofs.range_next_ge i e hi,
      Aeneas.Std.bind_ok]
    rfl
  · rintro i acc hi ⟨l, hacc, hl⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    have hlen : l.length = i.val := by
      simpa [toQueries, chunkOf] using congrArg List.length hl
    have hc : i.val * depth.val + depth.val ≤ 192 := by
      have h1 : (i.val + 1) * depth.val ≤ 192 / depth.val * depth.val :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self 192 depth.val
      rw [Nat.succ_mul] at h1
      omega
    have hroom : acc.length < Usize.max := by
      have : acc.length = result.length + l.length := by
        show acc.val.length = result.val.length + l.length
        rw [hacc, List.length_append]
      omega
    obtain ⟨r, hpush, x, hr', hx⟩ :=
      window_push { start := i', «end» := e } depth i c0 c1 c2 acc hd0 hd hc hroom
    refine ⟨i', r, hi', ?_, l ++ [x], by rw [hr', hacc, List.append_assoc], ?_⟩
    · simp only [whir.sample_queries_loop0_loop0.body, hnext, Aeneas.Std.bind_ok]
      exact hpush
    · rw [hi']
      simp only [toQueries, chunkOf, List.map_append, List.range_succ, List.map_cons, List.map_nil]
      rw [hx]
      exact congrArg (· ++ _) hl

/-- `Transcript::sample` replaces the sponge only. -/
theorem sample_fields (t t' : transcript.Transcript) (c : field.E) (hwf : Transcript.WF t)
    (h : transcript.Transcript.sample t = ok (c, t')) :
    t'.proof = t.proof ∧ t'.read = t.read ∧ t'.checked = t.checked := by
  obtain ⟨c', s', hs, -⟩ := Sponge.sample_spec t.sponge hwf.sponge
  rw [transcript.Transcript.sample, hs, Aeneas.Std.bind_ok] at h
  simp at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- One turn of the outer loop. -/
theorem outer_unfold (depth count per_word : Std.Usize) (s : Slice Std.U8) (s1 : transcript.Sponge)
    (r : transcript.Read) (b : Bool) (result : alloc.vec.Vec Std.U64) :
    whir.sample_queries_loop0 s s1 r b depth count per_word result = (do
      let x ← whir.sample_queries_loop0.body depth count per_word s s1 r b result
      match x with
      | .cont (s2, s3, r1, b1, result1) =>
        whir.sample_queries_loop0 s2 s3 r1 b1 depth count per_word result1
      | .done y => ok y) := by
  rw [whir.sample_queries_loop0, loop.eq_def]
  refine congrArg _ (funext fun x ↦ ?_)
  rcases x with ⟨s2, s3, r1, b1, result1⟩ | y <;> rfl

/-- **The outer loop of `sample_queries`** runs the statement's `sampleQueriesAux` on the
positions still to draw, with any fuel that covers them. -/
theorem outer_loop (roots : List (Digest256 × Nat × Nat × Nat)) (depth count per_word : Std.Usize)
    (hd0 : 0 < depth.val) (hd : depth.val < 64) (hp : per_word.val = 192 / depth.val) :
    ∀ (fuel : ℕ) (t : transcript.Transcript) (result : alloc.vec.Vec Std.U64), Transcript.WF t →
      result.length ≤ count.val → count.val - result.length ≤ fuel →
      ∃ (q : alloc.vec.Vec Std.U64) (t' : transcript.Transcript),
        whir.sample_queries_loop0 t.proof t.sponge t.read t.checked depth count per_word result =
          ok (t'.proof, t'.sponge, t'.read, t'.checked, q) ∧ Transcript.WF t' ∧
        t'.checked = t.checked ∧ t'.read = t.read ∧ t'.proof = t.proof ∧
        (t.sponge.ground = none → t'.sponge.ground = none) ∧
        (result.length < count.val → t'.sponge.ground = none) ∧ q.length = count.val ∧
        ∃ l : List Std.U64, q.val = result.val ++ l ∧
          runV (sampleQueriesAux depth.val fuel (count.val - result.length)) (toVState roots t) =
            some (toQueries l, toVState roots t') := by
  have hdone : ∀ (t : transcript.Transcript) (result : alloc.vec.Vec Std.U64),
      result.length = count.val →
      whir.sample_queries_loop0 t.proof t.sponge t.read t.checked depth count per_word result =
        ok (t.proof, t.sponge, t.read, t.checked, result) := by
    intro t result hlen
    have hnot : ¬ Slice.len result < count := by scalar_tac
    rw [outer_unfold]
    simp only [whir.sample_queries_loop0.body, Library.vec_len, Aeneas.Std.bind_ok, hnot,
      ↓reduceIte]
  intro fuel
  induction fuel with
  | zero =>
    intro t result hwf hle hfuel
    have hlen : result.length = count.val := by omega
    refine ⟨result, t, hdone t result hlen, hwf, rfl, rfl, rfl, id, by omega, hlen, [], by simp, ?_⟩
    rw [sampleQueriesAux]
    exact runV_ret _ _
  | succ fuel ih =>
    intro t result hwf hle hfuel
    by_cases hlen : result.length = count.val
    · refine ⟨result, t, hdone t result hlen, hwf, rfl, rfl, rfl, id, by omega, hlen, [], by simp,
        ?_⟩
      rw [sampleQueriesAux, ite_eq_left (by omega)]
      exact runV_ret _ _
    · have hlt : Slice.len result < count := by scalar_tac
      obtain ⟨c, t1, hsample, hwf1, hchk1, hg1, hrun1⟩ := Transcript.sample_spec roots t hwf
      obtain ⟨hproof1, hread1, -⟩ := sample_fields t t1 c hwf hsample
      obtain ⟨rem, hrem, hremv⟩ := Field.usize_sub count (Slice.len result) (by scalar_tac)
      obtain ⟨n, hn, hnv⟩ := usize_min per_word rem
      have hnv' : n.val = min (192 / depth.val) (count.val - result.length) := by
        rw [hnv, hp, hremv]; rfl
      have hpos : 3 ≤ 192 / depth.val := (Nat.le_div_iff_mul_le hd0).2 (by omega)
      obtain ⟨r, hinner, l, hr, hl⟩ := inner_loop t1 depth n c.c0 c.c1 c.c2 result hd0 hd
        (by omega) (by scalar_tac)
      have hllen : l.length = n.val := by
        simpa [toQueries, chunkOf] using congrArg List.length hl
      have hrlen : r.length = result.length + n.val := by
        show r.val.length = result.val.length + n.val
        rw [hr, List.length_append, hllen]
      obtain ⟨q, t', hloop, hwf', hchk', hread', hproof', hg', -, hq, l', hq', hrun'⟩ :=
        ih t1 r hwf1 (by omega) (by omega)
      refine ⟨q, t', ?_, hwf', hchk'.trans hchk1, hread'.trans hread1, hproof'.trans hproof1,
        fun _ ↦ hg' hg1, fun _ ↦ hg' hg1, hq, l ++ l', by rw [hq', hr, List.append_assoc], ?_⟩
      · rw [outer_unfold]
        simp only [whir.sample_queries_loop0.body, Library.vec_len, Aeneas.Std.bind_ok, hlt,
          ↓reduceIte, hsample, hrem, hn]
        refine (bind_of_eq (v := ControlFlow.cont (t1.proof, t1.sponge, t1.read, t1.checked, r))
          ?_ _).trans hloop
        exact bind_of_eq hinner _
      · have hrest : count.val - result.length - min (192 / depth.val) (count.val - result.length) =
            count.val - r.length := by omega
        have hl' : toQueries (l ++ l') = chunkOf depth.val (eToNat (toE c))
            (min (192 / depth.val) (count.val - result.length)) ++ toQueries l' := by
          rw [toQueries, List.map_append, ← hnv']
          exact congrArg (· ++ _) hl
        rw [sampleQueriesAux, ite_eq_right (by omega), runV_bind, hrun1, Option.bind_some, hl']
        dsimp only
        rw [runV_bind, hrest, hrun', Option.bind_some]
        exact runV_ret _ _

end VerifierProofs.Whir.Queries

namespace VerifierProofs.Whir

/-- **`sample_queries`** runs the statement's `sampleQueries`. The Rust divides by `depth` and
shifts a `u64` by it, so `0 < depth < 64`. -/
theorem sample_queries_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (depth count : Std.Usize) (h : Transcript.WF t)
    (hd : 0 < depth.val) (hd' : depth.val < 64) :
    ∃ q t', whir.sample_queries t depth count = ok (q, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.read = t.read ∧ t'.proof = t.proof ∧
      (t.sponge.ground = none → t'.sponge.ground = none) ∧
      (0 < count.val → t'.sponge.ground = none) ∧ q.length = count.val ∧
      runV (sampleQueries depth.val count.val) (toVState roots t) =
        some (toQueries q.val, toVState roots t') := by
  have hper : (192#usize / depth) ⦃ z => z.val = 192 / depth.val ⦄ := by step*
  obtain ⟨per_word, hper, hperv⟩ := Keccak256Proofs.Permutation.exists_of_spec hper
  obtain ⟨result, hnew, hnil⟩ := Loops.vec_new Std.U64
  have hlen0 : result.length = 0 := by
    show result.val.length = 0
    rw [hnil]; rfl
  obtain ⟨q, t', hloop, hwf', hchk, hread, hproof, hg, hg', hq, l, hql, hrun⟩ :=
    Queries.outer_loop roots depth count per_word hd hd' hperv count.val t result h (by omega)
      (by omega)
  refine ⟨q, t', ?_, hwf', hchk, hread, hproof, hg, fun hc ↦ hg' (by omega), hq, ?_⟩
  · rw [whir.sample_queries]
    simp only [hper, alloc.vec.Vec.with_capacity, hnew, hloop, Aeneas.Std.bind_ok]
    rfl
  · have hq' : q.val = l := by rw [hql, hnil, List.nil_append]
    rw [hq', sampleQueries]
    rw [hlen0, Nat.sub_zero] at hrun
    exact hrun


end VerifierProofs.Whir
