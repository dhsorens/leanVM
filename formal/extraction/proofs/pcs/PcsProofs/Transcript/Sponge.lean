import PcsProofs.Run
import PcsProofs.GrindSpec
import PcsProofs.Field
import VerifierProofs.Transcript

/-!
# The prover's sponge

`FiatShamirState`'s `duplex`, `absorb` and `sample` (`crates/fiat_shamir_prover/src/lib.rs`), as
extracted, against the statement's duplex sponge (`formal/Statement/Verifier/Transcript.lean`)
over Keccak-f[1600], on the sponge the Rust one stands for (`FsIs`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm lane toState)
open fiat_shamir_prover fiat_shamir_prover.transcript

namespace PcsProofs.Transcript.Sponge

theorem pure_eq_ok {α : Type} (x : α) : (pure x : RustM α) = ok x := rfl

/-- The rate is sixteen lanes. -/
theorem rate_lanes : RATE_LANES = ok 16#usize := by
  have h : RATE_LANES ⦃ r => r.val = 16 ⦄ := by
    unfold RATE_LANES
    simp only [verifier.transcript.RATE_SCALARS]
    rw [pure_eq_ok, Aeneas.Std.bind_ok]
    step*
  obtain ⟨r, hr, hv⟩ := Keccak256Proofs.Permutation.exists_of_spec h
  rw [hr]
  exact congrArg ok (UScalar.eq_of_val_eq hv)

/-- The next permutation's input, lane by lane. -/
theorem input_lane {sp : Sponge} {a : Array Std.U64 25#usize} (h : duplexInput sp = toState a)
    (k : ℕ) (hk : k < 25) :
    lane a.val[k]! =
      if k < 16 then (pendingLanes sp.pending).getD k 0 else Keccak.lane sp.state k := by
  rw [← VerifierProofs.Hash.lane_toState a k hk, ← h]
  simp [duplexInput, Keccak.lane, hk]

/-- The next permutation's input, from its lanes. -/
theorem input_of (sp : Sponge) (a : Array Std.U64 25#usize)
    (h : ∀ k, k < 25 → lane a.val[k]! =
      if k < 16 then (pendingLanes sp.pending).getD k 0 else Keccak.lane sp.state k) :
    duplexInput sp = toState a := by
  unfold toState duplexInput
  congr 1
  funext i
  exact (h i.val i.isLt).symm

@[local step] private theorem keccak_f_step (a : Array Std.U64 25#usize) :
    keccak256.keccak_f a ⦃ a' => toState a' = keccakF1600 (toState a) ⦄ :=
  Keccak256Proofs.spec_of_exists (Keccak256Proofs.keccak_f_eq a)

@[local step] private theorem from_limbs_step (c0 c1 c2 : Std.U64) :
    stable_primitives.field.gf2_64x3.F192.Insts.Fiat_shamir_proverScalar.from_limbs
      (Array.make 3#usize [c0, c1, c2]) ⦃ c => c = ⟨c0, c1, c2⟩ ⦄ :=
  Keccak256Proofs.spec_of_exists ⟨_, Field.from_limbs_spec c0 c1 c2, rfl⟩

@[local step] private theorem index_mut_range_to_step (a : Array Std.U64 25#usize) (e : Std.Usize)
    (he : e.val ≤ 25) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U64))
      a { «end» := e } ⦃ r => r.1.val = a.val.take e.val ∧
        ∀ t : Slice Std.U64, (r.2 t).val = a.val.setSlice! 0 t.val ⦄ := by
  obtain ⟨s, back, h1, h2, h3⟩ := Keccak256Proofs.array_index_mut_range_to a e he
  exact Keccak256Proofs.spec_of_exists ⟨_, h1, h2, h3⟩

@[local step] private theorem fill_step_spec (s : Slice Std.U64) (v : Std.U64) :
    core.slice.Slice.fill core.U64.Insts.CoreCloneClone s v
      ⦃ r => r.val = List.replicate s.length v ⦄ :=
  Keccak256Proofs.spec_of_exists (VerifierProofs.Transcript.Duplex.slice_fill_u64 s v)

/-! ## `duplex` -/

/-- **`duplex` is the statement's**: the permutation of the waiting scalars over the capacity,
and the challenge its output gives. It keeps the ground challenge, and nothing waits after it. -/
theorem duplex_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) :
    ∃ c fs', FiatShamirState.duplex scalar fs = ok (c, fs') ∧
      FsIs fs' (Id.run (duplex perm sp)) ∧
      toE c = challengeOf (Id.run (duplex perm sp)).state ∧ fs'.ground = fs.ground ∧
      fs'.n_pending = 0#usize := by
  have key : FiatShamirState.duplex scalar fs ⦃ r =>
      FsIs r.2 (Id.run (duplex perm sp)) ∧
      toE r.1 = challengeOf (Id.run (duplex perm sp)).state ∧ r.2.ground = fs.ground ∧
      r.2.n_pending = 0#usize ⦄ := by
    unfold FiatShamirState.duplex
    rw [rate_lanes]
    step*
    have hs : toState s = (Id.run (duplex perm sp)).state := by
      rw [s_post, ← h.input]
      rfl
    have hl : ∀ k, k < 25 → Keccak.lane (Id.run (duplex perm sp)).state k = lane s.val[k]! :=
      fun k hk ↦ by rw [← hs, VerifierProofs.Hash.lane_toState s k hk]
    have hs2 : s2.val = List.replicate 16 0#u64 := by
      rw [s2_post]
      show List.replicate s1.val.length _ = _
      rw [s1_post, List.length_take, s.property]
      rfl
    refine ⟨⟨input_of _ _ fun k hk ↦ ?_, rfl, by simp [VerifierProofs.Transcript.Duplex.duplex_run],
      (congrArg Sponge.ground (VerifierProofs.Transcript.Duplex.duplex_run sp)).trans h.ground⟩, ?_⟩
    · show lane (index_mut_back s2).val[k]! = _
      rw [s1_post1, hs2]
      by_cases h16 : k < 16
      · rw [ite_eq_left h16, List.getElem!_setSlice!_middle _ _ _ _
          ⟨by omega, by simpa using h16, by rw [s.property]; scalar_tac⟩, Nat.sub_zero,
          getElem!_pos _ _ (by rw [List.length_replicate]; exact h16), List.getElem_replicate]
        simp [VerifierProofs.Transcript.Duplex.duplex_run, pendingLanes]
        rfl
      · rw [ite_eq_right h16, List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), hl k hk]
    · have e2 : lane i2 = lane i ^^^ lane i1 := congrArg UInt64.ofBitVec i2_post1
      have e4 : lane i4 = lane i3 ^^^ lane i1 := congrArg UInt64.ofBitVec i4_post1
      have h0 : Keccak.lane (Id.run (duplex perm sp)).state 0 = lane i := by
        rw [hl 0 (by decide), i_post1, getElem!_pos s.val 0 i_post]
      have h1 : Keccak.lane (Id.run (duplex perm sp)).state 1 = lane i3 := by
        rw [hl 1 (by decide), i3_post1, getElem!_pos s.val 1 i3_post]
      have h2 : Keccak.lane (Id.run (duplex perm sp)).state 2 = lane i5 := by
        rw [hl 2 (by decide), i5_post1, getElem!_pos s.val 2 i5_post]
      have h3 : Keccak.lane (Id.run (duplex perm sp)).state 3 = lane i1 := by
        rw [hl 3 (by decide), i1_post1, getElem!_pos s.val 3 i1_post]
      rw [out_post]
      show (⟨⟨lane i2⟩, ⟨lane i4⟩, ⟨lane i5⟩⟩ : E) = _
      rw [e2, e4, ← h0, ← h1, ← h2, ← h3]
      rfl
  obtain ⟨⟨c, fs'⟩, hr, hp⟩ := Keccak256Proofs.Permutation.exists_of_spec key
  exact ⟨c, fs', hr, hp⟩

/-! ## `absorb` -/

theorem pendingLanes_length (p : List (E × ℕ)) : (pendingLanes p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pendingLanes, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The lanes of the waiting scalars, one more waiting. -/
theorem pendingLanes_push (p : List (E × ℕ)) (x : F192) (tag : Std.U64) :
    pendingLanes (p ++ [(toE x, tag.val)]) =
      pendingLanes p ++ [lane x.c0, lane x.c1, lane x.c2, lane tag] := by
  unfold pendingLanes
  rw [List.flatMap_append, List.flatMap_singleton]
  congr 1
  exact congrArg (fun t ↦ [lane x.c0, lane x.c1, lane x.c2, t])
    (VerifierProofs.Transcript.Duplex.lane_tag tag)

/-- **A scalar written after the waiting ones**: the Rust state with the scalar's three limbs and
its tag at lanes `4n` to `4n + 3` stands for the statement's sponge with the scalar waiting. -/
theorem push_is (fs : FS) (sp sp' : Sponge) (h : FsIs fs sp) (hn : fs.n_pending.val < 4) (x : F192)
    (tag : Std.U64) (a : Array Std.U64 25#usize) (n : Std.Usize)
    (ha : a.val = fs.state.val.setSlice! (4 * fs.n_pending.val) [x.c0, x.c1, x.c2, tag])
    (hn' : n.val = fs.n_pending.val + 1) (hstate : sp'.state = sp.state)
    (hpending : sp'.pending = sp.pending ++ [(toE x, tag.val)]) (hground : sp'.ground = sp.ground) :
    FsIs { fs with state := a, n_pending := n } sp' := by
  have hp := h.pending
  have hL := pendingLanes_length sp.pending
  refine ⟨input_of _ _ fun k hk ↦ ?_, by simp [hpending, hp, hn'],
    by simp [hpending, rateScalars]; omega, hground.trans h.ground⟩
  have hk0 := input_lane h.input k hk
  show lane a.val[k]! = _
  rw [hpending, hstate, pendingLanes_push, ha]
  by_cases h1 : k < 4 * fs.n_pending.val
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ h1, hk0, ite_eq_left (by omega),
      ite_eq_left (by omega), List.getD_append _ _ _ _ (by omega)]
  · by_cases h2 : k < 4 * fs.n_pending.val + 4
    · rw [List.getElem!_setSlice!_middle _ _ _ _
        ⟨by omega, by simp; omega, by rw [fs.state.property]; scalar_tac⟩,
        ite_eq_left (by omega), List.getD_append_right _ _ _ _ (by omega), hL, hp]
      obtain ⟨j, rfl⟩ : ∃ j, k = 4 * fs.n_pending.val + j := ⟨k - 4 * fs.n_pending.val, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have hj : j < 4 := by omega
      interval_cases j <;> rfl
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), hk0]
      by_cases h16 : k < 16
      · rw [ite_eq_left h16, ite_eq_left h16, List.getD_eq_default _ _ (by omega),
          List.getD_eq_default _ _ (by simp; omega)]
      · rw [ite_eq_right h16, ite_eq_right h16]

@[local step] private theorem to_limbs_step (x : F192) :
    stable_primitives.field.gf2_64x3.F192.Insts.Fiat_shamir_proverScalar.to_limbs x
      ⦃ a => a = Array.make 3#usize [x.c0, x.c1, x.c2] ⦄ :=
  Keccak256Proofs.spec_of_exists ⟨_, Field.to_limbs_spec x, rfl⟩

@[local step] private theorem index_mut_range_step (a : Array Std.U64 25#usize) (b e : Std.Usize)
    (h : b.val ≤ e.val) (he : e.val ≤ 25) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U64))
      a { start := b, «end» := e } ⦃ r => r.1.val = List.slice b.val e.val a.val ∧
        ∀ t : Slice Std.U64, (r.2 t).val = a.val.setSlice! b.val t.val ⦄ := by
  obtain ⟨s, back, h1, h2, h3⟩ := Keccak256Proofs.array_index_mut_range a b e h he
  exact Keccak256Proofs.spec_of_exists ⟨_, h1, h2, h3⟩

@[local step] private theorem copy_from_slice_step (d s : Slice Std.U64) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice core.U64.Insts.CoreMarkerCopy d s ⦃ r => r = s ⦄ :=
  Keccak256Proofs.spec_of_exists
    ⟨_, VerifierProofs.Transcript.Duplex.copy_from_slice_u64 d s h, rfl⟩

@[local step] private theorem as_slice_step {α : Type} {N : Std.Usize} (a : Array α N) :
    core.array.Array.as_slice a ⦃ s => s.val = a.val ⦄ :=
  Keccak256Proofs.spec_of_exists (Keccak256Proofs.array_as_slice a)

/-- **`absorb` is the statement's**, where no ground challenge waits. -/
theorem absorb_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) (hg : fs.ground = none) (x : F192)
    (tag : Std.U64) :
    ∃ fs', FiatShamirState.absorb scalar fs x tag = ok fs' ∧
      FsIs fs' (Id.run (absorb perm sp (toE x) tag.val)) ∧ fs'.ground = none := by
  have hrate : verifier.transcript.RATE_SCALARS = 4#usize := by
    simp [verifier.transcript.RATE_SCALARS]
  have key : FiatShamirState.absorb scalar fs x tag ⦃ fs' =>
      FsIs fs' (Id.run (absorb perm sp (toE x) tag.val)) ∧ fs'.ground = none ⦄ := by
    unfold FiatShamirState.absorb
    simp only [core.option.Option.is_none, core.option.Option.is_some, hg, hrate, pure_eq_ok,
      Aeneas.Std.bind_ok, decide_true, massert, ↓reduceIte]
    by_cases hn : fs.n_pending = 4#usize
    · rw [ite_eq_left hn]
      have hn4 : sp.pending.length = 4 := by rw [h.pending, hn]; rfl
      obtain ⟨c, fs1, hd, his, -, hg1, hn1⟩ := duplex_spec fs sp h
      rw [hd]
      simp only [Aeneas.Std.bind_ok]
      have hn0 : fs1.n_pending.val = 0 := by rw [hn1]; rfl
      step*
      · show s.val.length = s1.val.length
        rw [s_post, s1_post]
        simp [List.slice]
        omega
      · refine ⟨?_, hg1.trans hg⟩
        rw [VerifierProofs.Transcript.Duplex.absorb_run_full sp _ _ hn4]
        rw [VerifierProofs.Transcript.Duplex.duplex_run] at his
        refine push_is fs1 _ _ his (by omega) x tag _ i3 ?_ i3_post rfl rfl rfl
        subst a_post
        rw [s_post1 s2, s2_post, s1_post, i1_post, c0_post1, c1_post1, c2_post1]
        rfl
    · rw [ite_eq_right hn, Aeneas.Std.bind_ok]
      have hn4 : fs.n_pending.val ≠ 4 := fun h ↦ hn (UScalar.eq_of_val_eq h)
      have hroom := h.room
      have hp := h.pending
      simp only [rateScalars] at hroom
      step*
      · show s.val.length = s1.val.length
        rw [s_post, s1_post]
        simp [List.slice]
        omega
      · refine ⟨?_, hg⟩
        rw [VerifierProofs.Transcript.Duplex.absorb_run_room sp _ _ (by omega)]
        refine push_is fs sp _ h (by omega) x tag _ i3 ?_ i3_post rfl rfl rfl
        subst a_post
        rw [s_post1 s2, s2_post, s1_post, i1_post, c0_post1, c1_post1, c2_post1]
        rfl
  exact Keccak256Proofs.Permutation.exists_of_spec key

/-! ## `sample` -/

/-- **`sample` is the statement's `squeeze`**: the ground challenge if one waits, else a
permutation's. No ground challenge waits after it. -/
theorem sample_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) :
    ∃ c fs', FiatShamirState.sample scalar fs = ok (c, fs') ∧
      FsIs fs' (Id.run (squeeze perm sp)).2 ∧ toE c = (Id.run (squeeze perm sp)).1 ∧
      fs'.ground = none := by
  cases hg : fs.ground with
  | none =>
    have hs : ({ fs with ground := none } : FS) = fs := by rw [← hg]
    have hsg : sp.ground = none := by rw [h.ground, hg]; rfl
    obtain ⟨c, fs', hd, his, hc, hg', -⟩ := duplex_spec fs sp h
    refine ⟨c, fs', ?_, ?_, ?_, hg'.trans hg⟩
    · unfold FiatShamirState.sample
      simp only [core.option.Option.take, Aeneas.Std.core.option.Option.take, hg,
        Aeneas.Std.bind_ok]
      show FiatShamirState.duplex scalar { fs with ground := none } = _
      rw [hs]
      exact hd
    · rw [VerifierProofs.Transcript.Duplex.squeeze_none_of perm sp hsg]
      exact his
    · rw [VerifierProofs.Transcript.Duplex.squeeze_none_of perm sp hsg]
      exact hc
  | some c =>
    have hsg : sp.ground = some (toE c) := by rw [h.ground, hg]; rfl
    refine ⟨c, { fs with ground := none }, ?_, ?_, ?_, rfl⟩
    · unfold FiatShamirState.sample
      simp only [core.option.Option.take, Aeneas.Std.core.option.Option.take, hg,
        Aeneas.Std.bind_ok]
      rfl
    · rw [VerifierProofs.Transcript.Duplex.squeeze_some sp _ hsg]
      exact ⟨h.input, h.pending, h.room, rfl⟩
    · rw [VerifierProofs.Transcript.Duplex.squeeze_some sp _ hsg]

end PcsProofs.Transcript.Sponge
