import VerifierProofs.Transcript.ReadsLemmas

/-!
# Reading and sampling

`Transcript`'s functions of `crates/verifier/src/transcript.rs` that read from the front of the
proof, sample, and end the proof, as extracted, against the statement's run
(`formal/Statement/Verifier/Transcript.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (sumE sumcheckRoundPoly polyEval)
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

namespace Transcript.Reads

@[simp] theorem runV_ret {α : Type} (a : α) (s : VerifierProgramState) :
    runV (.ret a) s = some (a, s) := rfl

@[simp] theorem runV_fail {α : Type} (s : VerifierProgramState) :
    runV (.fail : VerifierProgram α) s = none := rfl

/-- The run of a program then another: the first's, then the second's from the state it leaves. -/
theorem runV_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (s : VerifierProgramState) :
    runV (p >>= f) s = (runV p s).bind fun r ↦ runV (f r.1) r.2 := by
  show runV (p.bind f) s = _
  induction p generalizing s with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [VerifierProgram.bind, runV, LeanVM.Protocol.Compile.run] at ih ⊢
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g <;>
      first | rfl | exact ih _ _
  | sample k ih =>
    simp only [VerifierProgram.bind, runV, LeanVM.Protocol.Compile.run] at ih ⊢
    exact ih _ _
  | grind bits k ih =>
    simp only [VerifierProgram.bind, runV, LeanVM.Protocol.Compile.run] at ih ⊢
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g <;>
      simp only [Id.run, Bind.bind, Pure.pure, Option.bind_none] at ih ⊢
    split
    · exact ih _
    · simp only [Option.bind_none]
  | commit h w r k ih =>
    simp only [VerifierProgram.bind, runV, LeanVM.Protocol.Compile.run] at ih ⊢
    rcases takeDigest s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g <;>
      first | rfl | exact ih _
  | query i ps k ih =>
    simp only [VerifierProgram.bind, runV, LeanVM.Protocol.Compile.run] at ih ⊢
    rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp only [Id.run, Pure.pure, Option.bind_none]
    simp only [Id.run, Bind.bind, Pure.pure] at ih ⊢
    split
    · exact ih _ _
    · rfl

/-- A grind's challenge waits in the statement's state exactly when it does in the Rust sponge. -/
theorem toVState_ground (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) :
    (toVState roots t).sponge.ground = none ↔ t.sponge.ground = none := by
  simp [toVState, toSponge]

/-- `Read::default`: nothing read. -/
theorem read_default_spec :
    ∃ r, transcript.Read.Insts.CoreDefaultDefault.default = ok r ∧ toRead r = {} := by
  refine ⟨⟨Slice.new _, Slice.new _⟩, ?_, rfl⟩
  unfold transcript.Read.Insts.CoreDefaultDefault.default
  refine (Keccak256Proofs.bind_of_eq (vec_default_eq _) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (vec_default_eq _) _).trans rfl

/-- **`Transcript::new`**: the state the statement's `runProof` starts from, on the seed
`keccakF1600 (seedInput iv publicInput)` (`spongeSeedWith`). -/
theorem new_spec (proof : Slice Std.U8) (iv publicInput : hash.Digest) (checked : Bool) :
    ∃ t, transcript.Transcript.new proof iv publicInput checked = ok t ∧ Transcript.WF t ∧
      t.checked = checked ∧
      toVState [] t = ⟨⟨keccakF1600 (seedInput (toDigest iv) (toDigest publicInput)), [], none⟩,
        bytes proof.val, [], {}⟩ := by
  obtain ⟨s, hs, hwf, hsp⟩ := Duplex.new_spec iv publicInput
  obtain ⟨r, hr, hrd⟩ := read_default_spec
  refine ⟨{ proof, sponge := s, read := r, checked }, ?_, ⟨hwf, ?_⟩, rfl, ?_⟩
  · unfold transcript.Transcript.new
    refine (Keccak256Proofs.bind_of_eq hs _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hr _).trans rfl
  · have : r.scalars.val = [] := by
      have := congrArg Read.scalars hrd
      simpa [toRead] using this
    have hl : r.scalars.length = 0 := by simp [this]
    have := proof.property
    simp only [hl]
    scalar_tac
  · simp only [toVState, hsp, hrd]

/-- `Transcript::checked`. -/
theorem checked_spec (t : transcript.Transcript) :
    transcript.Transcript.impl.checked t = ok t.checked := rfl

/-- `Transcript::scalars_read`: how many scalars the statement's state has read. -/
theorem scalars_read_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) :
    ∃ n, transcript.Transcript.scalars_read t = ok n ∧
      n.val = (toVState roots t).read.scalars.length := by
  refine ⟨_, rfl, ?_⟩
  simp [toVState, toRead]

/-- **`Transcript::bytes`**: the statement's `takeBytes`, from the front. -/
theorem bytes_spec (N : Std.Usize) (t : transcript.Transcript) :
    ∃ r t', transcript.Transcript.bytes N t = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok a => takeBytes N.val (bytes t.proof.val) = some (bytes a.val, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeBytes N.val (bytes t.proof.val) = none := by
  unfold transcript.Transcript.bytes core.slice.Slice.split_first_chunk
  by_cases h : N.val ≤ t.proof.val.length
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine ⟨.Ok (Array.make N (List.take N.val t.proof.val) (by simp; scalar_tac)),
      { t with proof := t.proof.drop N }, by simp [ok_or_some, branch_ok], rfl, rfl, rfl, ?_⟩
    simp [takeBytes, bytes, h]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine ⟨.Err .ProofExhausted, t, by simp [ok_or_none, branch_err, from_residual_err],
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp [takeBytes, bytes]
    omega

/-- **`Transcript::word`**: the statement's `takeWord`. -/
theorem word_spec (t : transcript.Transcript) :
    ∃ r t', transcript.Transcript.word t = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok w => takeWord (bytes t.proof.val) = some (toK w, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeWord (bytes t.proof.val) = none := by
  obtain ⟨r, t', hb, hs, hr, hc, hm⟩ := bytes_spec 8#usize t
  have h8 : (8#usize).val = 8 := rfl
  rw [h8] at hm
  unfold transcript.Transcript.word
  rcases r with a | e
  · refine ⟨.Ok (Aeneas.Std.core.num.U64.from_le_bytes a), t', ?_, hs, hr, hc, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq hb _).trans ?_
      simp [branch_ok, core.num.U64.from_le_bytes, rust_primitives.arithmetic.from_le_bytes_u64]
    · simp only at hm ⊢
      simp only [takeWord, hm, Option.map_some, toK_from_le_bytes]
  · obtain ⟨rfl, rfl, hm⟩ := hm
    refine ⟨.Err .ProofExhausted, t', ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq hb _).trans ?_
      simp [branch_err, from_residual_err]
    · simp [takeWord, hm]

/-- **`Transcript::back`**: the statement's `takeBytesBack`, from the back. -/
theorem back_spec (t : transcript.Transcript) (n : Std.Usize) :
    ∃ r t', transcript.Transcript.back t n = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok token =>
        takeBytesBack n.val (bytes t.proof.val) = some (bytes token.val, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeBytesBack n.val (bytes t.proof.val) = none := by
  unfold transcript.Transcript.back
  have hlen : core.slice.Slice.len t.proof = ok t.proof.len := rfl
  refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
    rw [Keccak256Proofs.bind_of_eq hlen])).mpr ?_
  by_cases h : n.val ≤ t.proof.val.length
  · obtain ⟨z, hz, hzv⟩ := checked_sub_le t.proof.len n (by simpa using h)
    obtain ⟨a, b, hab, ha, hb⟩ := split_at_eq t.proof z (by rw [hzv]; simp)
    refine ⟨.Ok b, { t with proof := a }, ?_, rfl, rfl, rfl, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq hz _).trans ?_
      simp [ok_or_some, branch_ok, hab]
    · simp [takeBytesBack, h, ha, hb, hzv, bytes]
  · obtain hz := checked_sub_gt t.proof.len n (by simp; omega)
    refine ⟨.Err .ProofExhausted, t, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq hz _).trans ?_
      simp [ok_or_none, branch_err, from_residual_err]
    · simp [takeBytesBack]
      omega

/-- **`Transcript::next`**: the statement's `takeScalar`, the scalar recorded and not absorbed. -/
theorem next_spec (t : transcript.Transcript) (h : Transcript.WF t) :
    ∃ r t', transcript.Transcript.next t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.sponge = t.sponge ∧ t'.checked = t.checked ∧
      t'.read.openings = t.read.openings ∧
      match r with
      | .Ok x => takeScalar (bytes t.proof.val) = some (toE x, bytes t'.proof.val) ∧
          t'.read.scalars.val = t.read.scalars.val ++ [x]
      | .Err e => e = .ProofExhausted ∧ t'.read = t.read ∧
          takeScalar (bytes t.proof.val) = none := by
  unfold transcript.Transcript.next
  obtain ⟨r1, t1, hw1, hs1, hr1, hc1, hm1⟩ := word_spec t
  refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
    rw [Keccak256Proofs.bind_of_eq hw1])).mpr ?_
  rcases r1 with w1 | e
  swap
  · obtain ⟨rfl, rfl, hm1⟩ := hm1
    refine ⟨.Err .ProofExhausted, t1, by simp [branch_err, from_residual_err], h, rfl, rfl, rfl,
      rfl, rfl, ?_⟩
    simp [takeScalar, hm1]
  simp only at hm1
  have hl1 := takeWord_length hm1
  obtain ⟨r2, t2, hw2, hs2, hr2, hc2, hm2⟩ := word_spec t1
  rcases r2 with w2 | e
  swap
  · obtain ⟨rfl, rfl, hm2⟩ := hm2
    refine ⟨.Err .ProofExhausted, t2, by simp [branch_ok, hw2, branch_err, from_residual_err],
      ⟨hs1 ▸ h.sponge, ?_⟩, hs1, hc1, by rw [hr1], rfl, hr1, ?_⟩
    · have := h.scalars
      simp only [Keccak256Proofs.bytes_length] at hl1
      rw [hr1]
      scalar_tac
    · simp [takeScalar, hm1, hm2]
  simp only at hm2
  have hl2 := takeWord_length hm2
  obtain ⟨r3, t3, hw3, hs3, hr3, hc3, hm3⟩ := word_spec t2
  simp only [Keccak256Proofs.bytes_length] at hl1 hl2
  have hsc := h.scalars
  rcases r3 with w3 | e
  swap
  · obtain ⟨rfl, rfl, hm3⟩ := hm3
    refine ⟨.Err .ProofExhausted, t3,
      by simp [branch_ok, hw2, hw3, branch_err, from_residual_err],
      ⟨hs2 ▸ hs1 ▸ h.sponge, ?_⟩, hs2.trans hs1, hc2.trans hc1, by rw [hr2, hr1], rfl,
      hr2.trans hr1, ?_⟩
    · rw [hr2, hr1]
      scalar_tac
    · simp [takeScalar, hm1, hm2, hm3]
  simp only at hm3
  have hl3 := takeWord_length hm3
  simp only [Keccak256Proofs.bytes_length] at hl3
  obtain ⟨x, hx, hxe⟩ := E.new_spec w1 w2 w3
  have hrd : t3.read = t.read := hr3.trans (hr2.trans hr1)
  obtain ⟨v, hv, hvv⟩ := vec_push_eq t3.read.scalars x (by rw [hrd]; scalar_tac)
  refine ⟨.Ok x, { t3 with read := { t3.read with scalars := v } },
    by simp [branch_ok, hw2, hw3, hx, hv],
    ⟨hs3 ▸ hs2 ▸ hs1 ▸ h.sponge, ?_⟩, hs3.trans (hs2.trans hs1), hc3.trans (hc2.trans hc1),
    by rw [hrd], ?_, by rw [hvv, hrd]⟩
  · have hvl : v.length = t.read.scalars.length + 1 := by
      simp [Slice.length, hvv, hrd]
    simp only [hvl]
    scalar_tac
  · simp [takeScalar, hm1, hm2, hm3, hxe, toK]

/-- The run of `sampleChallenge`: one squeeze. -/
theorem runV_sample (s : VerifierProgramState) :
    runV VerifierProgram.sampleChallenge s =
      some ((Id.run (squeeze perm s.sponge)).1,
        { s with sponge := (Id.run (squeeze perm s.sponge)).2 }) := rfl

/-- The run of `readScalar` where a scalar is there and no grind's challenge waits. -/
theorem runV_read {s : VerifierProgramState} {x : E} {rest : Bytes}
    (h : takeScalar s.proof = some (x, rest)) (hg : s.sponge.ground = none) :
    runV VerifierProgram.readScalar s =
      some (x, ⟨Id.run (absorb perm s.sponge x dsObserve), rest, s.roots,
        ⟨s.read.scalars ++ [x], s.read.openings⟩⟩) := by
  simp only [runV, VerifierProgram.readScalar, LeanVM.Protocol.Compile.run, h, hg]
  rfl

/-- The run of `readScalar` where the bytes run out. -/
theorem runV_read_none {s : VerifierProgramState} (h : takeScalar s.proof = none) :
    runV VerifierProgram.readScalar s = none := by
  simp only [runV, VerifierProgram.readScalar, LeanVM.Protocol.Compile.run, h]
  rfl

/-- **`Transcript::sample`** runs the statement's `sampleChallenge`. -/
theorem sample_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (h : Transcript.WF t) :
    ∃ c t', transcript.Transcript.sample t = ok (c, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      runV VerifierProgram.sampleChallenge (toVState roots t) =
        some (toE c, toVState roots t') := by
  obtain ⟨c, s', hs, hwf, hg, heq⟩ := Duplex.sample_spec t.sponge h.sponge
  refine ⟨c, { t with sponge := s' }, ?_, ⟨hwf, h.scalars⟩, rfl, hg, ?_⟩
  · unfold transcript.Transcript.sample
    exact (Keccak256Proofs.bind_of_eq hs _).trans rfl
  · rw [runV_sample]
    simp only [toVState]
    rw [← heq]

/-- **`Transcript::next_scalar`** runs the statement's `readScalar`. -/
theorem next_scalar_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (h : Transcript.WF t) (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_scalar t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toE roots r t' (runV VerifierProgram.readScalar (toVState roots t)) := by
  obtain ⟨r, t1, hn, hwf, hs, hc, ho, hm⟩ := next_spec t h
  unfold transcript.Transcript.next_scalar
  refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
    rw [Keccak256Proofs.bind_of_eq hn])).mpr ?_
  rcases r with x | e
  · obtain ⟨hts, hsc⟩ := hm
    obtain ⟨s', hobs, hswf, hsg, hse⟩ := Duplex.observe_spec t1.sponge x hwf.sponge (hs ▸ hg)
    refine ⟨.Ok x, { t1 with sponge := s' }, by simp [branch_ok, hobs], ⟨hswf, hwf.scalars⟩, hc,
      hsg, ?_⟩
    have hgv : (toVState roots t).sponge.ground = none := (toVState_ground roots t).mpr hg
    show _ = some _
    rw [runV_read (s := toVState roots t) hts hgv]
    simp only [toVState, hse, hs, toRead, hsc, ho, List.map_append, List.map_cons, List.map_nil]
  · obtain ⟨rfl, hrd, hts⟩ := hm
    refine ⟨.Err .ProofExhausted, t1, by simp [branch_err, from_residual_err], hwf, hc,
      hs ▸ hg, ?_⟩
    exact runV_read_none hts

/-- **`Transcript::finish`**: `Ok` with what was read exactly when no byte is left, as the
statement's `runProof` accepts. -/
theorem finish_spec (t : transcript.Transcript) :
    ∃ r, transcript.Transcript.finish t = ok r ∧
      match r with
      | .Ok read => read = t.read ∧ (bytes t.proof.val).isEmpty = true
      | .Err e => e = .ProofNotConsumed ∧ (bytes t.proof.val).isEmpty = false := by
  unfold transcript.Transcript.finish
  have he : core.slice.Slice.is_empty t.proof = ok (decide (t.proof.len = 0#usize)) :=
    Aeneas.Std.bind_ok _ _
  rw [Keccak256Proofs.bind_of_eq he]
  by_cases h0 : t.proof.len = 0#usize
  · refine ⟨.Ok t.read, by simp [h0, require, branch_ok], rfl, ?_⟩
    have : t.proof.val.length = 0 := by
      have := congrArg UScalar.val h0
      simpa using this
    simp [bytes, List.length_eq_zero_iff.mp this]
  · refine ⟨.Err .ProofNotConsumed, by simp [h0, require, branch_err, from_residual_err],
      rfl, ?_⟩
    have : t.proof.val ≠ [] := by
      intro hnil
      apply h0
      rw [UScalar.eq_equiv]
      simp [hnil]
    simpa [bytes] using this

theorem sum_loop_spec (l : List field.E) : ∀ (iter : Slice field.E) (acc : field.E),
    iter.val = l → ∃ c, transcript.sum_loop iter acc = ok c ∧
      toE c = (l.map toE).foldl (· + ·) (toE acc) := by
  induction l with
  | nil =>
    intro iter acc hl
    refine ⟨acc, ?_, rfl⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, acc) acc ?_
    show transcript.sum_loop.body iter acc = _
    unfold transcript.sum_loop.body
    exact (Keccak256Proofs.bind_of_eq (iter_next_nil iter hl) _).trans rfl
  | cons x l ih =>
    intro iter acc hl
    obtain ⟨iter', hnext, hl'⟩ := iter_next_cons iter x l hl
    obtain ⟨acc1, hadd, hacc1⟩ := E.add_assign_spec acc x
    obtain ⟨c, hc, hv⟩ := ih iter' acc1 hl'
    refine ⟨c, ?_, by rw [hv, hacc1]; rfl⟩
    refine (Keccak256Proofs.Permutation.loop_cont _ (iter, acc) (iter', acc1) ?_).trans hc
    show transcript.sum_loop.body iter acc = _
    unfold transcript.sum_loop.body
    refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hadd _).trans rfl

/-- `sum`: the statement's `sumE`. -/
theorem sum_spec (values : Slice field.E) :
    ∃ c, transcript.sum values = ok c ∧ toE c = sumE (values.val.map toE) := by
  obtain ⟨z, hz, hz0⟩ := E.ZERO_spec
  obtain ⟨c, hc, hv⟩ := sum_loop_spec values.val values z rfl
  refine ⟨c, ?_, by rw [hv, hz0]; rfl⟩
  unfold transcript.sum
  refine (Keccak256Proofs.bind_of_eq hz _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (slice_into_iter values) _).trans hc

/-- The run of `readCommitment` where a digest is there and no grind's challenge waits. -/
theorem runV_commit {s : VerifierProgramState} {root : Digest256} {rest : Bytes}
    (height width row : Nat)
    (h : takeDigest s.proof = some (root, rest)) (hg : s.sponge.ground = none) :
    runV (VerifierProgram.readCommitment height width row) s =
      some ((), ⟨Id.run (absorb perm (Id.run (absorb perm s.sponge (digestHalves root).1 dsObserve))
        (digestHalves root).2 dsObserve), rest, s.roots ++ [(root, height, width, row)],
        ⟨s.read.scalars ++ [(digestHalves root).1, (digestHalves root).2], s.read.openings⟩⟩) := by
  simp only [runV, VerifierProgram.readCommitment, LeanVM.Protocol.Compile.run, h, hg]
  rfl

theorem runV_commit_none {s : VerifierProgramState} (height width row : Nat)
    (h : takeDigest s.proof = none) :
    runV (VerifierProgram.readCommitment height width row) s = none := by
  simp only [runV, VerifierProgram.readCommitment, LeanVM.Protocol.Compile.run, h]
  rfl

/-- The run of `grindProofOfWork` on a positive number of bits, where a nonce is there and no
grind's challenge waits. -/
theorem runV_grind {s : VerifierProgramState} {n : E} {rest : Bytes} {bits : Nat}
    (hb : bits ≠ 0) (h : takeScalar s.proof = some (n, rest)) (hg : s.sponge.ground = none) :
    runV (VerifierProgram.grindProofOfWork bits) s =
      if powOk bits (Id.run (absorbNonce perm s.sponge n)).1 then
        some ((), ⟨(Id.run (absorbNonce perm s.sponge n)).2, rest, s.roots,
          ⟨s.read.scalars ++ [n], s.read.openings⟩⟩)
      else none := by
  simp only [runV, VerifierProgram.grindProofOfWork, hb, ite_false, LeanVM.Protocol.Compile.run,
    h, hg]
  rw [Id.run_bind]
  split_ifs <;> rfl

theorem runV_grind_none {s : VerifierProgramState} {bits : Nat}
    (hb : bits ≠ 0) (h : takeScalar s.proof = none) :
    runV (VerifierProgram.grindProofOfWork bits) s = none := by
  simp only [runV, VerifierProgram.grindProofOfWork, hb, ite_false, LeanVM.Protocol.Compile.run, h]
  rfl

/-- **`Transcript::grind_check`**, checked, runs the statement's `grindProofOfWork`. -/
theorem grind_check_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (bits : Std.U32) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hc : t.checked = true) :
    ∃ r t', transcript.Transcript.grind_check t bits = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧
      Agrees (fun _ ↦ ()) roots r t'
        (runV (VerifierProgram.grindProofOfWork bits.val) (toVState roots t)) := by
  unfold transcript.Transcript.grind_check
  by_cases hb : bits = 0#u32
  · subst hb
    exact ⟨.Ok (), t, by simp, h, rfl, rfl⟩
  have hbv : bits.val ≠ 0 := fun h0 ↦ hb (UScalar.eq_of_val_eq h0)
  obtain ⟨r, t1, hn, hwf, hs, hc1, ho, hm⟩ := next_spec t h
  simp only [hb, ite_false]
  refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
    rw [Keccak256Proofs.bind_of_eq hn])).mpr ?_
  rcases r with x | e
  swap
  · obtain ⟨rfl, hrd, hts⟩ := hm
    exact ⟨.Err .ProofExhausted, t1, by simp [branch_err, from_residual_err], hwf, hc1,
      runV_grind_none hbv hts⟩
  obtain ⟨hts, hsc⟩ := hm
  obtain ⟨pow, s', hobs, hswf, hse⟩ :=
    Duplex.absorb_nonce_spec t1.sponge x hwf.sponge (hs ▸ hg)
  obtain ⟨o, mask, ho', hmask, hpow⟩ := grind_mask bits
  have hgv : (toVState roots t).sponge.ground = none := (toVState_ground roots t).mpr hg
  have hrun := runV_grind (s := toVState roots t) hbv hts hgv
  have hse' : (lane pow, toSponge s') =
      Id.run (absorbNonce perm (toVState roots t).sponge (toE x)) := by rw [hse, hs]; rfl
  rw [← hse'] at hrun
  have hck : t1.checked = true := hc1.trans hc
  by_cases hz : pow &&& mask = 0#u64
  · refine ⟨.Ok (), { t1 with sponge := s' },
      by simp [branch_ok, hobs, hck, ho', hmask, lift, hz, require], ⟨hswf, hwf.scalars⟩, hc1, ?_⟩
    show _ = some _
    rw [hrun, ite_eq_left (by simpa [powOk] using (hpow pow).mp hz)]
    simp only [toVState, toRead, hsc, ho, List.map_append, List.map_cons, List.map_nil]
  · refine ⟨.Err .GrindingNonce, { t1 with sponge := s' },
      by simp [branch_ok, hobs, hck, ho', hmask, lift, hz, require, branch_err,
        from_residual_err], ⟨hswf, hwf.scalars⟩, hc1, ?_⟩
    show _ = none
    rw [hrun, ite_eq_right (by simpa [powOk] using fun h0 ↦ hz ((hpow pow).mpr h0))]

/-- A turn of `next_digest`'s loop: the half recorded and absorbed. -/
theorem next_digest_step (iter iter' : Slice field.E) (half : field.E)
    (hnext : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := 2#usize)
      iter = ok (some half, iter'))
    (t : transcript.Transcript) (hwf : Sponge.WF t.sponge) (hg : t.sponge.ground = none)
    (hlen : t.read.scalars.val.length < Usize.max) :
    ∃ t', transcript.Transcript.next_digest_loop.body iter t = ok (.cont (iter', t')) ∧
      t'.proof = t.proof ∧ t'.checked = t.checked ∧ t'.read.openings = t.read.openings ∧
      t'.read.scalars.val = t.read.scalars.val ++ [half] ∧ Sponge.WF t'.sponge ∧
      t'.sponge.ground = none ∧
      toSponge t'.sponge = Id.run (absorb perm (toSponge t.sponge) (toE half) dsObserve) := by
  obtain ⟨v, hv, hvv⟩ := vec_push_eq t.read.scalars half hlen
  obtain ⟨s, hobs, hswf, hsg, hse⟩ := Duplex.observe_spec t.sponge half hwf hg
  refine ⟨{ t with sponge := s, read := { t.read with scalars := v } }, ?_, rfl, rfl, rfl, hvv,
    hswf, hsg, hse⟩
  unfold transcript.Transcript.next_digest_loop.body
  refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hv _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hobs _).trans rfl

/-- **`Transcript::next_digest`** runs the statement's `readCommitment`: the root read joins the
roots, with the tree's shape the caller gives it. -/
theorem next_digest_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (height width row : Nat) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_digest t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      match r with
      | .Ok d => runV (VerifierProgram.readCommitment height width row) (toVState roots t) =
          some ((), toVState (roots ++ [(toDigest d, height, width, row)]) t')
      | .Err _ =>
        runV (VerifierProgram.readCommitment height width row) (toVState roots t) = none := by
  obtain ⟨r, t1, hb, hs, hr, hc, hm⟩ := bytes_spec 32#usize t
  have h32 : (32#usize).val = 32 := rfl
  rw [h32] at hm
  unfold transcript.Transcript.next_digest
  refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
    rw [Keccak256Proofs.bind_of_eq hb])).mpr ?_
  rcases r with d | e
  swap
  · obtain ⟨rfl, rfl, hm⟩ := hm
    refine ⟨.Err .ProofExhausted, t1, by simp [branch_err, from_residual_err], h, rfl, hg, ?_⟩
    exact runV_commit_none height width row (by simp [takeDigest, toVState, hm])
  simp only at hm
  have hl := takeBytes_length hm
  simp only [Keccak256Proofs.bytes_length] at hl
  have hsc := h.scalars
  obtain ⟨⟨low, high⟩, hh, hhe⟩ := Hash.digest_halves_eq d
  have hit : core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 2#usize [low, high]) =
      ok (Array.to_slice (Array.make 2#usize [low, high])) :=
    Keccak256Proofs.bind_of_eq (v := Array.to_slice (Array.make 2#usize [low, high])) rfl _
  have hiv : (Array.to_slice (Array.make 2#usize [low, high])).val = [low, high] := rfl
  obtain ⟨it1, hn1, hv1⟩ := Hash.Permutation.into_iter_next_cons (N := 2#usize) _ low [high] hiv
  obtain ⟨it2, hn2, hv2⟩ := Hash.Permutation.into_iter_next_cons (N := 2#usize) it1 high [] hv1
  have hn3 := Hash.Permutation.into_iter_next_nil (N := 2#usize) it2 hv2
  obtain ⟨t2, hb2, hp2, hc2, ho2, hsc2, hwf2, hg2, hse2⟩ :=
    next_digest_step _ it1 low hn1 t1 (hs ▸ h.sponge) (hs ▸ hg) (by rw [hr]; scalar_tac)
  obtain ⟨t3, hb3, hp3, hc3, ho3, hsc3, hwf3, hg3, hse3⟩ :=
    next_digest_step it1 it2 high hn2 t2 hwf2 hg2 (by rw [hsc2, hr]; simp; scalar_tac)
  have hdone : transcript.Transcript.next_digest_loop.body it2 t3 =
      ok (.done (t3.proof, t3.sponge, t3.read, t3.checked)) := by
    unfold transcript.Transcript.next_digest_loop.body
    exact (Keccak256Proofs.bind_of_eq hn3 _).trans rfl
  have hloop : transcript.Transcript.next_digest_loop
      (Array.to_slice (Array.make 2#usize [low, high])) t1 =
      ok (t3.proof, t3.sponge, t3.read, t3.checked) := by
    unfold transcript.Transcript.next_digest_loop
    refine (Keccak256Proofs.Permutation.loop_cont _ (_, t1) (it1, t2) hb2).trans ?_
    refine (Keccak256Proofs.Permutation.loop_cont _ (it1, t2) (it2, t3) hb3).trans ?_
    exact Keccak256Proofs.Permutation.loop_done _ (it2, t3) _ hdone
  refine ⟨.Ok d, t3, ?_, ⟨hwf3, ?_⟩, by rw [hc3, hc2, hc], hg3, ?_⟩
  · refine (Keccak256Proofs.bind_of_eq (branch_ok d) _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hh _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hit _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hloop _).trans rfl
  · have hlen : t3.read.scalars.length = t.read.scalars.length + 2 := by
      simp [Slice.length, hsc3, hsc2, hr]
    rw [hlen, hp3, hp2]
    scalar_tac
  · have hgv : (toVState roots t).sponge.ground = none := (toVState_ground roots t).mpr hg
    have htd : takeDigest (toVState roots t).proof = some (toDigest d, bytes t1.proof.val) := by
      simp [takeDigest, toVState, hm, toDigest_eq]
    rw [runV_commit height width row htd hgv, ← hhe]
    simp only [toVState, toRead, hse3, hse2, hs, hsc3, hsc2, hr, ho3, ho2, hp3, hp2,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

theorem runV_pure {α : Type} (a : α) (s : VerifierProgramState) :
    runV (pure a) s = some (a, s) := rfl

/-- The run of `sampleChallenges (n + 1)`: a sample, then the `n` others. -/
theorem runV_samples_succ (n : Nat) (s : VerifierProgramState) :
    runV (VerifierProgram.sampleChallenges (n + 1)) s =
      (runV VerifierProgram.sampleChallenge s).bind fun r ↦
        (runV (VerifierProgram.sampleChallenges n) r.2).bind fun q ↦ some (r.1 :: q.1, q.2) := by
  show runV (VerifierProgram.sampleChallenge >>= fun x ↦
    VerifierProgram.sampleChallenges n >>= fun xs ↦ pure (x :: xs)) s = _
  rw [runV_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [runV_bind]
  rfl

/-- The run of `readScalars (n + 1)`: a scalar, then the `n` others. -/
theorem runV_reads_succ (n : Nat) (s : VerifierProgramState) :
    runV (VerifierProgram.readScalars (n + 1)) s =
      (runV VerifierProgram.readScalar s).bind fun r ↦
        (runV (VerifierProgram.readScalars n) r.2).bind fun q ↦ some (r.1 :: q.1, q.2) := by
  show runV (VerifierProgram.readScalar >>= fun x ↦
    VerifierProgram.readScalars n >>= fun xs ↦ pure (x :: xs)) s = _
  rw [runV_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [runV_bind]
  rfl

/-- `samples`' loop from index `i`, with `acc` sampled so far. -/
theorem samples_loop_spec (roots : List (Digest256 × Nat × Nat × Nat)) (e : Std.Usize) :
    ∀ (n : Nat) (i : Std.Usize) (t : transcript.Transcript) (acc : alloc.vec.Vec field.E),
      e.val - i.val = n → i.val ≤ e.val → Transcript.WF t → acc.val.length ≤ i.val →
      ∃ v t', transcript.Transcript.samples_loop { start := i, «end» := e } t acc =
          ok (t'.proof, t'.sponge, t'.read, t'.checked, v) ∧ Transcript.WF t' ∧
        t'.checked = t.checked ∧ (t.sponge.ground = none → t'.sponge.ground = none) ∧
        (0 < n → t'.sponge.ground = none) ∧
        ∃ l, runV (VerifierProgram.sampleChallenges n) (toVState roots t) =
          some (l, toVState roots t') ∧ toEs v = toEs acc ++ l := by
  intro n
  induction n with
  | zero =>
    intro i t acc hn hi hwf _
    refine ⟨acc, t, ?_, hwf, rfl, id, fun h ↦ absurd h (by omega), [], rfl, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, t, acc) _ ?_
    show transcript.Transcript.samples_loop.body _ t acc = _
    unfold transcript.Transcript.samples_loop.body
    exact (Keccak256Proofs.bind_of_eq
      (Keccak256Proofs.Permutation.range_stop i e (by omega)) _).trans rfl
  | succ n ih =>
    intro i t acc hn hi hwf hacc
    have hlt : i.val < e.val := by omega
    obtain ⟨i', hi', -⟩ := Keccak256Proofs.range_next_lt i e hlt
    obtain ⟨c, t1, hsm, hwf1, hc1, hg1, hrun1⟩ := sample_spec roots t hwf
    obtain ⟨acc1, hpush, hacc1⟩ := vec_push_eq acc c (by scalar_tac)
    obtain ⟨v, t', hloop, hwf', hc', hg', -, l, hrun, hv⟩ :=
      ih i' t1 acc1 (by omega) (by omega) hwf1 (by rw [hacc1]; simp; omega)
    refine ⟨v, t', ?_, hwf', hc'.trans hc1, fun _ ↦ hg' hg1, fun _ ↦ hg' hg1, toE c :: l, ?_, ?_⟩
    · refine (Keccak256Proofs.Permutation.loop_cont _ (_, t, acc) (_, t1, acc1) ?_).trans hloop
      show transcript.Transcript.samples_loop.body _ t acc = _
      unfold transcript.Transcript.samples_loop.body
      refine (Keccak256Proofs.bind_of_eq
        (Keccak256Proofs.Permutation.range_step i e i' hlt hi') _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hsm _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hpush _).trans rfl
    · rw [runV_samples_succ, hrun1, Option.bind_some, hrun, Option.bind_some]
    · rw [hv, toEs_push hacc1, List.append_assoc]
      rfl

/-- **`Transcript::samples`** runs the statement's `sampleChallenges`. -/
theorem samples_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (count : Std.Usize) (h : Transcript.WF t) :
    ∃ v t', transcript.Transcript.samples t count = ok (v, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ (t.sponge.ground = none → t'.sponge.ground = none) ∧
      (0 < count.val → t'.sponge.ground = none) ∧
      runV (VerifierProgram.sampleChallenges count.val) (toVState roots t) =
        some (toEs v, toVState roots t') := by
  obtain ⟨v, t', hloop, hwf, hc, hg, hg0, l, hrun, hv⟩ :=
    samples_loop_spec roots count count.val 0#usize t (Slice.new field.E) rfl (by scalar_tac) h
      (by simp)
  refine ⟨v, t', ?_, hwf, hc, hg, hg0, ?_⟩
  · unfold transcript.Transcript.samples
    refine (Keccak256Proofs.bind_of_eq (vec_with_capacity_eq _ _) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq hloop _).trans rfl
  · rw [hrun, hv]
    rfl

/-- `next_scalars`' loop from index `i`, with `acc` read so far. -/
theorem next_scalars_loop_spec (roots : List (Digest256 × Nat × Nat × Nat)) (e : Std.Usize) :
    ∀ (n : Nat) (i : Std.Usize) (t : transcript.Transcript) (acc : alloc.vec.Vec field.E),
      e.val - i.val = n → i.val ≤ e.val → Transcript.WF t → t.sponge.ground = none →
      acc.val.length ≤ i.val →
      ∃ r t', transcript.Transcript.next_scalars_loop { start := i, «end» := e } t acc =
          ok (r, t') ∧ Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
        match r with
        | .Ok v => ∃ l, runV (VerifierProgram.readScalars n) (toVState roots t) =
            some (l, toVState roots t') ∧ toEs v = toEs acc ++ l ∧
            v.val.length = acc.val.length + n
        | .Err _ => runV (VerifierProgram.readScalars n) (toVState roots t) = none := by
  intro n
  induction n with
  | zero =>
    intro i t acc hn hi hwf hg _
    refine ⟨.Ok acc, t, ?_, hwf, rfl, hg, [], rfl, by simp, rfl⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, t, acc) _ ?_
    show transcript.Transcript.next_scalars_loop.body _ t acc = _
    unfold transcript.Transcript.next_scalars_loop.body
    exact (Keccak256Proofs.bind_of_eq
      (Keccak256Proofs.Permutation.range_stop i e (by omega)) _).trans rfl
  | succ n ih =>
    intro i t acc hn hi hwf hg hacc
    have hlt : i.val < e.val := by omega
    obtain ⟨i', hi', -⟩ := Keccak256Proofs.range_next_lt i e hlt
    obtain ⟨r1, t1, hns, hwf1, hc1, hg1, hag⟩ := next_scalar_spec roots t hwf hg
    rcases r1 with x | err
    · obtain ⟨acc1, hpush, hacc1⟩ := vec_push_eq acc x (by scalar_tac)
      obtain ⟨r, t', hloop, hwf', hc', hg', hm⟩ :=
        ih i' t1 acc1 (by omega) (by omega) hwf1 hg1 (by rw [hacc1]; simp; omega)
      refine ⟨r, t', ?_, hwf', hc'.trans hc1, hg', ?_⟩
      · refine (Keccak256Proofs.Permutation.loop_cont _ (_, t, acc) (_, t1, acc1) ?_).trans hloop
        show transcript.Transcript.next_scalars_loop.body _ t acc = _
        unfold transcript.Transcript.next_scalars_loop.body
        refine (Keccak256Proofs.bind_of_eq
          (Keccak256Proofs.Permutation.range_step i e i' hlt hi') _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hns _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (branch_ok x) _).trans ?_
        exact (Keccak256Proofs.bind_of_eq hpush _).trans rfl
      · have hag' : runV VerifierProgram.readScalar (toVState roots t) =
            some (toE x, toVState roots t1) := hag
        rcases r with v | err
        · obtain ⟨l, hrun, hv, hlen⟩ := hm
          refine ⟨toE x :: l, ?_, ?_, ?_⟩
          · rw [runV_reads_succ, hag', Option.bind_some, hrun, Option.bind_some]
          · rw [hv, toEs_push hacc1, List.append_assoc]
            rfl
          · rw [hlen, hacc1]
            simp
            omega
        · show _ = none
          rw [runV_reads_succ, hag', Option.bind_some, show runV _ _ = none from hm,
            Option.bind_none]
    · have hag' : runV VerifierProgram.readScalar (toVState roots t) = none := hag
      refine ⟨.Err err, t1, ?_, hwf1, hc1, hg1, ?_⟩
      · refine Keccak256Proofs.Permutation.loop_done _ (_, t, acc) _ ?_
        show transcript.Transcript.next_scalars_loop.body _ t acc = _
        unfold transcript.Transcript.next_scalars_loop.body
        refine (Keccak256Proofs.bind_of_eq
          (Keccak256Proofs.Permutation.range_step i e i' hlt hi') _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hns _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (branch_err err) _).trans ?_
        exact (Keccak256Proofs.bind_of_eq (from_residual_err _ err) _).trans rfl
      · show _ = none
        rw [runV_reads_succ, hag', Option.bind_none]

/-- `next_scalars`, with the length of what it returns. -/
theorem next_scalars_len (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_scalars t count = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toEs roots r t' (runV (VerifierProgram.readScalars count.val) (toVState roots t)) ∧
      ∀ v, r = .Ok v → v.val.length = count.val := by
  obtain ⟨r, t', hloop, hwf, hc, hg', hm⟩ :=
    next_scalars_loop_spec roots count count.val 0#usize t (Slice.new field.E) rfl (by scalar_tac)
      h hg (by simp)
  refine ⟨r, t', ?_, hwf, hc, hg', ?_, ?_⟩
  · unfold transcript.Transcript.next_scalars
    exact (Keccak256Proofs.bind_of_eq (vec_new_eq _) _).trans hloop
  · rcases r with v | err
    · obtain ⟨l, hrun, hv, -⟩ := hm
      show _ = some _
      rw [hrun, hv]
      rfl
    · exact hm
  · rintro v rfl
    obtain ⟨l, -, -, hlen⟩ := hm
    simpa using hlen

/-- **`Transcript::next_scalars`** runs the statement's `readScalars`. -/
theorem next_scalars_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_scalars t count = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toEs roots r t' (runV (VerifierProgram.readScalars count.val) (toVState roots t)) := by
  obtain ⟨r, t', h1, h2, h3, h4, h5, -⟩ := next_scalars_len roots t count h hg
  exact ⟨r, t', h1, h2, h3, h4, h5⟩

/-- The run of a plain round's polynomial: its constant, then the coefficients from the third. -/
theorem runV_round_none (count : Nat) (claim : E) (s : VerifierProgramState) :
    runV (sumcheckRoundPoly count claim none) s =
      (runV VerifierProgram.readScalar s).bind fun r ↦
        (runV (VerifierProgram.readScalars (count - 2)) r.2).bind fun q ↦
          some (r.1 :: (claim + sumE q.1) :: q.1, q.2) := by
  show runV (VerifierProgram.readScalar >>= fun constant ↦
    VerifierProgram.readScalars (count - 2) >>= fun tail ↦
      pure (constant :: (claim + sumE tail) :: tail)) s = _
  rw [runV_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [runV_bind]
  rfl

/-- The run of an equality round's polynomial: the coefficients from the second. -/
theorem runV_round_some (count : Nat) (claim eqFactor : E) (s : VerifierProgramState) :
    runV (sumcheckRoundPoly count claim (some eqFactor)) s =
      (runV (VerifierProgram.readScalars (count - 1)) s).bind fun q ↦
        some ((claim + eqFactor * sumE q.1) :: q.1, q.2) := by
  show runV (VerifierProgram.readScalars (count - 1) >>= fun tail ↦
      pure ((claim + eqFactor * sumE tail) :: tail)) s = _
  rw [runV_bind]
  rfl

/-- **`Transcript::sumcheck_round_poly`** runs the statement's `sumcheckRoundPoly`. The Rust
panics on a count below the coefficients the claim fixes: the hypothesis. -/
theorem sumcheck_round_poly_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (claim : field.E)
    (eq_factor : core.option.Option field.E) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hcount : (if Option.isSome eq_factor then 1 else 2) ≤ count.val) :
    ∃ r t', transcript.Transcript.sumcheck_round_poly t count claim eq_factor = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toEs roots r t'
        (runV (sumcheckRoundPoly count.val (toE claim) (Option.map toE eq_factor)) (toVState roots t)) := by
  unfold transcript.Transcript.sumcheck_round_poly
  have hmax : count.val ≤ Usize.max := by scalar_tac
  rcases eq_factor with _ | f
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hcount
    simp only [Option.map_none]
    obtain ⟨r1, t1, hns, hwf1, hc1, hg1, hag1⟩ := next_scalar_spec roots t h hg
    refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
      rw [Keccak256Proofs.bind_of_eq hns])).mpr ?_
    rcases r1 with x | err
    swap
    · refine ⟨.Err err, t1, by simp [branch_err, from_residual_err], hwf1, hc1, hg1, ?_⟩
      show _ = none
      rw [runV_round_none, show runV _ _ = none from hag1, Option.bind_none]
    have hag1' : runV VerifierProgram.readScalar (toVState roots t) =
        some (toE x, toVState roots t1) := hag1
    obtain ⟨i, hi, hiv⟩ := usize_sub_eq count 2#usize hcount
    replace hiv : i.val = count.val - 2 := hiv
    obtain ⟨r2, t2, hnss, hwf2, hc2, hg2, hag2, hlen⟩ := next_scalars_len roots t1 i hwf1 hg1
    rw [hiv] at hag2
    rcases r2 with tail | err
    swap
    · refine ⟨.Err err, t2, by simp [branch_ok, hi, hnss, branch_err, from_residual_err], hwf2,
        hc2.trans hc1, hg2, ?_⟩
      show _ = none
      rw [runV_round_none, hag1', Option.bind_some, show runV _ _ = none from hag2,
        Option.bind_none]
    have hag2' : runV (VerifierProgram.readScalars (count.val - 2))
        (toVState roots t1) = some (toEs tail, toVState roots t2) := hag2
    have htl := hlen tail rfl
    obtain ⟨e, he, hev⟩ := sum_spec tail
    obtain ⟨e1, he1, he1v⟩ := E.add_spec claim e
    obtain ⟨ret, hret, hretv⟩ := extend_from_slice_eq
      (Array.to_slice (Array.make 2#usize [x, e1])) tail (by
        show 2 + tail.val.length ≤ Usize.max
        rw [htl, hiv]
        scalar_tac)
    refine ⟨.Ok ret, t2, ?_, hwf2, hc2.trans hc1, hg2, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq (branch_ok x) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hi _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hnss _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (branch_ok tail) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (vec_deref_eq tail) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq he _).trans ?_
      refine (Keccak256Proofs.bind_of_eq he1 _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (lift_eq _) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (into_vec_eq _) _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hret _).trans rfl
    · show _ = some _
      rw [runV_round_none, hag1', Option.bind_some, hag2', Option.bind_some]
      have : toEs ret = toE x :: (toE claim + sumE (toEs tail)) :: toEs tail := by
        replace hretv : ret.val = [x, e1] ++ tail.val := hretv
        simp only [toEs, hretv, List.map_cons, he1v, hev,
          List.cons_append, List.nil_append]
      rw [this]
  · simp only [Option.isSome_some, ite_true] at hcount
    simp only [Option.map_some]
    obtain ⟨i, hi, hiv⟩ := usize_sub_eq count 1#usize hcount
    replace hiv : i.val = count.val - 1 := hiv
    obtain ⟨r2, t2, hnss, hwf2, hc2, hg2, hag2, hlen⟩ := next_scalars_len roots t i h hg
    rw [hiv] at hag2
    refine (exists_congr fun r ↦ exists_congr fun t' ↦ and_congr_left' (by
      rw [Keccak256Proofs.bind_of_eq hi, Keccak256Proofs.bind_of_eq hnss])).mpr ?_
    rcases r2 with tail | err
    swap
    · refine ⟨.Err err, t2, by simp [branch_err, from_residual_err], hwf2, hc2, hg2, ?_⟩
      show _ = none
      rw [runV_round_some, show runV _ _ = none from hag2, Option.bind_none]
    have hag2' : runV (VerifierProgram.readScalars (count.val - 1))
        (toVState roots t) = some (toEs tail, toVState roots t2) := hag2
    have htl := hlen tail rfl
    obtain ⟨e, he, hev⟩ := sum_spec tail
    obtain ⟨e1, he1, he1v⟩ := E.mul_spec f e
    obtain ⟨e2, he2, he2v⟩ := E.add_spec claim e1
    obtain ⟨ret, hret, hretv⟩ := extend_from_slice_eq
      (Array.to_slice (Array.make 1#usize [e2])) tail (by
        show 1 + tail.val.length ≤ Usize.max
        rw [htl, hiv]
        scalar_tac)
    refine ⟨.Ok ret, t2, ?_, hwf2, hc2, hg2, ?_⟩
    · refine (Keccak256Proofs.bind_of_eq (branch_ok tail) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (vec_deref_eq tail) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq he _).trans ?_
      refine (Keccak256Proofs.bind_of_eq he1 _).trans ?_
      refine (Keccak256Proofs.bind_of_eq he2 _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (lift_eq _) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (into_vec_eq _) _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hret _).trans rfl
    · show _ = some _
      rw [runV_round_some, hag2', Option.bind_some]
      have : toEs ret = (toE claim + toE f * sumE (toEs tail)) :: toEs tail := by
        replace hretv : ret.val = [e2] ++ tail.val := hretv
        simp only [toEs, hretv, List.map_cons, he2v, he1v, hev,
          List.cons_append, List.nil_append]
      rw [this]

/-- `poly_eval`'s fold from the back: Horner's rule from `acc`. -/
theorem poly_fold_spec (point : field.E) : ∀ (l : List field.E) (iter : Slice field.E)
    (acc : field.E), iter.val = l →
    ∃ c, core.iter.traits.iterator.iter_fold_loop
        (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
          (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
            field.E))
        multilinear.poly_eval.closure.Insts.CoreOpsFunctionFnMutPairEShared1EE
        { iter := iter } point acc = ok c ∧
      toE c = (l.map toE).foldr (fun c a ↦ a * toE point + c) (toE acc) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro iter acc hl
    refine ⟨acc, ?_, rfl⟩
    refine Keccak256Proofs.Permutation.loop_done _ (_, point, acc) acc ?_
    show core.iter.traits.iterator.iter_fold_loop.body _ _ _ point acc = _
    unfold core.iter.traits.iterator.iter_fold_loop.body
    have hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT field.E)
        { iter := iter } = ok (none, { iter := iter }) :=
      (Keccak256Proofs.bind_of_eq (iter_next_back_nil iter hl) _).trans rfl
    exact (Keccak256Proofs.bind_of_eq hnext _).trans rfl
  | append_singleton l x ih =>
    intro iter acc hl
    obtain ⟨iter', hback, hl'⟩ := iter_next_back_snoc iter l x hl
    obtain ⟨e, he, hev⟩ := E.mul_spec acc point
    obtain ⟨e1, he1, he1v⟩ := E.add_spec e x
    obtain ⟨c, hc, hv⟩ := ih iter' e1 hl'
    refine ⟨c, ?_, ?_⟩
    · unfold core.iter.traits.iterator.iter_fold_loop at hc ⊢
      refine (Keccak256Proofs.Permutation.loop_cont _ (_, point, acc)
        ({ iter := iter' }, point, e1) ?_).trans hc
      show core.iter.traits.iterator.iter_fold_loop.body _ _ _ point acc = _
      unfold core.iter.traits.iterator.iter_fold_loop.body
      have hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
          (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
            field.E)
          { iter := iter } = ok (some x, { iter := iter' }) :=
        (Keccak256Proofs.bind_of_eq hback _).trans rfl
      have hcall :
          multilinear.poly_eval.closure.Insts.CoreOpsFunctionFnMutPairEShared1EE.call_mut point
            (acc, x) = ok (e1, point) := by
        unfold multilinear.poly_eval.closure.Insts.CoreOpsFunctionFnMutPairEShared1EE.call_mut
        refine (Keccak256Proofs.bind_of_eq he _).trans ?_
        exact (Keccak256Proofs.bind_of_eq he1 _).trans rfl
      refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hcall _).trans rfl
    · rw [hv, List.map_append, List.foldr_append, he1v, hev]
      rfl

/-- `poly_eval`: the statement's `polyEval`, Horner's rule. -/
theorem poly_eval_spec (coefficients : Slice field.E) (point : field.E) :
    ∃ c, multilinear.poly_eval coefficients point = ok c ∧
      toE c = polyEval (coefficients.val.map toE) (toE point) := by
  obtain ⟨z, hz, hz0⟩ := E.ZERO_spec
  obtain ⟨c, hc, hv⟩ := poly_fold_spec point coefficients.val coefficients z rfl
  refine ⟨c, ?_, by rw [hv, hz0]; rfl⟩
  unfold multilinear.poly_eval
  refine (Keccak256Proofs.bind_of_eq (slice_iter_eq coefficients) _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (v := (⟨coefficients⟩ : core.iter.adapters.rev.Rev (core.slice.iter.Iter field.E))) rfl _).trans ?_
  exact (Keccak256Proofs.bind_of_eq hz _).trans hc

/-- The run of a sumcheck with a round to go: the round's polynomial, its challenge, the rest. -/
theorem runV_sumcheck_cons (claim : E) (count : Nat) (eq : Option E) (eqs : List (Option E))
    (s : VerifierProgramState) :
    runV (LeanVM.Protocol.Verifier.sumcheck claim count (eq :: eqs)) s =
      (runV (sumcheckRoundPoly count claim eq) s).bind fun m ↦
        (runV VerifierProgram.sampleChallenge m.2).bind fun c ↦
          (runV (LeanVM.Protocol.Verifier.sumcheck (polyEval m.1 c.1) count eqs) c.2).bind
            fun q ↦ some ((c.1 :: q.1.1, q.1.2), q.2) := by
  show runV (sumcheckRoundPoly count claim eq >>= fun message ↦
    VerifierProgram.sampleChallenge >>= fun challenge ↦
      LeanVM.Protocol.Verifier.sumcheck (polyEval message challenge) count eqs >>= fun x ↦
        match x with
        | (point, final) => pure (challenge :: point, final)) s = _
  rw [runV_bind]
  refine congrArg _ (funext fun m ↦ ?_)
  rw [runV_bind]
  refine congrArg _ (funext fun c ↦ ?_)
  rw [runV_bind]
  rfl

/-- `sumcheck`'s loop over the equality factors left, with `point` sampled so far. -/
theorem sumcheck_loop_spec (roots : List (Digest256 × Nat × Nat × Nat)) (count : Std.Usize) :
    ∀ (l : List (core.option.Option field.E)) (iter : Slice (core.option.Option field.E))
      (t : transcript.Transcript) (claim : field.E) (point : alloc.vec.Vec field.E),
      iter.val = l → Transcript.WF t → t.sponge.ground = none →
      (∀ e ∈ l, (if Option.isSome e then 1 else 2) ≤ count.val) →
      point.val.length + l.length ≤ Usize.max →
      ∃ r t', transcript.sumcheck_loop iter t claim count point = ok (r, t') ∧
        Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
        match r with
        | .Ok p => ∃ lp, runV (LeanVM.Protocol.Verifier.sumcheck (toE claim) count.val
              (l.map (Option.map toE))) (toVState roots t) =
            some ((lp, toE p.2), toVState roots t') ∧ toEs p.1 = toEs point ++ lp
        | .Err _ => runV (LeanVM.Protocol.Verifier.sumcheck (toE claim) count.val
            (l.map (Option.map toE))) (toVState roots t) = none := by
  intro l
  induction l with
  | nil =>
    intro iter t claim point hl hwf hg _ _
    refine ⟨.Ok (point, claim), t, ?_, hwf, rfl, hg, [], rfl, by simp⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, t, claim, point) _ ?_
    show transcript.sumcheck_loop.body count iter t claim point = _
    unfold transcript.sumcheck_loop.body
    exact (Keccak256Proofs.bind_of_eq (iter_next_nil iter hl) _).trans rfl
  | cons eq l ih =>
    intro iter t claim point hl hwf hg hcount hlen
    obtain ⟨iter', hnext, hl'⟩ := iter_next_cons iter eq l hl
    obtain ⟨r1, t1, hrp, hwf1, hc1, hg1, hag1⟩ := sumcheck_round_poly_spec roots t count claim eq
      hwf hg (hcount eq List.mem_cons_self)
    rcases r1 with msg | err
    swap
    · refine ⟨.Err err, t1, ?_, hwf1, hc1, hg1, ?_⟩
      · refine Keccak256Proofs.Permutation.loop_done _ (iter, t, claim, point) _ ?_
        show transcript.sumcheck_loop.body count iter t claim point = _
        unfold transcript.sumcheck_loop.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hrp _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (branch_err err) _).trans ?_
        exact (Keccak256Proofs.bind_of_eq (from_residual_err _ err) _).trans rfl
      · show _ = none
        rw [List.map_cons, runV_sumcheck_cons, show runV _ _ = none from hag1, Option.bind_none]
    have hag1' : runV (sumcheckRoundPoly count.val (toE claim) (Option.map toE eq))
        (toVState roots t) = some (toEs msg, toVState roots t1) := hag1
    obtain ⟨ch, t2, hsm, hwf2, hc2, hg2, hrun2⟩ := sample_spec roots t1 hwf1
    obtain ⟨point1, hpush, hpoint1⟩ := vec_push_eq point ch (by
      simp only [List.length_cons] at hlen
      omega)
    obtain ⟨claim1, hpe, hpev⟩ := poly_eval_spec msg ch
    obtain ⟨r, t', hloop, hwf', hc', hg', hm⟩ := ih iter' t2 claim1 point1 hl' hwf2 hg2
      (fun e he ↦ hcount e (List.mem_cons_of_mem _ he)) (by
        rw [hpoint1]
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega)
    refine ⟨r, t', ?_, hwf', hc'.trans (hc2.trans hc1), hg', ?_⟩
    · refine (Keccak256Proofs.Permutation.loop_cont _ (iter, t, claim, point)
        (iter', t2, claim1, point1) ?_).trans hloop
      show transcript.sumcheck_loop.body count iter t claim point = _
      unfold transcript.sumcheck_loop.body
      refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hrp _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (branch_ok msg) _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hsm _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hpush _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (vec_deref_eq msg) _).trans ?_
      exact (Keccak256Proofs.bind_of_eq hpe _).trans rfl
    · have hpe' : polyEval (toEs msg) (toE ch) = toE claim1 := hpev.symm
      rcases r with p | err
      · obtain ⟨lp, hrun, hp⟩ := hm
        refine ⟨toE ch :: lp, ?_, ?_⟩
        · rw [List.map_cons, runV_sumcheck_cons, hag1', Option.bind_some, hrun2,
            Option.bind_some]
          simp only [hpe', hrun, Option.bind_some]
        · rw [hp, toEs_push hpoint1, List.append_assoc]
          rfl
      · show _ = none
        rw [List.map_cons, runV_sumcheck_cons, hag1', Option.bind_some, hrun2,
          Option.bind_some]
        simp only [hpe', show runV _ _ = none from hm, Option.bind_none]

/-- **`sumcheck`** runs the statement's `sumcheck`. -/
theorem sumcheck_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (claim : field.E) (count : Std.Usize) (equalities : Slice (core.option.Option field.E))
    (h : Transcript.WF t) (hg : t.sponge.ground = none)
    (hcount : ∀ e ∈ equalities.val, (if Option.isSome e then 1 else 2) ≤ count.val) :
    ∃ r t', transcript.sumcheck t claim count equalities = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees (fun p : alloc.vec.Vec field.E × field.E ↦ (toEs p.1, toE p.2)) roots r t'
        (runV (LeanVM.Protocol.Verifier.sumcheck (toE claim) count.val
          (equalities.val.map (Option.map toE))) (toVState roots t)) := by
  obtain ⟨r, t', hloop, hwf, hc, hg', hm⟩ := sumcheck_loop_spec roots count equalities.val
    equalities t claim (Slice.new field.E) rfl h hg hcount (by simp)
  refine ⟨r, t', ?_, hwf, hc, hg', ?_⟩
  · unfold transcript.sumcheck
    refine (Keccak256Proofs.bind_of_eq (v := equalities.len) rfl _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (vec_with_capacity_eq _ _) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq (slice_into_iter equalities) _).trans hloop
  · rcases r with p | err
    · obtain ⟨lp, hrun, hp⟩ := hm
      have hlp : toEs p.1 = lp := by rw [hp]; rfl
      show _ = some _
      rw [hrun, ← hlp]
    · exact hm

/-- `Read::clone` returns the record. -/
theorem read_clone_spec (r : transcript.Read) :
    transcript.Read.Insts.CoreCloneClone.clone r = ok r := by
  unfold transcript.Read.Insts.CoreCloneClone.clone
  refine (Keccak256Proofs.bind_of_eq
    (vec_clone_eq field.E.Insts.CoreCloneClone E.clone_spec r.scalars) _).trans ?_
  exact (Keccak256Proofs.bind_of_eq (vec_clone_eq (alloc.vec.Vec.Insts.CoreCloneClone
    merkle.MerklePath.Insts.CoreCloneClone) (vec_clone_eq _ merkle_path_clone) r.openings) _).trans
    rfl

end Transcript.Reads

end VerifierProofs
