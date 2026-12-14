import VerifierProofs.Transcript.Opening
import VerifierProofs.Transcript.ReadEq

/-!
# The verifier's transcript layer

`crates/verifier/src/transcript.rs`, as extracted (after the patches of
`crates/verifier/proofs/verifier/patches/pre/`, `11-transcript-by-index.patch` above all), against
the statement's transcript (`formal/Statement/Verifier/Transcript.lean`).

The representation is `VerifierProofs/Transcript/Defs.lean`'s: a Rust `Transcript` `t` stands for
the statement's state `toVState roots t` (the roots are the caller's), and keeps `Transcript.WF`.
Each operation of the Rust transcript then returns, keeps `Transcript.WF`, and its result agrees
(`Agrees`) with the statement's run (`runV`) of the matching verifier program from that state: `Ok`
with the value and the state the run returns, an error exactly where the run rejects.

Where the statement rejects because a grind's challenge waits while something is absorbed, the
Rust panics instead (`Sponge.absorb_ground`), so the theorems about what absorbs take
`t.sponge.ground = none`, and those about what leaves it so say it.

`grind_check` and `merkle` skip their check in a replay (`checked = false`); the statement has no
replay, and their theorems are for `checked = true`.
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

/-! ## The statement's run -/

@[simp] theorem runV_ret {α : Type} (a : α) (s : VerifierProgramState) :
    runV (.ret a) s = some (a, s) := Transcript.Reads.runV_ret a s

@[simp] theorem runV_fail {α : Type} (s : VerifierProgramState) :
    runV (.fail : VerifierProgram α) s = none := Transcript.Reads.runV_fail s

/-- The run of a program then another: the first's, then the second's from the state it leaves. -/
theorem runV_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (s : VerifierProgramState) :
    runV (p >>= f) s = (runV p s).bind fun r ↦ runV (f r.1) r.2 := Transcript.Reads.runV_bind p f s

/-- A grind's challenge waits in the statement's state exactly when it does in the Rust sponge. -/
theorem toVState_ground (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript) :
    (toVState roots t).sponge.ground = none ↔ t.sponge.ground = none :=
  Transcript.Reads.toVState_ground roots t

/-! ## The sponge -/

namespace Sponge

/-- **`Sponge::new`**: one permutation of the statement's `seedInput`, nothing waiting. -/
theorem new_spec (iv publicInput : hash.Digest) :
    ∃ s, transcript.Sponge.new iv publicInput = ok s ∧ Sponge.WF s ∧
      toSponge s = ⟨keccakF1600 (seedInput (toDigest iv) (toDigest publicInput)), [], none⟩ :=
  Transcript.Duplex.new_spec iv publicInput

/-- **`Sponge::duplex`** is the statement's `duplex`. -/
theorem duplex_spec (s : transcript.Sponge) (h : Sponge.WF s) :
    ∃ s', transcript.Sponge.duplex s = ok s' ∧ Sponge.WF s' ∧ s'.ground = s.ground ∧
      toSponge s' = Id.run (duplex perm (toSponge s)) := Transcript.Duplex.duplex_spec s h

/-- **`Sponge::challenge`** is the statement's `challengeOf`. -/
theorem challenge_spec (s : transcript.Sponge) :
    ∃ c, transcript.Sponge.challenge s = ok c ∧ toE c = challengeOf (toSponge s).state :=
  Transcript.Duplex.challenge_spec s

/-- **`Sponge::absorb`** is the statement's `absorb`, where no grind's challenge waits. -/
theorem absorb_spec (s : transcript.Sponge) (value : field.E) (tag : Std.U64) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ s', transcript.Sponge.absorb s value tag = ok s' ∧ Sponge.WF s' ∧ s'.ground = none ∧
      toSponge s' = Id.run (absorb perm (toSponge s) (toE value) tag.val) :=
  Transcript.Duplex.absorb_spec s value tag h hg

/-- `Sponge::absorb` panics where a grind's challenge waits: there the statement's run rejects. -/
theorem absorb_ground (s : transcript.Sponge) (value : field.E) (tag : Std.U64)
    (hg : s.ground ≠ none) : transcript.Sponge.absorb s value tag = fail .panic :=
  Transcript.Duplex.absorb_ground s value tag hg

/-- **`Sponge::observe`**: the statement's `absorb` with the tag `dsObserve`. -/
theorem observe_spec (s : transcript.Sponge) (value : field.E) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ s', transcript.Sponge.observe s value = ok s' ∧ Sponge.WF s' ∧ s'.ground = none ∧
      toSponge s' = Id.run (absorb perm (toSponge s) (toE value) dsObserve) :=
  Transcript.Duplex.observe_spec s value h hg

/-- **`Sponge::sample`** is the statement's `squeeze`. -/
theorem sample_spec (s : transcript.Sponge) (h : Sponge.WF s) :
    ∃ c s', transcript.Sponge.sample s = ok (c, s') ∧ Sponge.WF s' ∧ s'.ground = none ∧
      (toE c, toSponge s') = Id.run (squeeze perm (toSponge s)) := Transcript.Duplex.sample_spec s h

/-- **`Sponge::absorb_nonce`** is the statement's `absorbNonce`. -/
theorem absorb_nonce_spec (s : transcript.Sponge) (nonce : field.E) (h : Sponge.WF s)
    (hg : s.ground = none) :
    ∃ pow s', transcript.Sponge.absorb_nonce s nonce = ok (pow, s') ∧ Sponge.WF s' ∧
      (lane pow, toSponge s') = Id.run (absorbNonce perm (toSponge s) (toE nonce)) :=
  Transcript.Duplex.absorb_nonce_spec s nonce h hg

end Sponge

/-! ## The transcript -/

namespace Transcript

/-- **`Transcript::new`**: the state the statement's `runProof` starts from, on the seed
`keccakF1600 (seedInput iv publicInput)` (`spongeSeedWith`). -/
theorem new_spec (proof : Slice Std.U8) (iv publicInput : hash.Digest) (checked : Bool) :
    ∃ t, transcript.Transcript.new proof iv publicInput checked = ok t ∧ Transcript.WF t ∧
      t.checked = checked ∧
      toVState [] t = ⟨⟨keccakF1600 (seedInput (toDigest iv) (toDigest publicInput)), [], none⟩,
        bytes proof.val, [], {}⟩ := Reads.new_spec proof iv publicInput checked

/-- `Transcript::checked`. -/
theorem checked_spec (t : transcript.Transcript) :
    transcript.Transcript.impl.checked t = ok t.checked := Reads.checked_spec t

/-- `Transcript::scalars_read`: how many scalars the statement's state has read. -/
theorem scalars_read_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) :
    ∃ n, transcript.Transcript.scalars_read t = ok n ∧
      n.val = (toVState roots t).read.scalars.length := Reads.scalars_read_spec roots t

/-- **`Transcript::sample`** runs the statement's `sampleChallenge`. -/
theorem sample_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (h : Transcript.WF t) :
    ∃ c t', transcript.Transcript.sample t = ok (c, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      runV VerifierProgram.sampleChallenge (toVState roots t) =
        some (toE c, toVState roots t') := Reads.sample_spec roots t h

/-- **`Transcript::samples`** runs the statement's `sampleChallenges`. -/
theorem samples_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (count : Std.Usize) (h : Transcript.WF t) :
    ∃ v t', transcript.Transcript.samples t count = ok (v, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ (t.sponge.ground = none → t'.sponge.ground = none) ∧
      (0 < count.val → t'.sponge.ground = none) ∧
      runV (VerifierProgram.sampleChallenges count.val) (toVState roots t) =
        some (toEs v, toVState roots t') := Reads.samples_spec roots t count h

/-- **`Transcript::bytes`**: the statement's `takeBytes`, from the front. -/
theorem bytes_spec (N : Std.Usize) (t : transcript.Transcript) :
    ∃ r t', transcript.Transcript.bytes N t = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok a => takeBytes N.val (bytes t.proof.val) = some (bytes a.val, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeBytes N.val (bytes t.proof.val) = none :=
  Reads.bytes_spec N t

/-- **`Transcript::word`**: the statement's `takeWord`. -/
theorem word_spec (t : transcript.Transcript) :
    ∃ r t', transcript.Transcript.word t = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok w => takeWord (bytes t.proof.val) = some (toK w, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeWord (bytes t.proof.val) = none :=
  Reads.word_spec t

/-- **`Transcript::back`**: the statement's `takeBytesBack`, from the back. -/
theorem back_spec (t : transcript.Transcript) (n : Std.Usize) :
    ∃ r t', transcript.Transcript.back t n = ok (r, t') ∧ t'.sponge = t.sponge ∧
      t'.read = t.read ∧ t'.checked = t.checked ∧
      match r with
      | .Ok token =>
        takeBytesBack n.val (bytes t.proof.val) = some (bytes token.val, bytes t'.proof.val)
      | .Err e => e = .ProofExhausted ∧ t' = t ∧ takeBytesBack n.val (bytes t.proof.val) = none :=
  Reads.back_spec t n

/-- **`Transcript::next`**: the statement's `takeScalar`, the scalar recorded and not absorbed. -/
theorem next_spec (t : transcript.Transcript) (h : Transcript.WF t) :
    ∃ r t', transcript.Transcript.next t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.sponge = t.sponge ∧ t'.checked = t.checked ∧
      t'.read.openings = t.read.openings ∧
      match r with
      | .Ok x => takeScalar (bytes t.proof.val) = some (toE x, bytes t'.proof.val) ∧
          t'.read.scalars.val = t.read.scalars.val ++ [x]
      | .Err e => e = .ProofExhausted ∧ t'.read = t.read ∧
          takeScalar (bytes t.proof.val) = none := Reads.next_spec t h

/-- **`Transcript::next_scalar`** runs the statement's `readScalar`. -/
theorem next_scalar_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (h : Transcript.WF t) (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_scalar t = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toE roots r t' (runV VerifierProgram.readScalar (toVState roots t)) :=
  Reads.next_scalar_spec roots t h hg

/-- **`Transcript::next_scalars`** runs the statement's `readScalars`. -/
theorem next_scalars_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) :
    ∃ r t', transcript.Transcript.next_scalars t count = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toEs roots r t' (runV (VerifierProgram.readScalars count.val) (toVState roots t)) :=
  Reads.next_scalars_spec roots t count h hg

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
        runV (VerifierProgram.readCommitment height width row) (toVState roots t) = none :=
  Reads.next_digest_spec roots t height width row h hg

/-- **`Transcript::grind_check`**, checked, runs the statement's `grindProofOfWork`. -/
theorem grind_check_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (bits : Std.U32) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hc : t.checked = true) :
    ∃ r t', transcript.Transcript.grind_check t bits = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧
      Agrees (fun _ ↦ ()) roots r t'
        (runV (VerifierProgram.grindProofOfWork bits.val) (toVState roots t)) :=
  Reads.grind_check_spec roots t bits h hg hc

/-- **`Transcript::merkle`**, checked, is the statement's `openWith` on the bytes left: the paths
recorded and the bytes left before those read, or a rejection. The Rust panics on a row wider
than its leaf, on a leaf whose bytes do not fit a `usize`, on a tree higher than 64 levels (a
shift of a `u64` position) and where twice the queries do not fit a `usize`: the hypotheses. -/
theorem merkle_open_spec (t : transcript.Transcript) (root : hash.Digest) (height : Std.Usize)
    (queries : Slice Std.U64) (row_words leaf_words : Std.Usize) (h : Transcript.WF t)
    (hc : t.checked = true) (hrow : row_words.val ≤ leaf_words.val)
    (hleaf : 8 * leaf_words.val ≤ Usize.max) (hheight : height.val ≤ 64)
    (hqueries : 2 * queries.length ≤ Usize.max)
    (hopenings : t.read.openings.length < Usize.max) :
    ∃ r t', transcript.Transcript.merkle t root height queries row_words leaf_words = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge = t.sponge ∧
      t'.read.scalars = t.read.scalars ∧
      match r with
      | .Ok rows => ∃ paths : alloc.vec.Vec merkle.MerklePath,
          t'.read.openings.val = t.read.openings.val ++ [paths] ∧
          toRows rows = (paths.val.map toOpening).map (·.leaf) ∧
          Id.run (openWith perm (toDigest root) height.val leaf_words.val row_words.val
            (queries.val.map (·.val)) (bytes t.proof.val)) =
            some (paths.val.map toOpening, bytes t'.proof.val)
      | .Err _ => t'.read = t.read ∧
          Id.run (openWith perm (toDigest root) height.val leaf_words.val row_words.val
            (queries.val.map (·.val)) (bytes t.proof.val)) = none :=
  Opening.merkle_open_spec t root height queries row_words leaf_words h hc hrow hleaf hheight
    hqueries hopenings

/-- **`Transcript::merkle`**, checked, runs the statement's `queryOpenings` of the commitment the
root was read as: the `i`-th root, with the shape the Rust passes. -/
theorem merkle_spec (roots : List (Digest256 × Nat × Nat × Nat)) (i : Nat)
    (t : transcript.Transcript) (root : hash.Digest) (height : Std.Usize)
    (queries : Slice Std.U64) (row_words leaf_words : Std.Usize) (h : Transcript.WF t)
    (hc : t.checked = true) (hrow : row_words.val ≤ leaf_words.val)
    (hleaf : 8 * leaf_words.val ≤ Usize.max) (hheight : height.val ≤ 64)
    (hqueries : 2 * queries.length ≤ Usize.max)
    (hopenings : t.read.openings.length < Usize.max)
    (hroot : roots[i]? = some (toDigest root, height.val, leaf_words.val, row_words.val)) :
    ∃ r t', transcript.Transcript.merkle t root height queries row_words leaf_words = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge = t.sponge ∧
      Agrees toRows roots r t'
        (runV (VerifierProgram.queryOpenings i (queries.val.map (·.val))) (toVState roots t)) :=
  Opening.merkle_spec roots i t root height queries row_words leaf_words h hc hrow hleaf hheight
    hqueries hopenings hroot

/-- `sum`: the statement's `sumE`. -/
theorem sum_spec (values : Slice field.E) :
    ∃ c, transcript.sum values = ok c ∧ toE c = sumE (values.val.map toE) := Reads.sum_spec values

/-- **`Transcript::sumcheck_round_poly`** runs the statement's `sumcheckRoundPoly`. The Rust
panics on a count below the coefficients the claim fixes: the hypothesis. -/
theorem sumcheck_round_poly_spec (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (count : Std.Usize) (claim : field.E)
    (eq_factor : core.option.Option field.E) (h : Transcript.WF t)
    (hg : t.sponge.ground = none) (hcount : (if Option.isSome eq_factor then 1 else 2) ≤ count.val) :
    ∃ r t', transcript.Transcript.sumcheck_round_poly t count claim eq_factor = ok (r, t') ∧
      Transcript.WF t' ∧ t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees toEs roots r t'
        (runV (sumcheckRoundPoly count.val (toE claim) (Option.map toE eq_factor)) (toVState roots t)) :=
  Reads.sumcheck_round_poly_spec roots t count claim eq_factor h hg hcount

/-- **`Transcript::finish`**: `Ok` with what was read exactly when no byte is left, as the
statement's `runProof` accepts. -/
theorem finish_spec (t : transcript.Transcript) :
    ∃ r, transcript.Transcript.finish t = ok r ∧
      match r with
      | .Ok read => read = t.read ∧ (bytes t.proof.val).isEmpty = true
      | .Err e => e = .ProofNotConsumed ∧ (bytes t.proof.val).isEmpty = false := Reads.finish_spec t

/-- **`sumcheck`** runs the statement's `sumcheck`. -/
theorem sumcheck_spec (roots : List (Digest256 × Nat × Nat × Nat)) (t : transcript.Transcript)
    (claim : field.E) (count : Std.Usize) (equalities : Slice (core.option.Option field.E))
    (h : Transcript.WF t) (hg : t.sponge.ground = none)
    (hcount : ∀ e ∈ equalities.val, (if Option.isSome e then 1 else 2) ≤ count.val) :
    ∃ r t', transcript.sumcheck t claim count equalities = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      Agrees (fun p : alloc.vec.Vec field.E × field.E ↦ (toEs p.1, toE p.2)) roots r t'
        (runV (LeanVM.Protocol.Verifier.sumcheck (toE claim) count.val
          (equalities.val.map (Option.map toE))) (toVState roots t)) :=
  Reads.sumcheck_spec roots t claim count equalities h hg hcount

/-! ## What `Read` derives -/

/-- `Read::default`: nothing read. -/
theorem read_default_spec :
    ∃ r, transcript.Read.Insts.CoreDefaultDefault.default = ok r ∧ toRead r = {} :=
  Reads.read_default_spec

/-- `Read::clone` returns the record. -/
theorem read_clone_spec (r : transcript.Read) :
    transcript.Read.Insts.CoreCloneClone.clone r = ok r := Reads.read_clone_spec r

/-- `Read::eq` is equality. -/
theorem read_eq_spec (a b : transcript.Read) :
    ∃ r, transcript.Read.Insts.CoreCmpPartialEqRead.eq a b = ok r ∧ (r = true ↔ a = b) :=
  Reads.read_eq_spec a b

end Transcript

end VerifierProofs
