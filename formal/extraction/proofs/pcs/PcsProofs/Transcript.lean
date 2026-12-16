import PcsProofs.Transcript.Grind

/-!
# `fiat_shamir_prover`: the prover's transcript

Every operation of the prover's transcript the WHIR prover calls, in two layers.

The sponge (`FiatShamirState`): `duplex`, `absorb` and `sample` are the statement's `duplex`,
`absorb` and `squeeze` over Keccak-f[1600] on the sponge the Rust one stands for (`FsIs`).

The transport (`ProverState`): each operation moves the Rust transcript one move of the script
and of the verifier's program along the statement's run (`At`, `Run.lean`). `add_scalar` is a
`send` against a `read`, `sample` a `sample` against a `sample`, `add_root` a `commit` against a
`commit`, `add_merkle_opening` a `query` against a `query`, `grind` a `grind` against a `grind`.
The grind rests on the specification of `GrindSpec.lean`: the statement's search takes the
smallest nonce below `fuel` that passes, the Rust's the smallest that passes, and `At` says the
statement's found one.

`add_round_poly` is stated on the Rust alone, as the `add_scalars` of the coefficients it sends:
which coefficient a round leaves out is the statement's `wire`.

`At` carries that the proof, with one byte for each opening the transcript holds, fits a `usize`.
`add_merkle_opening` holds one opening more and leaves the proof as it is, so it asks for the
room (`hroom`).

The proofs are in `Transcript/`: `Sponge.lean` (the sponge), `Library.lean` (the library models),
`Moves.lean` (the transport), `Grind.lean` (the grind).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open fiat_shamir_prover fiat_shamir_prover.transcript

namespace PcsProofs.Transcript

/-! ## The sponge -/

/-- **`duplex` is the statement's**: the permutation of the waiting scalars over the capacity,
and the challenge its output gives. -/
theorem duplex_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) :
    ∃ c fs', FiatShamirState.duplex scalar fs = ok (c, fs') ∧
      FsIs fs' (Id.run (duplex perm sp)) ∧
      toE c = challengeOf (Id.run (duplex perm sp)).state := by
  obtain ⟨c, fs', h1, h2, h3, -, -⟩ := Sponge.duplex_spec fs sp h
  exact ⟨c, fs', h1, h2, h3⟩

/-- **`absorb` is the statement's**, where no ground challenge waits: the Rust asserts there is
none. -/
theorem absorb_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) (hg : fs.ground = none) (x : F192)
    (tag : Std.U64) :
    ∃ fs', FiatShamirState.absorb scalar fs x tag = ok fs' ∧
      FsIs fs' (Id.run (absorb perm sp (toE x) tag.val)) ∧ fs'.ground = none :=
  Sponge.absorb_spec fs sp h hg x tag

/-- **`sample` is the statement's `squeeze`**: the ground challenge if one waits, else a
permutation's. No ground challenge waits after it. -/
theorem sample_spec (fs : FS) (sp : Sponge) (h : FsIs fs sp) :
    ∃ c fs', FiatShamirState.sample scalar fs = ok (c, fs') ∧
      FsIs fs' (Id.run (squeeze perm sp)).2 ∧ toE c = (Id.run (squeeze perm sp)).1 ∧
      fs'.ground = none :=
  Sponge.sample_spec fs sp h

/-! ## The transport -/

variable {α β : Type}

/-- **`add_scalar` is a `send` against a `read`.** -/
theorem add_scalar_at (fuel : Nat) (ps : PS) (x : F192) (kP : E → VerifierProgram α)
    (kS : Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps (.read kP) (.send (toE x) kS) cs proof) :
    ∃ ps', ProverState.add_scalar scalar search ps x = ok ps' ∧
      At fuel ps' (kP (toE x)) kS cs proof :=
  Moves.add_scalar_at fuel ps x kP kS cs proof h

/-- **`add_scalars` is the script's `sendList` against the program's `readScalars`.** -/
theorem add_scalars_at (fuel : Nat) (ps : PS) (xs : Slice F192)
    (kP : List E → VerifierProgram α) (kS : Unit → Script β) (cs : List (Tree × Nat))
    (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.readScalars xs.length).bind kP)
      ((Script.sendList (es xs.val)).bind kS) cs proof) :
    ∃ ps', ProverState.add_scalars scalar search ps xs = ok ps' ∧
      At fuel ps' (kP (es xs.val)) (kS ()) cs proof :=
  Moves.add_scalars_at fuel ps xs kP kS cs proof h

/-- **`add_round_poly` sends every coefficient but one**: the linear one in plain mode, the
constant one in equality mode. -/
theorem add_round_poly_eq (ps : PS) (coeffs : Slice F192) (eq : Bool) (h : 2 ≤ coeffs.length) :
    ∃ sent : Slice F192, sent.val = coeffs.val.eraseIdx (if eq then 0 else 1) ∧
      ProverState.add_round_poly scalar search ps coeffs eq =
        ProverState.add_scalars scalar search ps sent :=
  Moves.add_round_poly_eq ps coeffs eq h

/-- **`sample` is a `sample` against a `sample`**, the ground challenge taken if one waits. -/
theorem sample_at (fuel : Nat) (ps : PS) (kP : E → VerifierProgram α) (kS : E → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes) (h : AtG fuel ps (.sample kP) (.sample kS) cs proof) :
    ∃ c ps', ProverState.sample scalar search ps = ok (c, ps') ∧
      At fuel ps' (kP (toE c)) (kS (toE c)) cs proof :=
  Moves.sample_at fuel ps kP kS cs proof h

/-- **`sample_vec` is the script's `sampleN` against the program's `sampleChallenges`.** -/
theorem sample_vec_at (fuel : Nat) (ps : PS) (n : Std.Usize) (kP : List E → VerifierProgram α)
    (kS : List E → Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.sampleChallenges n.val).bind kP)
      ((Script.sampleN n.val).bind kS) cs proof) :
    ∃ v ps', ProverState.sample_vec scalar search ps n = ok (v, ps') ∧ v.length = n.val ∧
      At fuel ps' (kP (es v.val)) (kS (es v.val)) cs proof :=
  Moves.sample_vec_at fuel ps n kP kS cs proof h

/-- **`add_root` is a `commit` against a `commit`**, for the root of the tree the run builds of
the script's matrix. The tree joins the run's. -/
theorem add_root_at (fuel : Nat) (ps : PS) (root : Array Std.U8 32#usize) (ht width row : Nat)
    (word : Word) (kP : VerifierProgram α) (kS : Script β) (cs : List (Tree × Nat))
    (proof : Bytes) (hroot : VerifierProofs.toDigest root = (Id.run (buildTreeM perm ht word)).root)
    (h : At fuel ps (.commit ht width row kP) (.commit word kS) cs proof) :
    ∃ ps', ProverState.add_root scalar search ps root = ok ps' ∧
      At fuel ps' kP kS (cs ++ [(Id.run (buildTreeM perm ht word), row)]) proof :=
  Moves.add_root_at fuel ps root ht width row word kP kS cs proof hroot h

/-- **`add_merkle_opening` is a `query` against a `query`**, for the pruned opening of the
queried tree at the program's positions, where the transcript has room for one more opening. The
script continues with the rows there. -/
theorem add_merkle_opening_at (fuel : Nat) (ps : PS) (opening : alloc.vec.Vec Std.U8) (i : Nat)
    (positions : List Nat) (kP : List (List K) → VerifierProgram α)
    (kS : List (List K) → Script β) (cs : List (Tree × Nat)) (proof : Bytes) (tree : Tree)
    (row : Nat) (hcs : cs[i]? = some (tree, row))
    (hopening : bytes opening.val = tree.openingBytes row positions)
    (hroom : proof.length + ps.openings.val.length + 1 < Usize.max)
    (h : At fuel ps (.query i positions kP) (.query kS) cs proof) :
    ∃ ps', ProverState.add_merkle_opening scalar search ps opening = ok ps' ∧
      At fuel ps' (kP (positions.map fun q ↦ tree.word (q % 2 ^ tree.height)))
        (kS (positions.map fun q ↦ tree.word (q % 2 ^ tree.height))) cs proof :=
  Moves.add_merkle_opening_at fuel ps opening i positions kP kS cs proof tree row hcs hopening
    hroom h

/-- **`grind` is the script's `grindBits` against the program's `grindProofOfWork`**: nothing
at zero bits, else the smallest nonce that passes, which is the one the statement's search finds
below `fuel`. A ground challenge may wait after it. -/
theorem grind_at (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (ps : PS) (bits : Std.U32)
    (hbits : bits.val < 64) (kP : Unit → VerifierProgram α) (kS : Unit → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.grindProofOfWork bits.val).bind kP)
      ((Script.grindBits bits.val).bind kS) cs proof) :
    ∃ ps', ProverState.grind scalar search ps bits = ok ps' ∧
      AtG fuel ps' (kP ()) (kS ()) cs proof :=
  Grind.grind_at fuel hfuel ps bits hbits kP kS cs proof h

/-- **`into_proof` returns the proof the transcript holds**, when it fits a `Vec`. -/
theorem into_proof_spec (ps : PS) (h : (proofOf ps).length ≤ Usize.max) :
    ∃ v, ProverState.into_proof scalar search ps = ok v ∧ bytes v.val = proofOf ps :=
  Moves.into_proof_spec ps h

end PcsProofs.Transcript
