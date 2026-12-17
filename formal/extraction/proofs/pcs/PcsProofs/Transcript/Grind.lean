import PcsProofs.Transcript.Moves

/-!
# The grind, as a move of the run

`ProverState::grind` against the statement's proof-of-work search (`findNonceM`,
`formal/Statement/Prover/Run.lean`). The Rust search is opaque, with the specification of
`GrindSpec.lean`: it returns the least nonce that passes. A nonce passes the Rust predicate
exactly when it passes the statement's (`passes_iff`), and the statement's search returns the
least one below `fuel` (`searchM_some`), so the two take the same nonce.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm lane toState)
open fiat_shamir_prover fiat_shamir_prover.transcript

namespace PcsProofs.Transcript.Grind

variable {α β : Type}

theorem ds_pow_nonce : DS_POW_NONCE = 4#u64 := by
  unfold DS_POW_NONCE
  rfl

/-- The scalar the Rust absorbs for the nonce `m` is the statement's `nonceOf m`. -/
theorem toE_nonce (m : Std.U64) : toE ⟨m, 0#u64, 0#u64⟩ = nonceOf m.val := by
  show (⟨⟨lane m⟩, ⟨lane 0#u64⟩, ⟨lane 0#u64⟩⟩ : E) = E.ofLimbs (K.ofBits m.val) 0 0
  rw [← VerifierProofs.Transcript.Duplex.lane_tag m]
  rfl

/-! ## The statement's search -/

theorem id_bind_run {γ δ : Type} (x : Id γ) (f : γ → Id δ) :
    Id.run (x >>= f) = Id.run (f (Id.run x)) := rfl

/-- A turn of the statement's search: the nonce `n` if it passes, else the search from `n + 1`. -/
theorem searchM_succ (bits : ℕ) (sp : Sponge) (n c : ℕ) :
    Id.run (searchM perm bits sp n (c + 1)) =
      if powOk bits (Id.run (absorbNonce perm sp (nonceOf n))).1 then some (nonceOf n)
      else Id.run (searchM perm bits sp (n + 1) c) := by
  rw [searchM, id_bind_run]
  by_cases hp : powOk bits (Id.run (absorbNonce perm sp (nonceOf n))).1 = true
  · rw [ite_eq_left hp, ite_eq_left hp]
    rfl
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- **The statement's search returns the least nonce that passes**, from `n` on. -/
theorem searchM_some (bits : ℕ) (sp : Sponge) : ∀ (count n : ℕ) (e : E),
    Id.run (searchM perm bits sp n count) = some e →
    ∃ k, n ≤ k ∧ k < n + count ∧ e = nonceOf k ∧
      powOk bits (Id.run (absorbNonce perm sp (nonceOf k))).1 = true ∧
      ∀ j, n ≤ j → j < k → powOk bits (Id.run (absorbNonce perm sp (nonceOf j))).1 = false := by
  intro count
  induction count with
  | zero =>
    intro n e h
    rw [searchM] at h
    cases h
  | succ c ih =>
    intro n e h
    rw [searchM_succ] at h
    by_cases hp : powOk bits (Id.run (absorbNonce perm sp (nonceOf n))).1 = true
    · rw [ite_eq_left hp] at h
      cases h
      exact ⟨n, le_rfl, by omega, rfl, hp, fun j h1 h2 ↦ by omega⟩
    · rw [ite_eq_right hp] at h
      obtain ⟨k, hk1, hk2, he, hpk, hleast⟩ := ih (n + 1) e h
      refine ⟨k, by omega, by omega, he, hpk, fun j h1 h2 ↦ ?_⟩
      by_cases hj : j = n
      · rw [hj]
        simpa using hp
      · exact hleast j (by omega) h2

/-! ## The Rust predicate -/

/-- **A candidate nonce's permutation**: absorbed under the nonce tag, the Rust state permutes
to one whose fourth lane is the statement's proof of work. -/
theorem probe (fs : FS) (sp : Sponge) (h : FsIs fs sp) (hg : fs.ground = none) (m : Std.U64) :
    ∃ fs1 s, FiatShamirState.absorb scalar fs ⟨m, 0#u64, 0#u64⟩ DS_POW_NONCE = ok fs1 ∧
      FsIs fs1 (Id.run (absorb perm sp (nonceOf m.val) dsPowNonce)) ∧ fs1.ground = none ∧
      keccak256.keccak_f fs1.state = ok s ∧
      lane s.val[3]! = (Id.run (absorbNonce perm sp (nonceOf m.val))).1 := by
  obtain ⟨fs1, habs, hfs1, hg1⟩ := Sponge.absorb_spec fs sp h hg ⟨m, 0#u64, 0#u64⟩ 4#u64
  rw [toE_nonce] at hfs1
  have hfs1 : FsIs fs1 (Id.run (absorb perm sp (nonceOf m.val) dsPowNonce)) := hfs1
  obtain ⟨s, hs, hst⟩ := Keccak256Proofs.keccak_f_eq fs1.state
  have hst' : toState s = keccakF1600 (toState fs1.state) := hst
  refine ⟨fs1, s, by rw [ds_pow_nonce]; exact habs, hfs1, hg1, hs, ?_⟩
  rw [VerifierProofs.Transcript.Duplex.absorbNonce_of]
  dsimp only
  rw [VerifierProofs.Transcript.Duplex.duplex_run]
  dsimp only
  rw [hfs1.input, ← hst', VerifierProofs.Hash.lane_toState s 3 (by decide)]

/-- **A nonce passes the Rust predicate exactly when it passes the statement's.** -/
theorem passes_iff (fs : FS) (sp : Sponge) (h : FsIs fs sp) (hg : fs.ground = none)
    (bits : Std.U32) (m : Std.U64) :
    PcsProofs.Grind.Passes scalar fs bits m ↔
      powOk bits.val (Id.run (absorbNonce perm sp (nonceOf m.val))).1 = true := by
  obtain ⟨fs1, s, habs, -, -, hs, hlane⟩ := probe fs sp h hg m
  have hpow : powOk bits.val (Id.run (absorbNonce perm sp (nonceOf m.val))).1 = true ↔
      (s.val[3]!).val % 2 ^ bits.val = 0 := by
    rw [← hlane]
    simp only [powOk, decide_eq_true_eq]
    rfl
  rw [hpow]
  constructor
  · rintro ⟨z, fs1', s', hz, habs', hs', hmod⟩
    rw [Field.from_limbs_spec] at hz
    obtain rfl := RustM.ok_injective hz
    obtain rfl := RustM.ok_injective (habs.symm.trans habs')
    obtain rfl := RustM.ok_injective (hs.symm.trans hs')
    exact hmod
  · intro hmod
    exact ⟨_, fs1, s, Field.from_limbs_spec m 0#u64 0#u64, habs, hs, hmod⟩

/-! ## `grind` -/

/-- The sponge after a nonce: the permutation's, its challenge kept. -/
theorem absorbNonce_snd (sp : Sponge) (v : E) :
    (Id.run (absorbNonce perm sp v)).2 =
      { Id.run (duplex perm (Id.run (absorb perm sp v dsPowNonce))) with
        ground := some (challengeOf
          (Id.run (duplex perm (Id.run (absorb perm sp v dsPowNonce)))).state) } := rfl

/-- **`grind` is the script's `grindBits` against the program's `grindProofOfWork`**: nothing
at zero bits, else the smallest nonce that passes, which is the one the statement's search finds
below `fuel`. A ground challenge may wait after it. -/
theorem grind_at (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (ps : PS) (bits : Std.U32)
    (hbits : bits.val < 64) (kP : Unit → VerifierProgram α) (kS : Unit → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.grindProofOfWork bits.val).bind kP)
      ((Script.grindBits bits.val).bind kS) cs proof) :
    ∃ ps', ProverState.grind scalar search ps bits = ok ps' ∧
      AtG fuel ps' (kP ()) (kS ()) cs proof := by
  by_cases h0 : bits.val = 0
  · have hb : bits = 0#u32 := UScalar.eq_of_val_eq h0
    have hP : (VerifierProgram.grindProofOfWork bits.val).bind kP = kP () := by
      unfold VerifierProgram.grindProofOfWork
      rw [ite_eq_left h0]
      rfl
    have hS : (Script.grindBits bits.val).bind kS = kS () := by
      unfold Script.grindBits
      rw [ite_eq_left h0]
      rfl
    rw [hP, hS] at h
    refine ⟨ps, ?_, h.1⟩
    unfold ProverState.grind
    rw [hb]
    exact Keccak256Proofs.bind_of_eq (PcsProofs.Grind.grind_zero scalar search ps.fs) _
  · obtain ⟨⟨sp, rest, hfs, hrun, hproof, hfit, hfit'⟩, hg⟩ := h
    have hP : (VerifierProgram.grindProofOfWork bits.val).bind kP = .grind bits.val (kP ()) := by
      unfold VerifierProgram.grindProofOfWork
      rw [ite_eq_right h0]
      rfl
    have hS : (Script.grindBits bits.val).bind kS = .grind (kS ()) := by
      unfold Script.grindBits
      rw [ite_eq_right h0]
      rfl
    rw [hP, hS, runTo] at hrun
    cases hfind : Id.run (findNonceM perm bits.val sp fuel) with
    | none =>
      rw [hfind] at hrun
      cases hrun
    | some e =>
      rw [hfind] at hrun
      obtain ⟨⟨rest', b⟩, hr, hrest⟩ := Option.map_eq_some_iff.mp hrun
      simp only [Script.afterGrind, Prod.mk.injEq] at hr hrest
      obtain ⟨rfl, rfl⟩ := hrest
      obtain ⟨k, -, hk, rfl, hpass, hleast⟩ := searchM_some bits.val sp fuel 0 e hfind
      have hk64 : k < 2 ^ 63 := by omega
      obtain ⟨n, hn⟩ : ∃ n : Std.U64, n.val = k :=
        ⟨UScalar.ofNatCore k (by show k < 2 ^ 64; omega), rfl⟩
      subst hn
      obtain ⟨fs1, s, habs, hfs1, hg1, -, -⟩ := probe ps.fs sp hfs hg n
      obtain ⟨c, fs2, hd, hfs2, hc, -, -⟩ := Sponge.duplex_spec fs1 _ hfs1
      have hgrind : FiatShamirState.grind scalar search ps.fs bits =
          ok (some n, { fs2 with ground := some c }) := by
        rw [PcsProofs.Grind.grind_least scalar search ps.fs bits n ⟨by omega, hbits⟩ hk64
          ((passes_iff ps.fs sp hfs hg bits n).mpr hpass)
          (fun m hm hpm ↦ by
            have := hleast m.val (Nat.zero_le _) hm
            rw [(passes_iff ps.fs sp hfs hg bits m).mp hpm] at this
            cases this)]
        exact (Keccak256Proofs.bind_of_eq (Field.from_limbs_spec n 0#u64 0#u64) _).trans
          ((Keccak256Proofs.bind_of_eq habs _).trans (Keccak256Proofs.bind_of_eq hd _))
      have hlen := Moves.toBytes_length (nonceOf n.val)
      have hl := hfit'
      simp only [List.length_append, Moves.bytes_length, hlen] at hl
      obtain ⟨v, hsend, hv⟩ := Moves.send_spec { ps with fs := { fs2 with ground := some c } }
        n 0#u64 0#u64 (by show ps.proof.val.length + 24 ≤ Usize.max; omega)
      refine ⟨{ ps with fs := { fs2 with ground := some c }, proof := v }, ?_,
        _, rest', ?_, hr, ?_, hfit, ?_⟩
      · unfold ProverState.grind
        exact (Keccak256Proofs.bind_of_eq hgrind _).trans hsend
      · rw [absorbNonce_snd]
        exact ⟨hfs2.input, hfs2.pending, hfs2.room, congrArg some hc.symm⟩
      · rw [hproof]
        show _ = bytes v.val ++ rest' ++ openingsOf ps
        rw [hv]
        simp only [List.append_assoc]
        rw [← toE_nonce n]
        rfl
      · have hpre : bytes v.val ++ rest' =
            bytes ps.proof.val ++ ((nonceOf n.val).toBytes ++ rest') := by
          rw [hv]
          simp only [List.append_assoc]
          rw [← toE_nonce n]
          rfl
        show (bytes v.val ++ rest').length + ps.openings.val.length < Usize.max
        rw [hpre]
        exact hfit'

end PcsProofs.Transcript.Grind
