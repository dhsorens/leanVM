import PcsProofs.Transcript.Sponge
import PcsProofs.Transcript.Library
import VerifierProofs.FieldExtra
import PcsProofs.Monads
import PcsProofs.MerkleOpen

/-!
# The transport's moves

`ProverState`'s operations (`crates/fiat_shamir_prover/src/transcript.rs`), as extracted: each
moves the Rust transcript one move of the script and of the verifier's program along the
statement's run (`At`, `Run.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm lane toState)
open fiat_shamir_prover fiat_shamir_prover.transcript

namespace PcsProofs.Transcript.Moves

variable {α β : Type}

theorem bytes_append (a b : List Std.U8) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append

theorem bytes_length (a : List Std.U8) : (bytes a).length = a.length := List.length_map _

theorem toBytes_length (x : E) : (E.toBytes x).length = 24 := by
  simp [E.toBytes, VerifierProofs.K.toBytes_length]

theorem ds_observe : DS_OBSERVE = 1#u64 := by
  unfold DS_OBSERVE
  rfl

/-! ## `send` -/

/-- **`send` appends a scalar's 24 bytes to the proof**, where they fit. -/
theorem send_spec (ps : PS) (c0 c1 c2 : Std.U64) (h : ps.proof.val.length + 24 ≤ Usize.max) :
    ∃ v : alloc.vec.Vec Std.U8,
      ProverState.send scalar search ps (Array.make 3#usize [c0, c1, c2]) =
        ok { ps with proof := v } ∧
      bytes v.val = bytes ps.proof.val ++ E.toBytes ⟨⟨lane c0⟩, ⟨lane c1⟩, ⟨lane c2⟩⟩ := by
  obtain ⟨e, he, hev⟩ := VerifierProofs.E.new_spec c0 c1 c2
  obtain ⟨b, hb, hbv⟩ := VerifierProofs.E.to_bytes_spec e
  obtain ⟨v, hv, hvv⟩ := Library.extend_array ps.proof b h
  refine ⟨v, ?_, by rw [hvv, bytes_append, hbv, hev]⟩
  unfold ProverState.send
  rw [Keccak256Proofs.Hasher.array_index_usize _ 0#usize (by decide), Aeneas.Std.bind_ok,
    Keccak256Proofs.Hasher.array_index_usize _ 1#usize (by decide), Aeneas.Std.bind_ok,
    Keccak256Proofs.Hasher.array_index_usize _ 2#usize (by decide), Aeneas.Std.bind_ok]
  show (do
    let e ← verifier.field.E.new c0 c1 c2
    let a1 ← verifier.field.E.to_bytes e
    let v ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
      (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.U8 24#usize) ps.proof a1
    ok { ps with proof := v }) = _
  exact (Keccak256Proofs.bind_of_eq he _).trans
    ((Keccak256Proofs.bind_of_eq hb _).trans (Keccak256Proofs.bind_of_eq hv _))

/-! ## `add_scalar` -/

/-- **`add_scalar` is a `send` against a `read`.** -/
theorem add_scalar_at (fuel : Nat) (ps : PS) (x : F192) (kP : E → VerifierProgram α)
    (kS : Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps (.read kP) (.send (toE x) kS) cs proof) :
    ∃ ps', ProverState.add_scalar scalar search ps x = ok ps' ∧
      At fuel ps' (kP (toE x)) kS cs proof := by
  obtain ⟨⟨sp, rest, hfs, hrun, hproof, hfit, hfit'⟩, hg⟩ := h
  rw [runTo] at hrun
  obtain ⟨⟨rest', b⟩, hr, hrest⟩ := Option.map_eq_some_iff.mp hrun
  simp only [Script.msgOf, Script.afterSend, Prod.mk.injEq] at hr hrest
  obtain ⟨rfl, rfl⟩ := hrest
  obtain ⟨fs', habs, hfs', hg'⟩ := Sponge.absorb_spec ps.fs sp hfs hg x 1#u64
  have hlen := toBytes_length (toE x)
  have hl := hfit'
  simp only [List.length_append, bytes_length, hlen] at hl
  obtain ⟨v, hsend, hv⟩ := send_spec { ps with fs := fs' } x.c0 x.c1 x.c2
    (by show ps.proof.val.length + 24 ≤ Usize.max; omega)
  refine ⟨{ ps with fs := fs', proof := v }, ?_, ⟨_, rest', hfs', hr, ?_, hfit, ?_⟩, hg'⟩
  · unfold ProverState.add_scalar FiatShamirState.observe
    rw [ds_observe, habs, Aeneas.Std.bind_ok]
    exact (Keccak256Proofs.bind_of_eq (Field.to_limbs_spec x) _).trans hsend
  · rw [hproof]
    show _ = bytes v.val ++ rest' ++ openingsOf ps
    rw [hv]
    simp only [List.append_assoc]
    rfl
  · have hpre : bytes v.val ++ rest' = bytes ps.proof.val ++ ((toE x).toBytes ++ rest') := by
      rw [hv]
      simp only [List.append_assoc]
      rfl
    show (bytes v.val ++ rest').length + ps.openings.val.length < Usize.max
    rw [hpre]
    exact hfit'

/-! ## `add_scalars` -/

/-- `readScalars` of one more, before a continuation: a `read`, then the rest. -/
theorem readScalars_succ (n : ℕ) (kP : List E → VerifierProgram α) :
    (VerifierProgram.readScalars (n + 1)).bind kP =
      .read fun x ↦ (VerifierProgram.readScalars n).bind fun xs ↦ kP (x :: xs) := by
  show VerifierProgram.read
    (fun x ↦ ((VerifierProgram.readScalars n).bind fun xs ↦ .ret (x :: xs)).bind kP) = _
  congr 1
  funext x
  exact program_bind_assoc _ _ _

/-- The loop of `add_scalars` sends the scalars left. -/
theorem add_scalars_loop_at (fuel : Nat) (cs : List (Tree × Nat)) (proof : Bytes) :
    ∀ (l : List F192) (it : core.slice.iter.Iter F192) (ps : PS)
      (kP : List E → VerifierProgram α) (kS : Unit → Script β), it.val = l →
      At fuel ps ((VerifierProgram.readScalars l.length).bind kP)
        ((Script.sendList (es l)).bind kS) cs proof →
      ∃ ps', ProverState.add_scalars_loop scalar search it ps = ok ps' ∧
        At fuel ps' (kP (es l)) (kS ()) cs proof := by
  intro l
  induction l with
  | nil =>
    intro it ps kP kS hl h
    refine ⟨ps, ?_, h⟩
    unfold ProverState.add_scalars_loop
    refine Keccak256Proofs.Permutation.loop_done _ (it, ps) ps ?_
    show ProverState.add_scalars_loop.body scalar search it ps = _
    unfold ProverState.add_scalars_loop.body
    exact Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Duplex.iter_next_nil it hl) _
  | cons x l ih =>
    intro it ps kP kS hl h
    obtain ⟨it', hnext, hl'⟩ := VerifierProofs.Transcript.Duplex.iter_next_cons it x l hl
    rw [List.length_cons, readScalars_succ] at h
    obtain ⟨ps1, hadd, h1⟩ := add_scalar_at fuel ps x _ _ cs proof h
    obtain ⟨ps', hloop, h'⟩ := ih it' ps1 (fun xs ↦ kP (toE x :: xs)) kS hl' h1
    refine ⟨ps', ?_, h'⟩
    unfold ProverState.add_scalars_loop at hloop ⊢
    refine (Keccak256Proofs.Permutation.loop_cont _ (it, ps) (it', ps1) ?_).trans hloop
    show ProverState.add_scalars_loop.body scalar search it ps = _
    unfold ProverState.add_scalars_loop.body
    exact (Keccak256Proofs.bind_of_eq hnext _).trans (Keccak256Proofs.bind_of_eq hadd _)

/-- **`add_scalars` is the script's `sendList` against the program's `readScalars`.** -/
theorem add_scalars_at (fuel : Nat) (ps : PS) (xs : Slice F192)
    (kP : List E → VerifierProgram α) (kS : Unit → Script β) (cs : List (Tree × Nat))
    (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.readScalars xs.length).bind kP)
      ((Script.sendList (es xs.val)).bind kS) cs proof) :
    ∃ ps', ProverState.add_scalars scalar search ps xs = ok ps' ∧
      At fuel ps' (kP (es xs.val)) (kS ()) cs proof := by
  obtain ⟨ps', hloop, h'⟩ := add_scalars_loop_at fuel cs proof xs.val xs ps kP kS rfl h
  refine ⟨ps', ?_, h'⟩
  unfold ProverState.add_scalars
  exact (Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Reads.slice_into_iter xs) _).trans
    hloop

/-! ## `sample` -/

/-- The sponge's `sample`, as a move of the run. -/
theorem fs_sample_at (fuel : Nat) (ps : PS) (kP : E → VerifierProgram α) (kS : E → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes) (h : AtG fuel ps (.sample kP) (.sample kS) cs proof) :
    ∃ c fs', FiatShamirState.sample scalar ps.fs = ok (c, fs') ∧
      At fuel { ps with fs := fs' } (kP (toE c)) (kS (toE c)) cs proof := by
  obtain ⟨sp, rest, hfs, hrun, hproof, hfit⟩ := h
  rw [runTo] at hrun
  obtain ⟨c, fs', hs, hfs', hc, hg⟩ := Sponge.sample_spec ps.fs sp hfs
  refine ⟨c, fs', hs, ⟨_, rest, hfs', ?_, hproof, hfit⟩, hg⟩
  rw [hc]
  exact hrun

/-- **`sample` is a `sample` against a `sample`**, the ground challenge taken if one waits. -/
theorem sample_at (fuel : Nat) (ps : PS) (kP : E → VerifierProgram α) (kS : E → Script β)
    (cs : List (Tree × Nat)) (proof : Bytes) (h : AtG fuel ps (.sample kP) (.sample kS) cs proof) :
    ∃ c ps', ProverState.sample scalar search ps = ok (c, ps') ∧
      At fuel ps' (kP (toE c)) (kS (toE c)) cs proof := by
  obtain ⟨c, fs', hs, h'⟩ := fs_sample_at fuel ps kP kS cs proof h
  refine ⟨c, { ps with fs := fs' }, ?_, h'⟩
  unfold ProverState.sample
  exact Keccak256Proofs.bind_of_eq hs _

/-! ## `sample_vec` -/

/-- `sampleChallenges` of one more, before a continuation: a `sample`, then the rest. -/
theorem sampleChallenges_succ (n : ℕ) (kP : List E → VerifierProgram α) :
    (VerifierProgram.sampleChallenges (n + 1)).bind kP =
      .sample fun c ↦ (VerifierProgram.sampleChallenges n).bind fun xs ↦ kP (c :: xs) := by
  show VerifierProgram.sample
    (fun c ↦ ((VerifierProgram.sampleChallenges n).bind fun xs ↦ .ret (c :: xs)).bind kP) = _
  congr 1
  funext c
  exact program_bind_assoc _ _ _

/-- `sampleN` of one more, before a continuation: a `sample`, then the rest. -/
theorem sampleN_succ (n : ℕ) (kS : List E → Script β) :
    (Script.sampleN (n + 1)).bind kS =
      .sample fun c ↦ (Script.sampleN n).bind fun xs ↦ kS (c :: xs) := by
  show Script.sample (fun c ↦ ((Script.sampleN n).bind fun xs ↦ .ret (c :: xs)).bind kS) = _
  congr 1
  funext c
  exact script_bind_assoc _ _ _

/-- The loop of `sample_vec` draws the challenges left. -/
theorem sample_vec_loop_at (fuel : Nat) (cs : List (Tree × Nat)) (proof : Bytes) (n : Std.Usize) :
    ∀ (k : ℕ) (i : Std.Usize) (ps : PS) (out : alloc.vec.Vec F192)
      (kP : List E → VerifierProgram α) (kS : List E → Script β), i.val + k = n.val →
      out.val.length = i.val →
      At fuel ps ((VerifierProgram.sampleChallenges k).bind kP) ((Script.sampleN k).bind kS) cs
        proof →
      ∃ (v : alloc.vec.Vec F192) (fs' : FS) (l : List F192),
        FiatShamirState.sample_vec_loop scalar { start := i, «end» := n } ps.fs out =
          ok (v, fs') ∧
        v.val = out.val ++ l ∧ l.length = k ∧
        At fuel { ps with fs := fs' } (kP (es l)) (kS (es l)) cs proof := by
  intro k
  induction k with
  | zero =>
    intro i ps out kP kS hi _ h
    refine ⟨out, ps.fs, [], ?_, by simp, rfl, h⟩
    unfold FiatShamirState.sample_vec_loop
    refine Keccak256Proofs.Permutation.loop_done _ (_, ps.fs, out) (out, ps.fs) ?_
    show FiatShamirState.sample_vec_loop.body scalar _ ps.fs out = _
    unfold FiatShamirState.sample_vec_loop.body
    exact Keccak256Proofs.bind_of_eq (Keccak256Proofs.Permutation.range_stop i n (by omega)) _
  | succ k ih =>
    intro i ps out kP kS hi hout h
    obtain ⟨i', hi', -⟩ := Keccak256Proofs.range_next_lt i n (by omega)
    have hnext := Keccak256Proofs.Permutation.range_step i n i' (by omega) hi'
    rw [sampleChallenges_succ, sampleN_succ] at h
    obtain ⟨c, fs1, hs, h1⟩ := fs_sample_at fuel ps _ _ cs proof h.1
    obtain ⟨out1, hpush, hout1⟩ := VerifierProofs.Transcript.Reads.vec_push_eq out c
      (by have := n.hBounds; scalar_tac)
    obtain ⟨v, fs', l, hloop, hv, hl, h'⟩ := ih i' { ps with fs := fs1 } out1
      (fun xs ↦ kP (toE c :: xs)) (fun xs ↦ kS (toE c :: xs)) (by omega)
      (by rw [hout1]; simp; omega) h1
    refine ⟨v, fs', c :: l, ?_, by rw [hv, hout1]; simp, by simp [hl], h'⟩
    unfold FiatShamirState.sample_vec_loop at hloop ⊢
    refine (Keccak256Proofs.Permutation.loop_cont _ (_, ps.fs, out) (_, fs1, out1) ?_).trans hloop
    show FiatShamirState.sample_vec_loop.body scalar _ ps.fs out = _
    unfold FiatShamirState.sample_vec_loop.body
    exact (Keccak256Proofs.bind_of_eq hnext _).trans
      ((Keccak256Proofs.bind_of_eq hs _).trans (Keccak256Proofs.bind_of_eq hpush _))

/-- **`sample_vec` is the script's `sampleN` against the program's `sampleChallenges`.** -/
theorem sample_vec_at (fuel : Nat) (ps : PS) (n : Std.Usize) (kP : List E → VerifierProgram α)
    (kS : List E → Script β) (cs : List (Tree × Nat)) (proof : Bytes)
    (h : At fuel ps ((VerifierProgram.sampleChallenges n.val).bind kP)
      ((Script.sampleN n.val).bind kS) cs proof) :
    ∃ v ps', ProverState.sample_vec scalar search ps n = ok (v, ps') ∧ v.length = n.val ∧
      At fuel ps' (kP (es v.val)) (kS (es v.val)) cs proof := by
  obtain ⟨v, fs', l, hloop, hv, hl, h'⟩ := sample_vec_loop_at fuel cs proof n n.val 0#usize ps
    (Slice.new F192) kP kS (by simp) (by simp) h
  have hvl : v.val = l := by simpa using hv
  refine ⟨v, { ps with fs := fs' }, ?_, by show v.val.length = _; rw [hvl, hl], by rw [hvl]; exact h'⟩
  have hsv : FiatShamirState.sample_vec scalar ps.fs n = ok (v, fs') := by
    unfold FiatShamirState.sample_vec
    exact (Keccak256Proofs.bind_of_eq
      (VerifierProofs.Transcript.Reads.vec_with_capacity_eq F192 n) _).trans hloop
  unfold ProverState.sample_vec
  exact Keccak256Proofs.bind_of_eq hsv _

/-! ## `add_root` -/

/-- The loop of `add_root` observes the two halves. -/
theorem add_root_loop_eq (ps : PS) (it : core.array.iter.IntoIter F192 2#usize) (a0 a1 : F192)
    (fs1 fs2 : FS) (hit : it.val = [a0, a1])
    (h1 : FiatShamirState.absorb scalar ps.fs a0 1#u64 = ok fs1)
    (h2 : FiatShamirState.absorb scalar fs1 a1 1#u64 = ok fs2) :
    ProverState.add_root_loop (S := stable_primitives.transcript.Pool) scalar it ps =
      ok { ps with fs := fs2 } := by
  obtain ⟨it1, hn1, hit1⟩ :=
    VerifierProofs.Hash.Permutation.into_iter_next_cons (N := 2#usize) it a0 [a1] hit
  obtain ⟨it2, hn2, hit2⟩ :=
    VerifierProofs.Hash.Permutation.into_iter_next_cons (N := 2#usize) it1 a1 [] hit1
  have hn3 := VerifierProofs.Hash.Permutation.into_iter_next_nil (N := 2#usize) it2 hit2
  have hobs : ∀ (fs : FS) (x : F192) (fs' : FS),
      FiatShamirState.absorb scalar fs x 1#u64 = ok fs' →
      FiatShamirState.observe scalar fs x = ok fs' := by
    intro fs x fs' h
    unfold FiatShamirState.observe
    rw [ds_observe]
    exact h
  unfold ProverState.add_root_loop
  refine (Keccak256Proofs.Permutation.loop_cont _ (it, ps) (it1, { ps with fs := fs1 }) ?_).trans
    ((Keccak256Proofs.Permutation.loop_cont _ (it1, { ps with fs := fs1 })
      (it2, { ps with fs := fs2 }) ?_).trans
      (Keccak256Proofs.Permutation.loop_done _ (it2, { ps with fs := fs2 }) _ ?_))
  · show ProverState.add_root_loop.body scalar it ps = _
    unfold ProverState.add_root_loop.body
    exact (Keccak256Proofs.bind_of_eq hn1 _).trans
      (Keccak256Proofs.bind_of_eq (hobs _ _ _ h1) _)
  · show ProverState.add_root_loop.body scalar it1 { ps with fs := fs1 } = _
    unfold ProverState.add_root_loop.body
    exact (Keccak256Proofs.bind_of_eq hn2 _).trans
      (Keccak256Proofs.bind_of_eq (hobs _ _ _ h2) _)
  · show ProverState.add_root_loop.body scalar it2 { ps with fs := fs2 } = _
    unfold ProverState.add_root_loop.body
    exact Keccak256Proofs.bind_of_eq hn3 _

/-- **`add_root` is a `commit` against a `commit`**, for the root of the tree the run builds of
the script's matrix. The tree joins the run's. -/
theorem add_root_at (fuel : Nat) (ps : PS) (root : Array Std.U8 32#usize) (ht width row : Nat)
    (word : Word) (kP : VerifierProgram α) (kS : Script β) (cs : List (Tree × Nat))
    (proof : Bytes) (hroot : VerifierProofs.toDigest root = (Id.run (buildTreeM perm ht word)).root)
    (h : At fuel ps (.commit ht width row kP) (.commit word kS) cs proof) :
    ∃ ps', ProverState.add_root scalar search ps root = ok ps' ∧
      At fuel ps' kP kS (cs ++ [(Id.run (buildTreeM perm ht word), row)]) proof := by
  obtain ⟨⟨sp, rest, hfs, hrun, hproof, hfit, hfit'⟩, hg⟩ := h
  rw [runTo] at hrun
  simp only [Script.wordOf, Script.afterCommit] at hrun
  obtain ⟨⟨rest', b⟩, hr, hrest⟩ := Option.map_eq_some_iff.mp hrun
  simp only [Prod.mk.injEq] at hrest
  obtain ⟨rfl, rfl⟩ := hrest
  rw [← hroot] at hr hproof hfit'
  obtain ⟨a, ha, hav⟩ := MerkleOpen.hash_to_scalars_spec root
  obtain ⟨a0, a1, hlist⟩ : ∃ a0 a1, a.val = [a0, a1] := by
    have hlen : a.val.length = 2 := a.property
    match hm : a.val, hlen with
    | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  rw [hlist] at hav
  simp only [es, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hav
  obtain ⟨hav0, hav1⟩ := hav
  obtain ⟨fs1, habs1, hfs1, hg1⟩ := Sponge.absorb_spec ps.fs sp hfs hg a0 1#u64
  obtain ⟨fs2, habs2, hfs2, hg2⟩ := Sponge.absorb_spec fs1 _ hfs1 hg1 a1 1#u64
  rw [hav0] at hfs1 hfs2
  rw [hav1] at hfs2
  rw [VerifierProofs.Hash.digestBytes_toDigest] at hproof hfit'
  have hl := hfit'
  simp only [List.length_append, bytes_length, root.property] at hl
  obtain ⟨v, hext, hv⟩ := Library.extend_shared_array core.U8.Insts.CoreMarkerCopy ps.proof root
    (by have : (32#usize).val = 32 := rfl; omega)
  refine ⟨{ ps with fs := fs2, proof := v }, ?_, ⟨_, rest', hfs2, hr, ?_, hfit, ?_⟩, hg2⟩
  · unfold ProverState.add_root
    exact (Keccak256Proofs.bind_of_eq ha _).trans
      ((Keccak256Proofs.bind_of_eq (Library.array_into_iter a) _).trans
        ((Keccak256Proofs.bind_of_eq
          (add_root_loop_eq ps a.to_slice a0 a1 fs1 fs2 (by simpa using hlist) habs1 habs2) _).trans
          (Keccak256Proofs.bind_of_eq hext _)))
  · rw [hproof]
    show _ = bytes v.val ++ rest' ++ openingsOf ps
    rw [hv, bytes_append]
    simp only [List.append_assoc]
  · show (bytes v.val ++ rest').length + ps.openings.val.length < Usize.max
    rw [hv]
    simp only [List.length_append, bytes_length, root.property]
    omega

/-! ## `add_merkle_opening` -/

/-- The openings a transcript holds, one more held. -/
theorem openingsOf_push (ps : PS) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (opening : alloc.vec.Vec Std.U8) (hv : v.val = ps.openings.val ++ [opening]) :
    openingsOf { ps with openings := v } = bytes opening.val ++ openingsOf ps := by
  unfold openingsOf
  rw [hv]
  simp

/-- **`add_merkle_opening` is a `query` against a `query`**, for the pruned opening of the
queried tree at the program's positions, an opening of at least one byte. The
script continues with the rows there. -/
theorem add_merkle_opening_at (fuel : Nat) (ps : PS) (opening : alloc.vec.Vec Std.U8) (i : Nat)
    (positions : List Nat) (kP : List (List K) → VerifierProgram α)
    (kS : List (List K) → Script β) (cs : List (Tree × Nat)) (proof : Bytes) (tree : Tree)
    (row : Nat) (hcs : cs[i]? = some (tree, row))
    (hopening : bytes opening.val = tree.openingBytes row positions)
    (hroom : opening.val ≠ [])
    (h : At fuel ps (.query i positions kP) (.query kS) cs proof) :
    ∃ ps', ProverState.add_merkle_opening scalar search ps opening = ok ps' ∧
      At fuel ps' (kP (positions.map fun q ↦ tree.word (q % 2 ^ tree.height)))
        (kS (positions.map fun q ↦ tree.word (q % 2 ^ tree.height))) cs proof := by
  obtain ⟨⟨sp, rest, hfs, hrun, hproof, hfit, hfit'⟩, hg⟩ := h
  rw [runTo] at hrun
  simp only [hcs, Script.afterQuery] at hrun
  obtain ⟨⟨rest', b⟩, hr, hrest⟩ := Option.map_eq_some_iff.mp hrun
  simp only [Prod.mk.injEq] at hrest
  obtain ⟨rfl, rfl⟩ := hrest
  have hpos : 0 < (tree.openingBytes row positions).length := by
    rw [← hopening, bytes_length]
    exact List.length_pos_iff.mpr hroom
  simp only [List.length_append] at hfit'
  obtain ⟨v, hpush, hv⟩ := VerifierProofs.Transcript.Reads.vec_push_eq ps.openings opening
    (by omega)
  refine ⟨{ ps with openings := v }, ?_, ⟨sp, rest', hfs, hr, ?_, hfit, ?_⟩, hg⟩
  · unfold ProverState.add_merkle_opening
    exact Keccak256Proofs.bind_of_eq hpush _
  · rw [hproof, openingsOf_push ps v opening hv, hopening]
    show _ = bytes ps.proof.val ++ rest' ++ _
    simp only [List.append_assoc]
  · show (bytes ps.proof.val ++ rest').length + v.val.length < Usize.max
    rw [hv]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## `into_proof` -/

theorem bytes_flatMap (l : List (alloc.vec.Vec Std.U8)) :
    bytes (l.flatMap (·.val)) = l.flatMap fun o ↦ bytes o.val := List.map_flatMap

/-- The loop of `into_proof` appends the first `k` openings, the last of them first. -/
theorem into_proof_loop_spec (openings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ (k : ℕ) (i : Std.Usize) (acc : alloc.vec.Vec Std.U8), i.val = k →
      k ≤ openings.val.length →
      acc.val.length + ((openings.val.take k).reverse.flatMap (·.val)).length ≤ Usize.max →
      ∃ r : alloc.vec.Vec Std.U8, ProverState.into_proof_loop acc openings i = ok r ∧
        r.val = acc.val ++ (openings.val.take k).reverse.flatMap (·.val) := by
  intro k
  induction k with
  | zero =>
    intro i acc hi _ _
    refine ⟨acc, ?_, by simp⟩
    unfold ProverState.into_proof_loop
    refine Keccak256Proofs.Permutation.loop_done _ (acc, i) acc ?_
    show ProverState.into_proof_loop.body openings acc i = _
    unfold ProverState.into_proof_loop.body
    have hi0 : ¬ i > 0#usize := by scalar_tac
    rw [ite_eq_right hi0]
  | succ k ih =>
    intro i acc hi hk hfit
    obtain ⟨i1, hsub, hi1⟩ := VerifierProofs.Transcript.Reads.usize_sub_eq i 1#usize (by scalar_tac)
    have hk1 : i1.val = k := by rw [hi1, hi]; rfl
    have hlt : i1.val < openings.val.length := by omega
    have hidx := VerifierProofs.Field.vec_index openings i1 hlt
    have htake : (openings.val.take (k + 1)).reverse.flatMap (·.val) =
        (openings.val[i1.val]).val ++ (openings.val.take k).reverse.flatMap (·.val) := by
      subst hk1
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append]
      simp
    rw [htake, List.length_append] at hfit
    obtain ⟨acc1, hext, hacc1⟩ := VerifierProofs.Merkle.extend_from_slice_u8 acc
      openings.val[i1.val] (by show acc.val.length + (openings.val[i1.val]).val.length ≤ _; omega)
    obtain ⟨r, hr, hrv⟩ := ih i1 acc1 hk1 (by omega) (by rw [hacc1, List.length_append]; omega)
    refine ⟨r, ?_, by rw [hrv, hacc1, htake, List.append_assoc]⟩
    unfold ProverState.into_proof_loop at hr ⊢
    refine (Keccak256Proofs.Permutation.loop_cont _ (acc, i) (acc1, i1) ?_).trans hr
    show ProverState.into_proof_loop.body openings acc i = _
    unfold ProverState.into_proof_loop.body
    have hi0 : i > 0#usize := by scalar_tac
    rw [ite_eq_left hi0]
    exact (Keccak256Proofs.bind_of_eq hsub _).trans
      ((Keccak256Proofs.bind_of_eq hidx _).trans
        ((Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Reads.vec_deref_eq _) _).trans
          (Keccak256Proofs.bind_of_eq hext _)))

/-- **`into_proof` returns the proof the transcript holds**, when it fits a `Vec`. -/
theorem into_proof_spec (ps : PS) (h : (proofOf ps).length ≤ Usize.max) :
    ∃ v, ProverState.into_proof scalar search ps = ok v ∧ bytes v.val = proofOf ps := by
  have hof : openingsOf ps = bytes (ps.openings.val.reverse.flatMap (·.val)) :=
    (bytes_flatMap _).symm
  have hl : (proofOf ps).length =
      ps.proof.val.length + (ps.openings.val.reverse.flatMap (·.val)).length := by
    rw [proofOf, hof, List.length_append, bytes_length, bytes_length]
  obtain ⟨r, hr, hrv⟩ := into_proof_loop_spec ps.openings ps.openings.val.length
    (Slice.len ps.openings) ps.proof (by simp) le_rfl (by rw [List.take_length]; omega)
  rw [List.take_length] at hrv
  refine ⟨r, ?_, by rw [hrv, bytes_append, proofOf, hof]⟩
  unfold ProverState.into_proof
  exact (Keccak256Proofs.bind_of_eq (v := Slice.len ps.openings) rfl _).trans hr

/-! ## `add_round_poly` -/

/-- The iterator of `add_round_poly`'s loop. -/
abbrev EnumIter : Type := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter F192)

/-- The loop of `add_scalars` ends where no scalar is left. -/
theorem scalars_done (it : core.slice.iter.Iter F192) (ps : PS) (h : it.val = []) :
    ProverState.add_scalars_loop scalar search it ps = ok ps := by
  unfold ProverState.add_scalars_loop
  refine Keccak256Proofs.Permutation.loop_done _ (it, ps) ps ?_
  show ProverState.add_scalars_loop.body scalar search it ps = _
  unfold ProverState.add_scalars_loop.body
  exact Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Duplex.iter_next_nil it h) _

/-- A turn of the loop of `add_scalars`: `add_scalar` of the next scalar, then the loop. -/
theorem scalars_step (it it' : core.slice.iter.Iter F192) (ps : PS) (x : F192) (xs : List F192)
    (h : it.val = x :: xs) (h' : it'.val = xs) :
    ProverState.add_scalars_loop scalar search it ps = (do
      let ps1 ← ProverState.add_scalar scalar search ps x
      ProverState.add_scalars_loop scalar search it' ps1) := by
  obtain ⟨it1, hnext, hit1⟩ := VerifierProofs.Transcript.Duplex.iter_next_cons it x xs h
  obtain rfl : it1 = it' := Slice.ext it1 it' (hit1.trans h'.symm)
  unfold ProverState.add_scalars_loop
  refine Library.loop_bind _ (it, ps) (ProverState.add_scalar scalar search ps x)
    (fun c ↦ (it1, c)) ?_
  show ProverState.add_scalars_loop.body scalar search it ps = _
  unfold ProverState.add_scalars_loop.body
  exact Keccak256Proofs.bind_of_eq hnext _

/-- The loop of `add_round_poly` ends where no coefficient is left. -/
theorem round_done (it : EnumIter) (ps : PS) (f : Std.Usize) (h : it.iter.val = []) :
    ProverState.add_round_poly_loop scalar search it ps f = ok ps := by
  unfold ProverState.add_round_poly_loop
  refine Keccak256Proofs.Permutation.loop_done _ (it, ps) ps ?_
  show ProverState.add_round_poly_loop.body scalar search f it ps = _
  unfold ProverState.add_round_poly_loop.body
  exact Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Duplex.enum_next_nil it h) _

/-- A turn of the loop of `add_round_poly` on a coefficient it sends. -/
theorem round_send (it it' : EnumIter) (ps : PS) (f : Std.Usize) (x : F192)
    (hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F192) it =
      ok (some (it.count, x), it')) (hne : it.count ≠ f) :
    ProverState.add_round_poly_loop scalar search it ps f = (do
      let ps1 ← ProverState.add_scalar scalar search ps x
      ProverState.add_round_poly_loop scalar search it' ps1 f) := by
  unfold ProverState.add_round_poly_loop
  refine Library.loop_bind _ (it, ps) (ProverState.add_scalar scalar search ps x)
    (fun c ↦ (it', c)) ?_
  show ProverState.add_round_poly_loop.body scalar search f it ps = _
  unfold ProverState.add_round_poly_loop.body
  refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
  show (if it.count != f then _ else _) = _
  rw [ite_eq_left (bne_iff_ne.mpr hne)]

/-- A turn of the loop of `add_round_poly` on the coefficient it leaves out. -/
theorem round_skip (it it' : EnumIter) (ps : PS) (f : Std.Usize) (x : F192)
    (hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT F192) it =
      ok (some (it.count, x), it')) (heq : it.count = f) :
    ProverState.add_round_poly_loop scalar search it ps f =
      ProverState.add_round_poly_loop scalar search it' ps f := by
  unfold ProverState.add_round_poly_loop
  refine Keccak256Proofs.Permutation.loop_cont _ (it, ps) (it', ps) ?_
  show ProverState.add_round_poly_loop.body scalar search f it ps = _
  unfold ProverState.add_round_poly_loop.body
  refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
  show (if it.count != f then _ else _) = _
  rw [ite_eq_right (by simp [heq])]

/-- Past the coefficient left out, the loop of `add_round_poly` is `add_scalars`'s. -/
theorem round_after (f : Std.Usize) : ∀ (l : List F192) (it : EnumIter) (ps : PS),
    it.iter.val = l → f.val < it.count.val → it.count.val + l.length ≤ Usize.max →
    ProverState.add_round_poly_loop scalar search it ps f =
      ProverState.add_scalars_loop scalar search it.iter ps := by
  intro l
  induction l with
  | nil =>
    intro it ps hl _ _
    rw [round_done it ps f hl, scalars_done it.iter ps hl]
  | cons x l ih =>
    intro it ps hl hf hc
    simp only [List.length_cons] at hc
    obtain ⟨it', hnext, hl', hc'⟩ := Library.enum_next_cons it x l hl (by omega)
    rw [round_send it it' ps f x hnext (fun h ↦ by rw [h] at hf; omega),
      scalars_step it.iter it'.iter ps x l hl hl']
    have e : ∀ ps1, ProverState.add_round_poly_loop scalar search it' ps1 f =
        ProverState.add_scalars_loop scalar search it'.iter ps1 :=
      fun ps1 ↦ ih it' ps1 hl' (by omega) (by omega)
    simp only [e]

/-- Up to the coefficient left out, the loop of `add_round_poly` is `add_scalars`'s on the
coefficients without it. -/
theorem round_before (f : Std.Usize) : ∀ (l : List F192) (it : EnumIter) (ps : PS)
    (it2 : core.slice.iter.Iter F192), it.iter.val = l → it.count.val ≤ f.val →
    it.count.val + l.length ≤ Usize.max → it2.val = l.eraseIdx (f.val - it.count.val) →
    ProverState.add_round_poly_loop scalar search it ps f =
      ProverState.add_scalars_loop scalar search it2 ps := by
  intro l
  induction l with
  | nil =>
    intro it ps it2 hl _ _ h2
    rw [round_done it ps f hl, scalars_done it2 ps (by simpa using h2)]
  | cons x l ih =>
    intro it ps it2 hl hf hc h2
    simp only [List.length_cons] at hc
    obtain ⟨it', hnext, hl', hc'⟩ := Library.enum_next_cons it x l hl (by omega)
    by_cases heq : it.count = f
    · rw [round_skip it it' ps f x hnext heq, round_after f l it' ps hl' (by rw [hc', heq]; omega)
        (by omega)]
      congr 1
      refine Slice.ext _ _ (hl'.trans ?_)
      rw [h2, heq, Nat.sub_self, List.eraseIdx_cons_zero]
    · have hlt : it.count.val < f.val := by
        have : it.count.val ≠ f.val := fun h ↦ heq (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨d, hd⟩ : ∃ d, f.val - it.count.val = d + 1 := ⟨f.val - it.count.val - 1, by omega⟩
      rw [hd, List.eraseIdx_cons_succ] at h2
      have hlen : (l.eraseIdx d).length ≤ Usize.max :=
        (List.length_eraseIdx_le l d).trans (by omega)
      rw [round_send it it' ps f x hnext heq,
        scalars_step it2 (Slice.from _ hlen) ps x _ h2 (Keccak256Proofs.slice_from_val _ _)]
      have e : ∀ ps1, ProverState.add_round_poly_loop scalar search it' ps1 f =
          ProverState.add_scalars_loop scalar search (Slice.from _ hlen) ps1 :=
        fun ps1 ↦ ih it' ps1 _ hl' (by omega) (by omega)
          (by rw [Keccak256Proofs.slice_from_val, hc']; congr 1; omega)
      simp only [e]

/-- **`add_round_poly` sends every coefficient but one**: the linear one in plain mode, the
constant one in equality mode. -/
theorem add_round_poly_eq (ps : PS) (coeffs : Slice F192) (eq : Bool) (h : 2 ≤ coeffs.length) :
    ∃ sent : Slice F192, sent.val = coeffs.val.eraseIdx (if eq then 0 else 1) ∧
      ProverState.add_round_poly scalar search ps coeffs eq =
        ProverState.add_scalars scalar search ps sent := by
  have hlen : (coeffs.val.eraseIdx (if eq then 0 else 1)).length ≤ Usize.max :=
    (List.length_eraseIdx_le _ _).trans coeffs.property
  refine ⟨Slice.from _ hlen, Keccak256Proofs.slice_from_val _ _, ?_⟩
  have hge : coeffs.len ≥ 2#usize := by scalar_tac
  have hfixed : core.Usize.Insts.CoreConvertFromBool.from (¬ eq) =
      ok (if eq then 0#usize else 1#usize) := by
    cases eq <;> rfl
  have hR : ProverState.add_scalars scalar search ps (Slice.from _ hlen) =
      ProverState.add_scalars_loop scalar search (Slice.from _ hlen) ps := by
    unfold ProverState.add_scalars
    exact Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Reads.slice_into_iter _) _
  have hL : ProverState.add_round_poly scalar search ps coeffs eq =
      ProverState.add_round_poly_loop scalar search ⟨coeffs, 0#usize⟩ ps
        (if eq then 0#usize else 1#usize) := by
    unfold ProverState.add_round_poly
    refine (Keccak256Proofs.bind_of_eq (v := coeffs.len) rfl _).trans ?_
    simp only [massert, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    refine (Keccak256Proofs.bind_of_eq hfixed _).trans ?_
    refine (Keccak256Proofs.bind_of_eq (VerifierProofs.Transcript.Reads.slice_iter_eq coeffs) _).trans ?_
    exact Keccak256Proofs.bind_of_eq (v := (⟨coeffs, 0#usize⟩ : EnumIter)) rfl _
  rw [hL, hR]
  refine round_before _ coeffs.val ⟨coeffs, 0#usize⟩ ps _ rfl (by simp) (by simp) ?_
  rw [Keccak256Proofs.slice_from_val]
  cases eq <;> rfl

end PcsProofs.Transcript.Moves
