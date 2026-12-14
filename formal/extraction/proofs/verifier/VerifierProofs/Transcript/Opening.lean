import VerifierProofs.Transcript.OpeningPaths
import VerifierProofs.Transcript.Distinct

/-!
# Opening a commitment

`Transcript::merkle` of `crates/verifier/src/transcript.rs`, as extracted, against the statement's
`openWith` (`formal/Statement/Verifier/Transcript.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (sumE sumcheckRoundPoly polyEval)
open Keccak256Proofs (bytes spec_of_exists)
open Keccak256Proofs.Permutation (exists_of_spec)
open verifier

namespace VerifierProofs.Transcript.Opening

/-- What `Transcript::merkle` returns, against the statement's `openWith`. -/
def OpenPost (t : transcript.Transcript) (root : hash.Digest) (height : Std.Usize)
    (queries : Slice Std.U64) (row_words leaf_words : Std.Usize)
    (p : core.result.Result (alloc.vec.Vec (alloc.vec.Vec field.K)) VerifierError ×
      transcript.Transcript) : Prop :=
  Transcript.WF p.2 ∧ p.2.checked = t.checked ∧ p.2.sponge = t.sponge ∧
    p.2.read.scalars = t.read.scalars ∧
    match p.1 with
    | .Ok rows => ∃ paths : alloc.vec.Vec merkle.MerklePath,
        p.2.read.openings.val = t.read.openings.val ++ [paths] ∧
        toRows rows = (paths.val.map toOpening).map (·.leaf) ∧
        Id.run (openWith perm (toDigest root) height.val leaf_words.val row_words.val
          (queries.val.map (·.val)) (bytes t.proof.val)) =
          some (paths.val.map toOpening, bytes p.2.proof.val)
    | .Err _ => p.2.read = t.read ∧
        Id.run (openWith perm (toDigest root) height.val leaf_words.val row_words.val
          (queries.val.map (·.val)) (bytes t.proof.val)) = none

/-- A frame keeps a transcript well formed. -/
theorem Frame.wf {t t' : transcript.Transcript} (h : Frame t t') (hw : Transcript.WF t) :
    Transcript.WF t' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨w1, w2⟩ := hw
  refine ⟨by rw [h1]; exact w1, ?_⟩
  rw [h2]
  scalar_tac

/-- `Transcript::merkle`, checked, against the statement's `openWith`: the positions, the leaves,
their digests, the climb, the check of the top and the paths, in the statement's order. -/
theorem merkle_wp (t : transcript.Transcript) (root : hash.Digest) (height : Std.Usize)
    (queries : Slice Std.U64) (row_words leaf_words : Std.Usize) (h : Transcript.WF t)
    (hc : t.checked = true) (hrow : row_words.val ≤ leaf_words.val)
    (hleaf : 8 * leaf_words.val ≤ Usize.max) (hheight : height.val ≤ 64)
    (hqueries : 2 * queries.length ≤ Usize.max)
    (hopenings : t.read.openings.length < Usize.max) :
    transcript.Transcript.merkle t root height queries row_words leaf_words
      ⦃ p => OpenPost t root height queries row_words leaf_words p ⦄ := by
  obtain ⟨pos, hpos, hsort, hasc, hmem⟩ := Distinct.distinct_ascending_spec queries
  unfold transcript.Transcript.merkle
  rw [hpos]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨s, s_post⟩
  step with merkle_leaves_spec t s row_words leaf_words hrow (by omega) as ⟨r, self1, hf1, hleaves⟩
  cases r with
  | Err e =>
    simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
    refine (WP.spec_ok _).2 ⟨hf1.wf h, hf1.3, hf1.1, by rw [hf1.2], hf1.2, ?_⟩
    simp only at hleaves
    rw [openWith_run, ← hsort, ← s_post, hleaves]
  | Ok lv =>
    simp only [branch_ok, Aeneas.Std.bind_ok]
    obtain ⟨hfold, hidx, hlens⟩ := hleaves
    step as ⟨i, i_post⟩
    step as ⟨nodes, nodes_post⟩
    step with hash_leaves_spec self1 lv i nodes i_post nodes_post
      (fun x hx ↦ by rw [hlens x hx]; exact hleaf) as ⟨s1, s2, r1, b, nodes1, e1, e2, e3, e4, hn1⟩
    subst e1 e2 e3 e4
    have hfst : (toNodes nodes1.val).map (·.1) = pos.val.map (·.val) := by
      rw [hn1, ← s_post, ← hidx]
      simp [toLeaves, leafNode, List.map_map]
    have hasc1 : Ascending (toNodes nodes1.val) := List.pairwise_map.mp (hfst ▸ hasc)
    have hposlen : pos.val.length ≤ queries.val.length := by
      have hnd : pos.val.Nodup := List.Nodup.of_map (f := fun x : Std.U64 ↦ x.val)
        (show (pos.val.map _).Nodup from hasc.imp Nat.ne_of_lt)
      exact (List.subperm_of_subset hnd fun q hq ↦ (hmem q).mp hq).length_le
    have hq2 : 2 * queries.val.length ≤ Usize.max := hqueries
    have hlen1 : 2 * nodes1.val.length ≤ Usize.max := by
      have := congrArg List.length hfst
      simp only [List.length_map, toNodes_length] at this
      omega
    have hopen : Id.run (openWith perm (toDigest root) height.val leaf_words.val row_words.val
        (queries.val.map (·.val)) (bytes t.proof.val)) =
        match Id.run (climbLevels perm height.val (toNodes nodes1.val) (bytes self1.proof.val)) with
        | none => none
        | some (levels, top, bs2) =>
          if top.all (·.2 = toDigest root) then
            some ((queries.val.map (·.val)).map (openingOf (toLeaves lv.val) levels), bs2)
          else none := by
      rw [openWith_run, ← hsort, ← s_post, hfold, hn1]
      rfl
    step with merkle_levels_spec self1 nodes1 height hlen1 hasc1 as ⟨r2, self2, hf2, hlevels⟩
    have hf := hf1.trans hf2
    cases r2 with
    | Err e =>
      simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
      refine (WP.spec_ok _).2 ⟨hf.wf h, hf.3, hf.1, by rw [hf.2], hf.2, ?_⟩
      simp only at hlevels
      rw [hopen, hlevels]
    | Ok v =>
      obtain ⟨nodes2, levels⟩ := v
      simp only [branch_ok, Aeneas.Std.bind_ok]
      obtain ⟨lvls, hclimb, hlv⟩ := hlevels
      simp only at hclimb hlv
      rw [hclimb] at hopen
      step as ⟨i1, i1_post⟩
      step with top_spec self2 root nodes2 i1 i1_post as ⟨s3, s4, r3, b1, all_root, e1, e2, e3, e4, hall⟩
      subst e1 e2 e3 e4 hall
      have hb : self2.checked = true := by rw [hf.3, hc]
      unfold require
      by_cases htop : ((toNodes nodes2.val).all (·.2 = toDigest root)) = true
      · simp only [hb, htop, ↓reduceIte, Aeneas.Std.bind_ok, branch_ok]
        step as ⟨i2, i2_post⟩
        step as ⟨paths, paths_post⟩
        step as ⟨rows, rows_post⟩
        step as ⟨iter, iter_post⟩
        obtain ⟨hlvlen, hparents⟩ := climb_parents _ _ _ _ _ _ hclimb
        obtain ⟨paths1, rows1, hloop, hpaths, hrows⟩ := queries_loop_spec lv levels lvls hlv
          (by omega) queries.val iter paths rows iter_post
          (fun q hq ↦ by
            have hqp : q ∈ pos.val := (hmem q).mpr hq
            refine ⟨?_, fun k pairs hk ↦ ?_⟩
            · obtain ⟨x, hx, hx1⟩ := List.mem_map.mp (by rw [hidx, s_post]; exact hqp)
              exact ⟨x, hx, hx1⟩
            · obtain ⟨n, hn, hnq⟩ := List.mem_map.mp
                (show q.val ∈ (toNodes nodes1.val).map (·.1) from
                  hfst ▸ List.mem_map_of_mem hqp)
              exact hnq ▸ hparents k pairs hk n hn)
          (by rw [paths_post]; scalar_tac) (by rw [rows_post, paths_post]; rfl)
        rw [hloop]
        simp only [Aeneas.Std.bind_ok]
        step with vec_push_spec self2.read.openings paths1 (by rw [hf.2]; exact hopenings)
          as ⟨v, v_post⟩
        refine ⟨⟨(hf.wf h).1, (hf.wf h).2⟩, hc.symm, hf.1,
          congrArg (·.scalars) hf.2, paths1, by rw [v_post, hf.2], ?_, ?_⟩
        · simp [toRows, hrows, toRow, toOpening, List.map_map]
        · rw [hopen]
          simp only [htop, ↓reduceIte]
          rw [paths_post] at hpaths
          simp [hpaths, List.map_map]
      · simp only [hb, htop, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, branch_err,
          from_residual_err]
        refine (WP.spec_ok _).2 ⟨⟨(hf.wf h).1, (hf.wf h).2⟩, hc.symm, hf.1,
          congrArg (·.scalars) hf.2, hf.2, ?_⟩
        rw [hopen]
        simp only [htop, Bool.false_eq_true, ↓reduceIte]

/-- The statement's run of a query of commitment `i`: its `openWith` on the bytes left, the
openings recorded. -/
theorem runV_query (s : VerifierProgramState) (i : Nat) (positions : List Nat) (root : Digest256)
    (height width row : Nat) (h : s.roots[i]? = some (root, height, width, row)) :
    runV (VerifierProgram.queryOpenings i positions) s =
      (Id.run (openWith perm root height width row positions s.proof)).map fun p ↦
        (p.1.map (·.leaf),
          { s with proof := p.2, read := { s.read with openings := s.read.openings ++ [p.1] } }) := by
  unfold runV VerifierProgram.queryOpenings
  rw [LeanVM.Protocol.Compile.run]
  simp only [h, Id.run_bind]
  rcases Id.run (openWith perm root height width row positions s.proof) with _ | ⟨openings, rest⟩ <;>
    rfl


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
            (queries.val.map (·.val)) (bytes t.proof.val)) = none := by
  obtain ⟨⟨r, t'⟩, hr, hp⟩ := exists_of_spec
    (merkle_wp t root height queries row_words leaf_words h hc hrow hleaf hheight hqueries hopenings)
  exact ⟨r, t', hr, hp⟩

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
        (runV (VerifierProgram.queryOpenings i (queries.val.map (·.val))) (toVState roots t)) := by
  obtain ⟨r, t', hr, hwf, hch, hsp, hsc, hm⟩ :=
    merkle_open_spec t root height queries row_words leaf_words h hc hrow hleaf hheight hqueries
      hopenings
  refine ⟨r, t', hr, hwf, hch, hsp, ?_⟩
  have hrun := runV_query (toVState roots t) i (queries.val.map (·.val)) _ _ _ _ hroot
  rw [show (toVState roots t).proof = bytes t.proof.val from rfl] at hrun
  cases r with
  | Ok rows =>
    obtain ⟨paths, ho, hrows, hopen⟩ := hm
    show _ = some (toRows rows, toVState roots t')
    rw [hrun, hopen]
    simp [hrows, toVState, toRead, hsp, hsc, ho]
  | Err e =>
    show _ = none
    rw [hrun, hm.2]
    rfl

end VerifierProofs.Transcript.Opening
