import PcsProofs.Merkle
import PcsProofs.WhirCommit.Words

/-!
# `whir.rs`: the commitments

The WHIR prover's commitments, against the statement's committed words
(`formal/Statement/Prover/Ntt.lean`) and their trees (`formal/Statement/Prover/Run.lean`).

`commit` encodes the stack's lanes and hashes a leaf per domain point: the oracle it returns
stands for the statement's tree of the stack's level-0 word (`stackWordFast`), the proof carrying
only the lanes that hold data. `commit_ext` does the same for a deeper level's `E` lanes, three
`K` words each (`levelWordFast`). `ProverData`'s `row`, `block_len`, `root` and `open` read an
oracle (`DataIs`, `Reps.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.WhirCommit

/-! ## A committed oracle -/

/-- **`row` is the row the proof carries**: the last `row` words of the statement's. -/
theorem row_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row)
    (q : Std.Usize) (hq : q.val < 2 ^ t.height) :
    ∃ s, whir.ProverData.row d q = ok s ∧
      ks s.val = (t.word q.val).drop ((t.word q.val).length - row) := by
  obtain ⟨hw, -⟩ := hd.width
  have hrl := row_le _ q.val row hq
  have hlen : d.codeword.val.length = row * 2 ^ t.height := hd.length
  have hfit : d.codeword.val.length ≤ Usize.max := d.codeword.property
  rw [Nat.mul_comm] at hlen
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_mul q d.row_words (by rw [hw]; omega)
  rw [hw] at hiv
  obtain ⟨s, hs, hsv⟩ := Ntt.vec_index_from d.codeword i (by
    show i.val ≤ d.codeword.val.length
    omega)
  obtain ⟨r, hr, hrv⟩ := Ntt.slice_range_to s d.row_words (by
    show d.row_words.val ≤ s.val.length
    rw [hsv, List.length_drop]
    omega)
  refine ⟨r, ?_, ?_⟩
  · unfold whir.ProverData.row
    rsteps [hi, hs]
    exact hr
  · rw [hrv, hsv, hiv, hw]
    exact hd.rows q.val hq

/-- **`block_len` is the tree's leaf count.** -/
theorem block_len_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row) :
    ∃ n, whir.ProverData.block_len d = ok n ∧ n.val = 2 ^ t.height := by
  obtain ⟨hw, hpos⟩ := hd.width
  have hlen : (Slice.len d.codeword).val = row * 2 ^ t.height := hd.length
  obtain ⟨n, hn, hnv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len d.codeword) d.row_words
    (by omega)
  refine ⟨n, ?_, by rw [hnv, hw, hlen, Nat.mul_div_cancel_left _ hpos]⟩
  unfold whir.ProverData.block_len
  rsteps [VerifierProofs.Library.vec_len d.codeword]
  exact hn

/-- **`root` is the statement's root.** -/
theorem root_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row) :
    ∃ r, whir.ProverData.root d = ok r ∧ VerifierProofs.toDigest r = t.root :=
  Merkle.root_spec d.tree t hd.tree

/-- **`open` is the statement's pruned opening** at positions inside the tree. -/
theorem open_data_spec (d : whir.ProverData) (t : Tree) (row : Nat) (hd : DataIs d t row)
    (queries : Slice Std.Usize) (hq : ∀ q ∈ queries.val, q.val < 2 ^ t.height) :
    ∃ v, whir.ProverData.open d queries = ok v ∧
      bytes v.val = t.openingBytes row (nats queries.val) :=
  Merkle.open_spec whir.ProverData.open.closure.Insts.CoreOpsFunctionFnTupleUsizeSharedSliceF64
    d.tree d queries t row hd.tree (fun q hq ↦ row_spec d t row hd q hq) hq

/-! ## The commitments -/

/-- A 64-bit `usize` holds `2^64 - 1`. -/
theorem usize_max (h64 : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  scalar_tac

/-- `(start..=end).contains(&x)` on `usize`. -/
theorem contains_usize (s e x : Std.Usize) :
    core.ops.range.RangeInclusive.contains core.Usize.Insts.CoreCmpPartialOrdUsize
        core.Usize.Insts.CoreCmpPartialOrdUsize core.Usize.Insts.CoreCmpPartialOrdUsize
        { start_ := s, end_ := e, exhausted := false } x =
      ok (decide (s.val ≤ x.val ∧ x.val ≤ e.val)) := by
  simp only [core.ops.range.RangeInclusive.contains,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound, Aeneas.Std.bind_ok,
    VerifierProofs.Layout.usize_le]
  by_cases h : s.val ≤ x.val <;> simp [h]

/-- The tree of the leaves `LeafHasher::hash` gives for a codeword whose rows, behind `pad`
zeros, are the rows of `word`, and the oracle the two make. -/
theorem data_is (hasher : merkle.LeafHasher) (row_words leaf_words : Std.Usize)
    (hnew : merkle.LeafHasher.new row_words leaf_words = ok hasher)
    (codeword : alloc.vec.Vec F64) (leaves : alloc.vec.Vec (Array Std.U8 32#usize))
    (height : ℕ) (word : Word) (hrow : 0 < row_words.val)
    (hleaves : leaves.val.length = 2 ^ height)
    (hcw : codeword.val.length = 2 ^ height * row_words.val)
    (hword : ∀ q, q < 2 ^ height → word q =
      List.replicate (leaf_words.val - row_words.val) 0 ++
        ks ((codeword.val.drop (q * row_words.val)).take row_words.val)) :
    ∃ s tree, merkle.LeafHasher.hash hasher codeword leaves = ok s ∧
      merkle.MerkleTree.from_leaves s = ok tree ∧
      DataIs { codeword, row_words, tree } (treeOf height word) row_words.val := by
  obtain ⟨s, hs, hsl, hsv⟩ := Merkle.leaf_hash_spec row_words leaf_words hasher hnew codeword
    leaves (by
      show codeword.val.length = leaves.val.length * row_words.val
      rw [hcw, hleaves])
  have hsl' : s.val.length = 2 ^ height := hsl.trans hleaves
  obtain ⟨tree, htree, -⟩ := Merkle.from_leaves_spec s height hsl'
  have hdig : (s.val.map VerifierProofs.toDigest).toArray =
      Id.run (leafDigestsM perm height word) := by
    rw [leafDigests_eq, hsv]
    refine congrArg List.toArray ?_
    rw [show leaves.length = 2 ^ height from hleaves]
    exact List.map_congr_left fun q hq ↦ by rw [hword q (List.mem_range.1 hq)]
  refine ⟨s, tree, hs, htree, Merkle.tree_is_of_leaves s height word tree hdig htree, ⟨rfl, hrow⟩,
    by show codeword.val.length = _; rw [hcw, Nat.mul_comm]; rfl, fun q hq ↦ ?_⟩
  have hq' : q < 2 ^ height := hq
  have hrl := row_le _ q row_words.val hq'
  show _ = (word q).drop ((word q).length - row_words.val)
  rw [hword q hq']
  refine (List.drop_left' ?_).symm
  simp only [List.length_append, List.length_replicate, ks, List.length_map, List.length_take,
    List.length_drop]
  omega

/-- **`commit` returns the oracle of the stack's level-0 word**: of `lanes` whole lanes of a
stack of `2^log_n` words, in the admissible window, the statement's tree of `stackWordFast` at
height `log_n - 6 + log_inv_rate`, the proof carrying `lanes` words a row. -/
theorem commit_spec (h64 : System.Platform.numBits = 64) (message : Slice F64)
    (log_n log_inv_rate : Std.Usize) (lanes : Nat)
    (hadm : Whir.Admissible log_n.val log_inv_rate.val)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hlen : message.length = lanes * 2 ^ (log_n.val - Whir.initialFold)) :
    ∃ d, whir.commit message log_n log_inv_rate = ok d ∧
      DataIs d (treeOf (log_n.val - Whir.initialFold + log_inv_rate.val)
        (stackWordFast log_n.val log_inv_rate.val (stackOf log_n.val message.val))) lanes := by
  obtain ⟨hμ1, hμ2, hR1, hR2⟩ := hadm
  obtain ⟨hl1, hl2⟩ := hlanes
  have hmax := usize_max h64
  have hfold : Whir.initialFold = 6 := rfl
  rw [show Whir.minLogStack = 16 from rfl] at hμ1
  rw [show Whir.maxLogStack = 30 from rfl] at hμ2
  rw [hfold] at hl2 hlen ⊢
  have hlen' : (Slice.len message).val = lanes * 2 ^ (log_n.val - 6) := hlen
  have hmin : verifier.whir.MIN_LOG_INV_RATE = 1#usize := by
    unfold verifier.whir.MIN_LOG_INV_RATE; rfl
  have hfac : verifier.whir.INITIAL_FOLDING_FACTOR.val = 6 := by
    simp [verifier.whir.INITIAL_FOLDING_FACTOR]
  have hpos : 0 < 2 ^ (log_n.val - 6) := Nat.two_pow_pos _
  have hm1 := Ntt.massert_true (log_inv_rate >= verifier.whir.MIN_LOG_INV_RATE) (by
    rw [hmin]; scalar_tac)
  have hm2 := Ntt.massert_true (log_n > verifier.whir.INITIAL_FOLDING_FACTOR) (by scalar_tac)
  obtain ⟨log_rows, hlr, hlrv⟩ := VerifierProofs.Field.usize_sub log_n
    verifier.whir.INITIAL_FOLDING_FACTOR (by omega)
  rw [hfac] at hlrv
  obtain ⟨n_lanes, hnl, hnlv⟩ := Ntt.usize_shr (Slice.len message) log_rows (by omega)
  rw [hlen', hlrv, Nat.mul_div_cancel _ hpos] at hnlv
  obtain ⟨i3, hi3, hi3v⟩ := Ntt.usize_shl n_lanes log_rows (by
    have := message.property
    rw [hnlv, hlrv, ← hlen']
    exact this) (by omega)
  have hm3 := Ntt.massert_true (Slice.len message = i3) (UScalar.eq_of_val_eq (by
    rw [hi3v, hnlv, hlrv, hlen']))
  obtain ⟨i4, hi4, hi4v⟩ := Ntt.usize_shl 1#usize verifier.whir.INITIAL_FOLDING_FACTOR (by
    rw [hfac, hmax]; decide) (by omega)
  have hi4v' : i4.val = 64 := by rw [hi4v, hfac]; rfl
  have hm4 := Ntt.massert_true (decide (1#usize.val ≤ n_lanes.val ∧ n_lanes.val ≤ i4.val) = true)
    (decide_eq_true ⟨by rw [hnlv]; exact hl1, by rw [hnlv, hi4v']; exact hl2⟩)
  obtain ⟨log_domain, hld, hldv⟩ := VerifierProofs.Field.usize_add log_rows log_inv_rate
    (by omega)
  rw [hlrv] at hldv
  obtain ⟨hasher, hnew⟩ := Merkle.leaf_hasher_new_spec n_lanes i4 (by omega) (by omega)
    (by omega)
  obtain ⟨anf, hanf, hdim, hntt⟩ := Ntt.standard_spec log_domain (by omega)
  have hdimv : anf.dim.val = log_n.val - 6 + log_inv_rate.val := by rw [hdim, hldv]
  have hpow : 2 ^ (log_n.val - 6 + log_inv_rate.val) ≤ 2 ^ 28 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨codeword, hcw, hcwl, hcwv⟩ := Ntt.lane_major_codeword_spec anf hntt message n_lanes
    log_inv_rate (log_n.val - 6) hdimv (by omega) (by rw [hnlv]; exact hlen) (by
      have := Nat.mul_le_mul hpow (show n_lanes.val ≤ 64 by omega)
      rw [hdimv]
      omega)
  rw [hdimv, hnlv] at hcwl hcwv
  obtain ⟨i5, hi5, hi5v⟩ := Ntt.usize_shl 1#usize log_domain (by
    rw [hldv, show (1#usize : Std.Usize).val = 1 from rfl]; omega) (by omega)
  rw [hldv, show (1#usize : Std.Usize).val = 1 from rfl, Nat.one_mul] at hi5v
  obtain ⟨a, ha, -⟩ := Keccak256Proofs.array_repeat 32#usize core.U8.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u8
  obtain ⟨leaves, hleaves, hleavesv⟩ := Pool.filled_spec
    (core.Array.Insts.CoreMarkerCopy 32#usize core.U8.Insts.CoreMarkerCopy) i5 a
  obtain ⟨s, tree, hs, htree, hdata⟩ := data_is hasher n_lanes i4 hnew codeword leaves
    (log_n.val - 6 + log_inv_rate.val)
    (stackWordFast log_n.val log_inv_rate.val (stackOf log_n.val message.val)) (by omega)
    (by rw [hleavesv, List.length_replicate, hi5v]) (by rw [hnlv]; exact hcwl)
    fun q hq ↦ by
      rw [hi4v', hnlv]
      exact stack_word log_n.val log_inv_rate.val lanes message.val codeword.val (by omega) hl2
        hlen hcwl hcwv q hq
  rw [hnlv] at hdata
  refine ⟨_, ?_, hdata⟩
  unfold whir.commit
  rsteps [(rfl : (pure verifier.whir.MIN_LOG_INV_RATE : RustM Std.Usize) = ok _), hm1,
    (rfl : (pure verifier.whir.INITIAL_FOLDING_FACTOR : RustM Std.Usize) = ok _), hm2, hlr,
    VerifierProofs.Library.slice_len message, hnl, hi3, hm3, hi4,
    (rfl : core.ops.range.RangeInclusive.new 1#usize i4 =
      ok { start_ := 1#usize, end_ := i4, exhausted := false }),
    contains_usize 1#usize i4 n_lanes, hm4, hld, hnew, hanf,
    hcw, hi5, ha, hleaves, VerifierProofs.Library.vec_deref codeword,
    VerifierProofs.Bus.vec_deref_mut leaves, hs, htree]
  rfl

/-- The limbs of a message, an entry at a time. -/
theorem limbs_loop : ∀ (rest : List F192) (iter : core.slice.iter.Iter F192)
    (words : alloc.vec.Vec F64), iter.val = rest →
    words.val.length + 3 * rest.length ≤ Usize.max →
    ∃ r, whir.commit_ext_loop iter words = ok r ∧
      r.val = words.val ++ rest.flatMap fun x ↦ [x.c0, x.c1, x.c2]
  | [], iter, words, hiter, _ => by
    refine ⟨words, ?_, by simp⟩
    unfold whir.commit_ext_loop
    refine Ntt.loop_done _ _ _ ?_
    show whir.commit_ext_loop.body iter words = _
    unfold whir.commit_ext_loop.body
    rsteps [VerifierProofs.Merkle.iter_next_nil iter hiter]
    rfl
  | x :: xs, iter, words, hiter, hfit => by
    obtain ⟨iter', hnext, hiter'⟩ := VerifierProofs.Merkle.iter_next_cons iter x xs hiter
    rw [List.length_cons] at hfit
    obtain ⟨w1, hw1, hw1v⟩ := VerifierProofs.Loops.vec_push words x.c0 (by
      show words.val.length < _; omega)
    obtain ⟨w2, hw2, hw2v⟩ := VerifierProofs.Loops.vec_push w1 x.c1 (by
      show w1.val.length < _; rw [hw1v, List.length_append, List.length_singleton]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := VerifierProofs.Loops.vec_push w2 x.c2 (by
      show w2.val.length < _
      rw [hw2v, hw1v, List.length_append, List.length_append, List.length_singleton,
        List.length_singleton]
      omega)
    obtain ⟨r, hr, hrv⟩ := limbs_loop xs iter' w3 hiter' (by
      rw [hw3v, hw2v, hw1v]
      simp only [List.length_append, List.length_singleton]
      omega)
    refine ⟨r, ?_, by
      rw [hrv, hw3v, hw2v, hw1v, List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    unfold whir.commit_ext_loop at hr ⊢
    refine (Ntt.loop_cont _ _ (iter', w3) ?_).trans hr
    show whir.commit_ext_loop.body iter words = _
    unfold whir.commit_ext_loop.body
    rsteps [hnext,
      (rfl : stable_primitives.field.gf2_64x3.F192.to_limbs x =
        ok (Array.make 3#usize [x.c0, x.c1, x.c2])),
      Field.index3_0 x.c0 x.c1 x.c2, hw1, Field.index3_1 x.c0 x.c1 x.c2, hw2,
      Field.index3_2 x.c0 x.c1 x.c2, hw3]
    rfl

/-- **`commit_ext` returns the oracle of a deeper level's word**: of a message of
`2^log_msg_cols` rows of `2^log_lanes` lanes, the statement's tree of `levelWordFast` at height
`log_msg_cols + log_inv_rate`, the proof carrying the whole row of three words a lane. -/
theorem commit_ext_spec (h64 : System.Platform.numBits = 64) (message : Slice F192)
    (log_msg_cols log_lanes log_inv_rate : Std.Usize)
    (hlen : message.length = 2 ^ (log_msg_cols.val + log_lanes.val))
    (hdim : log_msg_cols.val + log_inv_rate.val ≤ 63) (hlanes : log_lanes.val ≤ Whir.initialFold)
    (hfit : 3 * 2 ^ (log_msg_cols.val + log_inv_rate.val + log_lanes.val) ≤ 2 ^ 48) :
    ∃ d, whir.commit_ext message log_msg_cols log_lanes log_inv_rate = ok d ∧
      DataIs d (treeOf (log_msg_cols.val + log_inv_rate.val)
        (levelWordFast log_msg_cols.val log_lanes.val log_inv_rate.val (tableE message.val)))
        (3 * 2 ^ log_lanes.val) := by
  have hmax := usize_max h64
  rw [show Whir.initialFold = 6 from rfl] at hlanes
  have hlen' : (Slice.len message).val = 2 ^ (log_msg_cols.val + log_lanes.val) := hlen
  have hmsg : 2 ^ (log_msg_cols.val + log_lanes.val) ≤ Usize.max := by
    rw [← hlen']; exact message.property
  have hbits := Ntt.pow_fit _ hmsg
  have hle : 2 ^ (log_msg_cols.val + log_lanes.val) ≤
      2 ^ (log_msg_cols.val + log_inv_rate.val + log_lanes.val) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : 2 ^ (log_msg_cols.val + log_inv_rate.val + log_lanes.val) =
      2 ^ (log_msg_cols.val + log_inv_rate.val) * 2 ^ log_lanes.val := Nat.pow_add _ _ _
  have hl64 : 2 ^ log_lanes.val ≤ 64 := Nat.pow_le_pow_right (by decide) hlanes
  have hlpos : 0 < 2 ^ log_lanes.val := Nat.two_pow_pos _
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_add log_msg_cols log_lanes (by omega)
  obtain ⟨rv, hrvo, hrvv⟩ := Ntt.usize_shl 1#usize i (by
    rw [hiv, show (1#usize : Std.Usize).val = 1 from rfl]; omega) (by omega)
  have hm1 := Ntt.massert_true (Slice.len message = rv) (UScalar.eq_of_val_eq (by
    rw [hrvv, hiv, hlen', show (1#usize : Std.Usize).val = 1 from rfl, Nat.one_mul]))
  obtain ⟨log_domain, hld, hldv⟩ := VerifierProofs.Field.usize_add log_msg_cols log_inv_rate
    (by omega)
  obtain ⟨row_words, hrw, hrwv⟩ := Ntt.usize_shl 3#usize log_lanes (by
    rw [show (3#usize : Std.Usize).val = 3 from rfl]; omega) (by omega)
  rw [show (3#usize : Std.Usize).val = 3 from rfl] at hrwv
  obtain ⟨hasher, hnew⟩ := Merkle.leaf_hasher_new_spec row_words row_words (by omega)
    (Nat.le_refl _) (by omega)
  obtain ⟨i1, hi1, -⟩ := VerifierProofs.Field.usize_mul 3#usize (Slice.len message) (by
    rw [hlen', show (3#usize : Std.Usize).val = 3 from rfl]; omega)
  obtain ⟨words, hwords, hwordsv⟩ := limbs_loop message.val message (Slice.new F64) rfl (by
    show (Slice.new F64).val.length + 3 * message.val.length ≤ _
    rw [show message.val.length = _ from hlen, Slice.new_val, List.length_nil]
    omega)
  rw [Slice.new_val, List.nil_append] at hwordsv
  obtain ⟨anf, hanf, hdimeq, hntt⟩ := Ntt.standard_spec log_domain (by omega)
  have hdimv : anf.dim.val = log_msg_cols.val + log_inv_rate.val := by rw [hdimeq, hldv]
  have hwl : words.val.length = 3 * 2 ^ (log_msg_cols.val + log_lanes.val) := by
    rw [hwordsv, limbs_length, show message.val.length = _ from hlen]
  obtain ⟨codeword, hcw, hcwl, hcwv⟩ := Ntt.rows_codeword_spec anf hntt words row_words
    log_inv_rate log_msg_cols.val hdimv (by omega) (by
      show words.val.length = _
      rw [hwl, hrwv, Nat.pow_add]; ring) (by
      rw [hdimv, hrwv, show 2 ^ (log_msg_cols.val + log_inv_rate.val) * (3 * 2 ^ log_lanes.val) =
        3 * (2 ^ (log_msg_cols.val + log_inv_rate.val) * 2 ^ log_lanes.val) by ring, ← hsplit]
      omega)
  rw [hdimv, hrwv] at hcwl hcwv
  rw [hwordsv] at hcwv
  obtain ⟨i2, hi2, hi2v⟩ := Ntt.usize_shl 1#usize log_domain (by
    have : 2 ^ (log_msg_cols.val + log_inv_rate.val) ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by decide) hdim
    rw [hldv, show (1#usize : Std.Usize).val = 1 from rfl]; omega) (by omega)
  rw [hldv, show (1#usize : Std.Usize).val = 1 from rfl, Nat.one_mul] at hi2v
  obtain ⟨a, ha, -⟩ := Keccak256Proofs.array_repeat 32#usize core.U8.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u8
  obtain ⟨leaves, hleaves, hleavesv⟩ := Pool.filled_spec
    (core.Array.Insts.CoreMarkerCopy 32#usize core.U8.Insts.CoreMarkerCopy) i2 a
  obtain ⟨s, tree, hs, htree, hdata⟩ := data_is hasher row_words row_words hnew codeword leaves
    (log_msg_cols.val + log_inv_rate.val)
    (levelWordFast log_msg_cols.val log_lanes.val log_inv_rate.val (tableE message.val))
    (by omega) (by rw [hleavesv, List.length_replicate, hi2v]) (by rw [hrwv]; exact hcwl)
    fun q hq ↦ by
      rw [Nat.sub_self, List.replicate_zero, List.nil_append, hrwv]
      exact level_word log_msg_cols.val log_lanes.val log_inv_rate.val message.val codeword.val
        hlen hcwl hcwv q hq
  rw [hrwv] at hdata
  refine ⟨_, ?_, hdata⟩
  unfold whir.commit_ext
  rsteps [VerifierProofs.Library.slice_len message, hi, hrvo, hm1, hld, hrw, hnew, hi1,
    Ntt.with_capacity_eq F64 i1, VerifierProofs.Library.slice_into_iter message, hwords, hanf,
    VerifierProofs.Library.vec_deref words, hcw, hi2, ha, hleaves,
    VerifierProofs.Library.vec_deref codeword, VerifierProofs.Bus.vec_deref_mut leaves, hs, htree]
  rfl

end PcsProofs.WhirCommit
