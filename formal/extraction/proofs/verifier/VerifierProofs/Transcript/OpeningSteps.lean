import VerifierProofs.Transcript.Reads
import VerifierProofs.Transcript.OpeningSpec
import VerifierProofs.Transcript.OpeningLib

/-!
# The steps of `Transcript::merkle`

Each function the patched `merkle` is made of (`merkle_leaf`, `merkle_leaves`, `merkle_level`,
`parents`, `merkle_levels`, `position`, `merkle_path`), as extracted, against the piece of the
statement's `openWith` it computes.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Keccak256Proofs (bytes spec_of_exists)
open Keccak256Proofs.Permutation (exists_of_spec range_step range_stop loop_done loop_cont)
open verifier

namespace VerifierProofs.Transcript.Opening

/-! ## What the steps keep -/

/-- What every step of an opening keeps of the transcript: all but the bytes, which only
shorten. -/
structure Frame (t t' : transcript.Transcript) : Prop where
  sponge : t'.sponge = t.sponge
  read : t'.read = t.read
  checked : t'.checked = t.checked
  proof : t'.proof.length ≤ t.proof.length

theorem Frame.refl (t : transcript.Transcript) : Frame t t := ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Frame.trans {a b c : transcript.Transcript} (h1 : Frame a b) (h2 : Frame b c) :
    Frame a c :=
  ⟨h2.sponge.trans h1.sponge, h2.read.trans h1.read, h2.checked.trans h1.checked,
    Nat.le_trans h2.proof h1.proof⟩

/-- The statement's nodes a Rust list of nodes stands for. -/
def toNodes (nodes : List (Std.U64 × hash.Digest)) : List (Nat × Digest256) :=
  nodes.map fun n ↦ (n.1.val, toDigest n.2)

/-- The statement's leaves a Rust list of leaves stands for. -/
def toLeaves (leaves : List (Std.U64 × alloc.vec.Vec field.K)) : List (Nat × List K) :=
  leaves.map fun l ↦ (l.1.val, l.2.val.map toK)

/-- A loop over `s..e` that returns, at the end, a function of its state. -/
theorem range_loop' {β γ : Type}
    (body : core.ops.range.Range Std.Usize × β →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × β) γ))
    (e : Std.Usize) (inv : Nat → β → Prop) (fin : β → γ)
    (hdone : ∀ (i : Std.Usize) acc, e.val ≤ i.val →
      body ({ start := i, «end» := e }, acc) = ok (.done (fin acc)))
    (hstep : ∀ (i : Std.Usize) acc, i.val < e.val → inv i.val acc →
      ∃ (i' : Std.Usize) (acc' : β), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, acc) = ok (.cont ({ start := i', «end» := e }, acc')) ∧
        inv i'.val acc')
    (s : Std.Usize) (init : β) (hs : s.val ≤ e.val) (hinit : inv s.val init) :
    ∃ r, loop body ({ start := s, «end» := e }, init) = ok (fin r) ∧ inv e.val r := by
  suffices gen : ∀ (n : Nat) (i : Std.Usize) acc, e.val - i.val = n → i.val ≤ e.val →
      inv i.val acc → ∃ r, loop body ({ start := i, «end» := e }, acc) = ok (fin r) ∧ inv e.val r
    from gen _ s init rfl hs hinit
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hinv
    have hie : i.val = e.val := by omega
    exact ⟨acc, loop_done _ _ _ (hdone i acc (by omega)), hie ▸ hinv⟩
  | succ n ih =>
    intro i acc hn hle hinv
    obtain ⟨i', acc', hi', hbody, hinv'⟩ := hstep i acc (by omega) hinv
    rw [loop_cont _ _ _ hbody]
    exact ih i' acc' (by omega) (by omega) hinv'

/-! ## A leaf -/

/-- `Transcript::back`, as a step of an opening. -/
theorem back_step (t : transcript.Transcript) (n : Std.Usize) :
    transcript.Transcript.back t n ⦃ p => Frame t p.2 ∧
      match p.1 with
      | .Ok token =>
        takeBytesBack n.val (bytes t.proof.val) = some (bytes token.val, bytes p.2.proof.val)
      | .Err _ => takeBytesBack n.val (bytes t.proof.val) = none ⦄ := by
  obtain ⟨r, t', h, hs, hr, hc, hm⟩ := Reads.back_spec t n
  refine spec_of_exists ⟨(r, t'), h, ?_⟩
  cases r with
  | Ok token =>
    refine ⟨⟨hs, hr, hc, ?_⟩, hm⟩
    simp only [takeBytesBack] at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      have := congrArg List.length hm.2
      simp only [bytes, List.length_map, List.length_take] at this
      show t'.proof.val.length ≤ t.proof.val.length
      omega
    · cases hm
  | Err e =>
    obtain ⟨-, rfl, hm⟩ := hm
    exact ⟨Frame.refl _, hm⟩

attribute [scoped step] back_step

/-- One turn of `merkle_leaf`'s loop: word `i` of the row. -/
theorem leaf_body (t : transcript.Transcript) (row : Slice Std.U8) (i e s : Std.Usize)
    (leaf : alloc.vec.Vec field.K) (hi : i.val < e.val) (hs : s.val = i.val + 1)
    (hrow : 8 * e.val ≤ row.length) (hl : leaf.val.length < Usize.max) :
    ∃ leaf1 : alloc.vec.Vec field.K, ∃ w,
      transcript.Transcript.merkle_leaf_loop.body t row { start := i, «end» := e } leaf =
        ok (.cont ({ start := s, «end» := e }, leaf1)) ∧ leaf1.val = leaf.val ++ [w] ∧
        toK w = K.ofLane (littleEndianLane (bytes row.val) i.val) := by
  have h : transcript.Transcript.merkle_leaf_loop.body t row { start := i, «end» := e } leaf
      ⦃ r => ∃ leaf1 : alloc.vec.Vec field.K, ∃ w, r = .cont ({ start := s, «end» := e }, leaf1) ∧
        leaf1.val = leaf.val ++ [w] ∧
        toK w = K.ofLane (littleEndianLane (bytes row.val) i.val) ⦄ := by
    unfold transcript.Transcript.merkle_leaf_loop.body
    rw [range_step i e s hi hs]
    simp only [Aeneas.Std.bind_ok]
    have hrow' : 8 * e.val ≤ row.val.length := hrow
    step*
    · simp [s_post, List.slice]
      omega
    · refine ⟨_, _, rfl, leaf1_post, ?_⟩
      rw [i2_post, a_post, r_post1, s_post, Keccak256Proofs.Hasher.lane_slice (bytes row.val) _]
      simp [List.slice, bytes, List.map_take, List.map_drop, i_post, i1_post]
  obtain ⟨r, hr, leaf1, w, rfl, h1, h2⟩ := exists_of_spec h
  exact ⟨leaf1, w, hr, h1, h2⟩

/-- `merkle_leaf`'s loop: the row's words appended. -/
theorem leaf_loop_spec (t : transcript.Transcript) (row : Slice Std.U8) (n : Std.Usize)
    (leaf : alloc.vec.Vec field.K) (hrow : 8 * n.val ≤ row.length)
    (hl : leaf.val.length + n.val ≤ Usize.max) :
    transcript.Transcript.merkle_leaf_loop { start := 0#usize, «end» := n } t leaf row ⦃ p =>
      p.1 = t.proof ∧ p.2.1 = t.sponge ∧ p.2.2.1 = t.read ∧ p.2.2.2.1 = t.checked ∧
      p.2.2.2.2.val.map toK = leaf.val.map toK ++
        (List.range n.val).map (fun j ↦ K.ofLane (littleEndianLane (bytes row.val) j)) ∧
      p.2.2.2.2.val.length = leaf.val.length + n.val ⦄ := by
  obtain ⟨r, hr, hv, hlen⟩ := range_loop'
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec field.K ↦
      transcript.Transcript.merkle_leaf_loop.body t row x.1 x.2) n
    (fun i (acc : alloc.vec.Vec field.K) ↦ acc.val.map toK = leaf.val.map toK ++
        (List.range i).map (fun j ↦ K.ofLane (littleEndianLane (bytes row.val) j)) ∧
      acc.val.length = leaf.val.length + i)
    (fun acc ↦ (t.proof, t.sponge, t.read, t.checked, acc))
    (fun i acc hi ↦ by
      show transcript.Transcript.merkle_leaf_loop.body t row _ acc = _
      unfold transcript.Transcript.merkle_leaf_loop.body
      rw [range_stop i n hi]
      simp only [Aeneas.Std.bind_ok]
      rfl)
    (fun i acc hi hinv ↦ by
      obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i n hi
      obtain ⟨leaf1, w, hb, h1, h2⟩ := leaf_body t row i n s acc hi hs hrow (by omega)
      refine ⟨s, leaf1, hs, hb, ?_, ?_⟩
      · rw [h1, hs, List.map_append, hinv.1, List.range_succ, List.map_append, List.append_assoc]
        simp [h2]
      · rw [h1, hs, List.length_append, hinv.2]
        simp
        omega)
    0#usize leaf (by simp) (by simp)
  exact spec_of_exists ⟨_, hr, rfl, rfl, rfl, rfl, hv, hlen⟩

attribute [local step] leaf_loop_spec

/-- **`merkle_leaf`** is the statement's `takeRowBack`, after the zeros of the leaf. -/
theorem merkle_leaf_spec (t : transcript.Transcript) (row_words leaf_words : Std.Usize)
    (hrow : row_words.val ≤ leaf_words.val) (h8 : 8 * row_words.val ≤ Usize.max) :
    transcript.Transcript.merkle_leaf t row_words leaf_words ⦃ p => Frame t p.2 ∧
      match p.1 with
      | .Ok leaf => ∃ words,
          takeRowBack row_words.val (bytes t.proof.val) = some (words, bytes p.2.proof.val) ∧
          leaf.val.map toK = List.replicate (leaf_words.val - row_words.val) 0 ++ words ∧
          leaf.val.length = leaf_words.val
      | .Err _ => takeRowBack row_words.val (bytes t.proof.val) = none ⦄ := by
  unfold transcript.Transcript.merkle_leaf
  step*
  have hlane : ∀ token : Slice Std.U8, takeRowBack row_words.val (bytes t.proof.val) =
      (takeBytesBack i1.val (bytes t.proof.val)).map fun p ↦
        ((List.range row_words.val).map fun i ↦ K.ofLane (littleEndianLane p.1 i), p.2) := by
    intro _
    rw [takeRowBack_eq, i1_post]
  cases r with
  | Err e =>
    simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
    refine (WP.spec_ok _).2 ⟨r_post, ?_⟩
    simp only at r_post1 ⊢
    rw [hlane self1.proof, r_post1]
    rfl
  | Ok token =>
    simp only [branch_ok, Aeneas.Std.bind_ok]
    simp only at r_post1
    have htok : token.val.length = 8 * row_words.val := by
      simp only [takeBytesBack, bytes, List.length_map] at r_post1
      split at r_post1
      · simp only [Option.some.injEq, Prod.mk.injEq] at r_post1
        have := congrArg List.length r_post1.1
        simp only [List.length_map, List.length_drop] at this
        omega
      · cases r_post1
    step*
    subst s_post s1_post r1_post b_post
    refine ⟨r_post, (List.range row_words.val).map
      (fun j ↦ K.ofLane (littleEndianLane (bytes token.val) j)), ?_, ?_, ?_⟩
    · rw [hlane token, r_post1]
      rfl
    · rw [s_post1, leaf_post, i_post]
      simp [K.ZERO_spec]
    · rw [s_post2, leaf_post]
      simp
      omega

/-! ## The leaves -/

/-- One step of the statement's fold over the positions: a row read from the back, and its leaf. -/
def leafStep (width row : Nat) (s : List (Nat × List K) × Bytes) (q : Nat) :
    Option (List (Nat × List K) × Bytes) :=
  (takeRowBack row s.2).map fun p ↦ (s.1 ++ [(q, List.replicate (width - row) 0 ++ p.1)], p.2)

/-- One turn of `merkle_leaves`' loop: a leaf read and pushed, or the bytes run out. -/
theorem leaves_body (row_words leaf_words : Std.Usize) (hrow : row_words.val ≤ leaf_words.val)
    (h8 : 8 * row_words.val ≤ Usize.max) (it it' : core.slice.iter.Iter Std.U64) (q : Std.U64)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
      ok (some q, it'))
    (t : transcript.Transcript) (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K))
    (hlen : leaves.val.length < Usize.max) :
    transcript.Transcript.merkle_leaves_loop.body row_words leaf_words it t leaves ⦃ r =>
      match r with
      | .cont (it1, t1, leaves1) => it1 = it' ∧ Frame t t1 ∧
          ∃ (leaf : alloc.vec.Vec field.K) (words : List K),
            leaves1.val = leaves.val ++ [(q, leaf)] ∧
            takeRowBack row_words.val (bytes t.proof.val) = some (words, bytes t1.proof.val) ∧
            leaf.val.map toK = List.replicate (leaf_words.val - row_words.val) 0 ++ words ∧
            leaf.val.length = leaf_words.val
      | .done (res, t1) => Frame t t1 ∧ (∃ e, res = .Err e) ∧
          takeRowBack row_words.val (bytes t.proof.val) = none ⦄ := by
  unfold transcript.Transcript.merkle_leaves_loop.body
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  have hl := merkle_leaf_spec t row_words leaf_words hrow h8
  step with hl as ⟨r, self1, r_post, r_post1⟩
  cases r with
  | Err e =>
    simp only [branch_err, from_residual_err, Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨r_post, ⟨e, rfl⟩, r_post1⟩
  | Ok leaf =>
    simp only [branch_ok, Aeneas.Std.bind_ok]
    obtain ⟨words, h1, h2, h3⟩ := r_post1
    step*

/-- **`merkle_leaves`' loop** is the statement's fold over the positions left. -/
theorem leaves_loop_spec (row_words leaf_words : Std.Usize) (hrow : row_words.val ≤ leaf_words.val)
    (h8 : 8 * row_words.val ≤ Usize.max) (l : List Std.U64) :
    ∀ (it : core.slice.iter.Iter Std.U64) (t : transcript.Transcript)
      (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K)), it.val = l →
      leaves.val.length + l.length ≤ Usize.max →
      ∃ r t', transcript.Transcript.merkle_leaves_loop it t row_words leaf_words leaves =
          ok (r, t') ∧ Frame t t' ∧
        match r with
        | .Ok lv =>
          (l.map (·.val)).foldlM (leafStep leaf_words.val row_words.val)
            (toLeaves leaves.val, bytes t.proof.val) = some (toLeaves lv.val, bytes t'.proof.val) ∧
          lv.val.map (·.1) = leaves.val.map (·.1) ++ l ∧
          ((∀ x ∈ leaves.val, x.2.val.length = leaf_words.val) →
            ∀ x ∈ lv.val, x.2.val.length = leaf_words.val)
        | .Err _ =>
          (l.map (·.val)).foldlM (leafStep leaf_words.val row_words.val)
            (toLeaves leaves.val, bytes t.proof.val) = none := by
  induction l with
  | nil =>
    intro it t leaves hit _
    obtain ⟨r, hr, hm⟩ := iter_next_eq it
    rw [hit] at hm
    subst hm
    refine ⟨.Ok leaves, t, loop_done _ (it, t, leaves) _ ?_, Frame.refl _, by simp⟩
    simp only [transcript.Transcript.merkle_leaves_loop.body, hr, Aeneas.Std.bind_ok]
    rfl
  | cons q qs ih =>
    intro it t leaves hit hlen
    obtain ⟨⟨o, it'⟩, hnext, hm⟩ := iter_next_eq it
    rw [hit] at hm
    obtain ⟨rfl, hit'⟩ := hm
    obtain ⟨r, hbody, hpost⟩ := exists_of_spec (leaves_body row_words leaf_words hrow h8 it it' q
      hnext t leaves (by simp at hlen; omega))
    cases r with
    | done y =>
      obtain ⟨res, t1⟩ := y
      obtain ⟨hframe, ⟨e, rfl⟩, htake⟩ := hpost
      refine ⟨.Err e, t1, loop_done _ (it, t, leaves) _ hbody, hframe, ?_⟩
      simp [leafStep, htake]
    | cont x =>
      obtain ⟨it1, t1, leaves1⟩ := x
      obtain ⟨rfl, hframe, leaf, words, hpv, htake, hleafv, hleafl⟩ := hpost
      obtain ⟨r, t', hloop, hframe', hm⟩ := ih it1 t1 leaves1 hit'
        (by rw [hpv]; simp at hlen ⊢; omega)
      refine ⟨r, t', (loop_cont _ (it, t, leaves) (it1, t1, leaves1) hbody).trans hloop,
        hframe.trans hframe', ?_⟩
      have hstep : leafStep leaf_words.val row_words.val (toLeaves leaves.val, bytes t.proof.val)
          q.val = some (toLeaves leaves1.val, bytes t1.proof.val) := by
        simp [leafStep, htake, hpv, toLeaves, hleafv]
      cases r with
      | Err e =>
        simp only at hm ⊢
        simp [hstep, hm]
      | Ok lv =>
        obtain ⟨h1, h2, h3⟩ := hm
        refine ⟨by simp [hstep, h1], by simp [h2, hpv], fun hall ↦ h3 fun x hx ↦ ?_⟩
        rw [hpv, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hall x hx
        · exact hleafl

/-! ## The leaves' digests -/

/-- The statement's digest of a leaf. -/
def leafNode (l : Nat × List K) : Nat × Digest256 := (l.1, Id.run (merkleLeafDigestWith perm l.2))

theorem hash_leaf_step (s : Slice field.K) (h : 8 * s.val.length ≤ Usize.max) :
    merkle.hash_leaf s ⦃ d => toDigest d = Id.run (merkleLeafDigestWith perm (s.val.map toK)) ⦄ :=
  spec_of_exists (Merkle.hash_leaf_spec s h)

attribute [local step] hash_leaf_step

/-- One turn of the loop hashing the leaves. -/
theorem hash_leaves_body (t : transcript.Transcript)
    (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K)) (i e s : Std.Usize)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest)) (hi : i.val < e.val) (hs : s.val = i.val + 1)
    (he : e.val = leaves.val.length) (hl : nodes.val.length < Usize.max)
    (hleaf : ∀ x ∈ leaves.val, 8 * x.2.val.length ≤ Usize.max) :
    transcript.Transcript.merkle_loop0.body t leaves { start := i, «end» := e } nodes ⦃ r =>
      ∃ (nodes1 : alloc.vec.Vec (Std.U64 × hash.Digest)) (x : Std.U64 × alloc.vec.Vec field.K)
        (d : hash.Digest), r = .cont ({ start := s, «end» := e }, nodes1) ∧
        leaves.val[i.val]? = some x ∧ nodes1.val = nodes.val ++ [(x.1, d)] ∧
        toDigest d = Id.run (merkleLeafDigestWith perm (x.2.val.map toK)) ⦄ := by
  unfold transcript.Transcript.merkle_loop0.body
  rw [range_step i e s hi hs]
  simp only [Aeneas.Std.bind_ok]
  step*
  · rw [s_post]
    exact hleaf _ (List.mem_of_getElem? i_post)
  · exact ⟨nodes1, _, d, rfl, i_post, nodes1_post, by rw [d_post, s_post]⟩

/-- **The loop hashing the leaves**: the statement's digest of each. -/
theorem hash_leaves_spec (t : transcript.Transcript)
    (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K)) (n : Std.Usize)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest)) (hn : n.val = leaves.val.length)
    (hnodes : nodes.val = []) (hleaf : ∀ x ∈ leaves.val, 8 * x.2.val.length ≤ Usize.max) :
    transcript.Transcript.merkle_loop0 { start := 0#usize, «end» := n } t leaves nodes ⦃ p =>
      p.1 = t.proof ∧ p.2.1 = t.sponge ∧ p.2.2.1 = t.read ∧ p.2.2.2.1 = t.checked ∧
      toNodes p.2.2.2.2.val = (toLeaves leaves.val).map leafNode ⦄ := by
  obtain ⟨r, hr, hv, -⟩ := range_loop'
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec (Std.U64 × hash.Digest) ↦
      transcript.Transcript.merkle_loop0.body t leaves x.1 x.2) n
    (fun i (acc : alloc.vec.Vec (Std.U64 × hash.Digest)) ↦
      toNodes acc.val = ((toLeaves leaves.val).take i).map leafNode ∧ acc.val.length = i)
    (fun acc ↦ (t.proof, t.sponge, t.read, t.checked, acc))
    (fun i acc hi ↦ by
      show transcript.Transcript.merkle_loop0.body t leaves _ acc = _
      unfold transcript.Transcript.merkle_loop0.body
      rw [range_stop i n hi]
      simp only [Aeneas.Std.bind_ok]
      rfl)
    (fun i acc hi hinv ↦ by
      obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i n hi
      obtain ⟨r, hb, nodes1, x, d, rfl, hx, h1, h2⟩ := exists_of_spec
        (hash_leaves_body t leaves i n s acc hi hs hn (by rw [hinv.2]; scalar_tac) hleaf)
      refine ⟨s, nodes1, hs, hb, ?_, ?_⟩
      · have hx' : (toLeaves leaves.val)[i.val]? = some (x.1.val, x.2.val.map toK) := by
          simp [toLeaves, hx]
        rw [h1, hs, List.take_add_one, hx']
        simp [toNodes, leafNode, h2, ← hinv.1]
      · rw [h1, hs, List.length_append, hinv.2]
        rfl)
    0#usize nodes (by simp) (by simp [hnodes, toNodes])
  refine spec_of_exists ⟨_, hr, rfl, rfl, rfl, rfl, ?_⟩
  rw [hv, List.take_of_length_le (by simp [toLeaves, hn])]

/-! ## A level -/

/-- A pair's parent, as the statement's `climbLevels` hashes it. -/
def parentOf (p : Nat × Digest256 × Digest256) : Nat × Digest256 :=
  (p.1, Id.run (keccak256With perm (digestBytes p.2.1 ++ digestBytes p.2.2)))

theorem hash_pair_step (s s1 : Slice Std.U8) (dl dr : hash.Digest) (hs : s = dl.to_slice)
    (hs1 : s1 = dr.to_slice) :
    merkle.hash_pair s s1 ⦃ d => toDigest d = Id.run (keccak256With perm
      (digestBytes (toDigest dl) ++ digestBytes (toDigest dr))) ⦄ := by
  subst hs hs1
  exact spec_of_exists (Merkle.hash_pair_digests dl dr)

attribute [local step] hash_pair_step

/-- One turn of `parents`' loop: the parent of pair `i`. -/
theorem parents_body (level : Slice (Std.U64 × hash.Digest))
    (pairs : List (Nat × Digest256 × Digest256)) (h : toNodes level.val = flatOf pairs)
    (k e s : Std.Usize) (parents : alloc.vec.Vec (Std.U64 × hash.Digest)) (hi : k.val < e.val)
    (hs : s.val = k.val + 1) (he : e.val = pairs.length) (hl : parents.val.length < Usize.max)
    (p : Nat × Digest256 × Digest256) (hp : pairs[k.val]? = some p) :
    transcript.parents_loop.body level { start := k, «end» := e } parents ⦃ r =>
      ∃ (parents1 : alloc.vec.Vec (Std.U64 × hash.Digest)) (x : Std.U64 × hash.Digest),
        r = .cont ({ start := s, «end» := e }, parents1) ∧ parents1.val = parents.val ++ [x] ∧
        (x.1.val, toDigest x.2) = parentOf p ⦄ := by
  have hlen : level.val.length = 2 * pairs.length := by
    rw [← flatOf_length, ← h, toNodes, List.length_map]
  unfold transcript.parents_loop.body
  rw [range_step k e s hi hs]
  simp only [Aeneas.Std.bind_ok]
  step*
  obtain ⟨i2, d⟩ := left
  obtain ⟨j, d1⟩ := right
  step*
  have hL : (toNodes level.val)[i.val]? = some (i2.val, toDigest d) := by
    simp only [toNodes, List.getElem?_map]
    rw [List.getElem?_eq_getElem left_post, ← left_post1]
    rfl
  have hR : (toNodes level.val)[i1.val]? = some (j.val, toDigest d1) := by
    simp only [toNodes, List.getElem?_map]
    rw [List.getElem?_eq_getElem right_post, ← right_post1]
    rfl
  obtain ⟨hf1, hf2⟩ := flatOf_getElem? pairs k.val
  rw [← h, hp, ← i_post, hL] at hf1
  rw [← h, hp, ← i_post, ← i1_post, hR] at hf2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf1 hf2
  refine ⟨parents1, (i3, d2), rfl, parents1_post, ?_⟩
  simp only [parentOf, d2_post, hf1.2, hf2.2, Prod.mk.injEq, and_true]
  rw [i3_post, hf1.1, Nat.shiftRight_eq_div_pow]
  omega

/-- `parents`' loop: every pair's parent. -/
theorem parents_loop_spec (level : Slice (Std.U64 × hash.Digest))
    (pairs : List (Nat × Digest256 × Digest256)) (h : toNodes level.val = flatOf pairs)
    (n : Std.Usize) (hn : n.val = pairs.length)
    (parents : alloc.vec.Vec (Std.U64 × hash.Digest)) (hp : parents.val = []) :
    transcript.parents_loop { start := 0#usize, «end» := n } level parents
      ⦃ v => toNodes v.val = pairs.map parentOf ⦄ := by
  obtain ⟨r, hr, hv, -⟩ := Keccak256Proofs.range_loop
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec (Std.U64 × hash.Digest) ↦
      transcript.parents_loop.body level x.1 x.2) n
    (fun i (acc : alloc.vec.Vec (Std.U64 × hash.Digest)) ↦
      toNodes acc.val = (pairs.take i).map parentOf ∧ acc.val.length = i)
    (fun i acc hi ↦ by
      show transcript.parents_loop.body level _ acc = _
      unfold transcript.parents_loop.body
      rw [range_stop i n hi]
      simp only [Aeneas.Std.bind_ok]
      rfl)
    (fun i acc hi hinv ↦ by
      obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i n hi
      obtain ⟨p, hp⟩ : ∃ p, pairs[i.val]? = some p :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨r, hb, parents1, x, rfl, h1, h2⟩ := exists_of_spec
        (parents_body level pairs h i n s acc hi hs hn (by rw [hinv.2]; scalar_tac) p hp)
      refine ⟨s, parents1, hs, hb, ?_, ?_⟩
      · rw [h1, hs, List.take_add_one, hp]
        simp [toNodes, h2, ← hinv.1]
      · rw [h1, hs, List.length_append, hinv.2]
        rfl)
    0#usize parents (by simp) (by simp [hp, toNodes])
  refine spec_of_exists ⟨_, hr, ?_⟩
  rw [hv, List.take_of_length_le (by omega)]

attribute [local step] parents_loop_spec

/-- **`parents`**: the nodes the statement's `climbLevels` climbs to from a level's pairs. -/
theorem parents_spec (level : Slice (Std.U64 × hash.Digest))
    (pairs : List (Nat × Digest256 × Digest256)) (h : toNodes level.val = flatOf pairs) :
    transcript.parents level ⦃ v => toNodes v.val = pairs.map parentOf ⦄ := by
  have hlen : level.val.length = 2 * pairs.length := by
    rw [← flatOf_length, ← h, toNodes, List.length_map]
  unfold transcript.parents
  step*

attribute [scoped step] parents_spec

end VerifierProofs.Transcript.Opening
