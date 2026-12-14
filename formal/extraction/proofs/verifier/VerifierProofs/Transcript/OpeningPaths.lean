import VerifierProofs.Transcript.OpeningLevels

/-!
# The paths of `Transcript::merkle`

`position` and `merkle_path` against the statement's `siblingIn`, the check of the top against
the root, and the loop over the queries.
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

/-! ## `position` -/

/-- The first element with a property is the one no earlier element has it before. -/
theorem find?_of_getElem? {α : Type} {l : List α} {p : α → Bool} {r : Nat} {x : α}
    (hx : l[r]? = some x) (hp : p x = true) (hbefore : ∀ y ∈ l.take r, p y = false) :
    l.find? p = some x := by
  rw [← List.take_append_drop r l, List.find?_append, List.find?_eq_none.mpr (by simpa using hbefore),
    drop_of_getElem? hx]
  simp [hp]

/-- One turn of `position`'s loop. -/
theorem position_body {T : Type} (nodes : Slice (Std.U64 × T)) (index : Std.U64) (k : Std.Usize) :
    transcript.position_loop.body nodes index k ⦃ r =>
      (nodes.val.length ≤ k.val ∧ r = .done k) ∨
      ∃ x, nodes.val[k.val]? = some x ∧
        ((x.1 = index ∧ r = .done k) ∨
          (x.1 ≠ index ∧ ∃ k1 : Std.Usize, r = .cont k1 ∧ k1.val = k.val + 1)) ⦄ := by
  unfold transcript.position_loop.body
  step*
  all_goals
    have hx : nodes.val[k.val]? = some _ := List.getElem?_eq_getElem i1_post
    rw [← i1_post1] at hx
  · exact Or.inr ⟨_, hx, Or.inr ⟨bne_iff_ne.mp ‹(i1 != index) = true›, at1, rfl, at1_post⟩⟩
  · exact Or.inr ⟨_, hx, Or.inl (not_not.mp (mt bne_iff_ne.mpr ‹¬(i1 != index) = true›))⟩

/-- `position`'s loop: the first node at `index`, there being one. -/
theorem position_loop_spec {T : Type} (nodes : Slice (Std.U64 × T)) (index : Std.U64)
    (hex : ∃ x ∈ nodes.val, x.1 = index) (n : Nat) :
    ∀ k : Std.Usize, nodes.val.length - k.val = n → (∀ y ∈ nodes.val.take k.val, y.1 ≠ index) →
      ∃ r : Std.Usize, transcript.position_loop nodes index k = ok r ∧
        ∃ x, nodes.val[r.val]? = some x ∧ x.1 = index ∧
          ∀ y ∈ nodes.val.take r.val, y.1 ≠ index := by
  induction n with
  | zero =>
    intro k hn hbefore
    obtain ⟨x, hx, hxi⟩ := hex
    rw [List.take_of_length_le (by omega)] at hbefore
    exact absurd hxi (hbefore x hx)
  | succ n ih =>
    intro k hn hbefore
    unfold transcript.position_loop
    obtain ⟨r, hr, hstep⟩ := exists_of_spec (position_body nodes index k)
    rcases hstep with ⟨hle, -⟩ | ⟨x, hx, ⟨hxi, rfl⟩ | ⟨hxi, k1, rfl, hk1⟩⟩
    · omega
    · exact ⟨k, loop_done _ _ _ hr, x, hx, hxi, hbefore⟩
    · obtain ⟨r, hloop, hres⟩ := ih k1 (by omega) (by
        intro y hy
        rw [hk1, List.take_add_one, hx, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hbefore y hy
        · simp only [Option.toList_some, List.mem_singleton] at hy
          exact hy ▸ hxi)
      unfold transcript.position_loop at hloop
      exact ⟨r, by rw [loop_cont _ _ _ hr]; exact hloop, hres⟩

/-- **`position`**: where the first node at `index` is, there being one. -/
theorem position_spec {T : Type} (nodes : Slice (Std.U64 × T)) (index : Std.U64)
    (hex : ∃ x ∈ nodes.val, x.1 = index) :
    transcript.position nodes index ⦃ r => ∃ x, nodes.val[r.val]? = some x ∧ x.1 = index ∧
      nodes.val.find? (fun y ↦ y.1.val = index.val) = some x ⦄ := by
  obtain ⟨r, hloop, x, hx, hxi, hbefore⟩ :=
    position_loop_spec nodes index hex _ 0#usize rfl (by simp)
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  unfold transcript.position
  rw [hloop]
  simp only [Aeneas.Std.bind_ok]
  step*
  refine ⟨x, hx, hxi, find?_of_getElem? hx (by simp [hxi]) ?_⟩
  intro y hy
  have := hbefore y hy
  simp only [decide_eq_false_iff_not]
  exact fun h ↦ this (UScalar.eq_of_val_eq h)

attribute [scoped step] position_spec

/-! ## `merkle_path` -/

/-- The siblings of position `q` up the levels, as the statement's `openWith` lists them. -/
def sibs (lvls : List (List (Nat × Digest256 × Digest256))) (q : Nat) : List Digest256 :=
  lvls.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

/-- Where the Rust finds a node's sibling in a level, the statement's `siblingIn` is. -/
theorem sibling_lookup (v : List (Std.U64 × hash.Digest))
    (pairs : List (Nat × Digest256 × Digest256)) (hv : toNodes v = flatOf pairs) (q : Nat)
    (hp : ∃ p ∈ pairs, p.1 = q / 2) (i1 : Std.U64) (hi1 : i1.val = q ^^^ 1) :
    (∃ x ∈ v, x.1 = i1) ∧
      ∀ x, v.find? (fun y ↦ y.1.val = i1.val) = some x → toDigest x.2 = siblingIn pairs q := by
  obtain ⟨e, hfind, hsib⟩ := siblingIn_eq pairs q hp
  rw [← hv, toNodes, List.find?_map] at hfind
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hfind
  have hx' : v.find? (fun y ↦ y.1.val = i1.val) = some x := by
    rw [hi1]
    exact hx
  refine ⟨⟨x, List.mem_of_find?_eq_some hx', ?_⟩, ?_⟩
  · have := List.find?_some hx'
    exact UScalar.eq_of_val_eq (by simpa using this)
  · intro x' h
    rw [hx'] at h
    cases h
    exact hsib.symm

/-- One turn of `merkle_path`'s loop: the sibling at level `k`. -/
theorem path_body (levels : Slice (alloc.vec.Vec (Std.U64 × hash.Digest))) (query : Std.U64)
    (lvls : List (List (Nat × Digest256 × Digest256)))
    (hl : levels.val.map (toNodes ·.val) = lvls.map flatOf)
    (hpar : ∀ k pairs, lvls[k]? = some pairs → ∃ p ∈ pairs, p.1 = query.val / 2 ^ k / 2)
    (h64 : lvls.length ≤ 64) (k e nx : Std.Usize) (siblings : alloc.vec.Vec hash.Digest)
    (hi : k.val < e.val) (hs : nx.val = k.val + 1) (he : e.val = levels.val.length)
    (hsib : siblings.val.length < Usize.max) :
    transcript.merkle_path_loop.body levels query { start := k, «end» := e } siblings ⦃ r =>
      ∃ (sib1 : alloc.vec.Vec hash.Digest) (pairs : List (Nat × Digest256 × Digest256))
        (d : hash.Digest), r = .cont ({ start := nx, «end» := e }, sib1) ∧
        lvls[k.val]? = some pairs ∧ sib1.val = siblings.val ++ [d] ∧
        toDigest d = siblingIn pairs (query.val / 2 ^ k.val) ⦄ := by
  have hlen : levels.val.length = lvls.length := by simpa using congrArg List.length hl
  obtain ⟨v0, hv0⟩ : ∃ v, levels.val[k.val]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨pairs, hpairs, hv⟩ : ∃ pairs, lvls[k.val]? = some pairs ∧
      toNodes v0.val = flatOf pairs := by
    have := congrArg (·[k.val]?) hl
    simp only [List.getElem?_map, hv0, Option.map_some] at this
    obtain ⟨pairs, h1, h2⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨pairs, h1, h2.symm⟩
  unfold transcript.merkle_path_loop.body
  rw [range_step k e nx hi hs]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨v, v_post, v_post1⟩
  step as ⟨s, s_post⟩
  step as ⟨i, i_post, i_post1, i_post2⟩
  step as ⟨i1, i1_post, i1_post1⟩
  obtain ⟨_, hv0'⟩ := List.getElem?_eq_some_iff.mp hv0
  rw [← v_post1] at hv0'
  subst hv0'
  have hlook := sibling_lookup s.val pairs (by rw [s_post, hv]) (query.val / 2 ^ k.val)
    (hpar _ _ hpairs) i1 (by rw [i1_post, u64_xor_one, i_post, Nat.shiftRight_eq_div_pow])
  step*
  · rw [← s_post]
    exact (List.getElem?_eq_some_iff.mp i2_post).1

/-- `merkle_path`'s loop: a query's siblings, level by level. -/
theorem path_loop_spec (levels : Slice (alloc.vec.Vec (Std.U64 × hash.Digest))) (query : Std.U64)
    (lvls : List (List (Nat × Digest256 × Digest256)))
    (hl : levels.val.map (toNodes ·.val) = lvls.map flatOf)
    (hpar : ∀ k pairs, lvls[k]? = some pairs → ∃ p ∈ pairs, p.1 = query.val / 2 ^ k / 2)
    (h64 : lvls.length ≤ 64) (e : Std.Usize) (siblings : alloc.vec.Vec hash.Digest)
    (he : e.val = levels.val.length) (hnil : siblings.val = []) :
    transcript.merkle_path_loop { start := 0#usize, «end» := e } levels query siblings ⦃ r =>
      r.val.map toDigest = sibs lvls query.val ⦄ := by
  have hlen : levels.val.length = lvls.length := by simpa using congrArg List.length hl
  obtain ⟨r, hr, hv, -⟩ := range_loop'
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec hash.Digest ↦
      transcript.merkle_path_loop.body levels query x.1 x.2) e
    (fun i (acc : alloc.vec.Vec hash.Digest) ↦
      acc.val.map toDigest = (sibs lvls query.val).take i ∧ acc.val.length = i)
    (fun acc ↦ acc)
    (fun i acc hi ↦ by
      show transcript.merkle_path_loop.body levels query _ acc = _
      unfold transcript.merkle_path_loop.body
      rw [range_stop i e hi]
      simp only [Aeneas.Std.bind_ok]
      rfl)
    (fun i acc hi hinv ↦ by
      obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i e hi
      obtain ⟨r, hb, sib1, pairs, d, rfl, hx, h1, h2⟩ := exists_of_spec
        (path_body levels query lvls hl hpar h64 i e s acc hi hs he (by rw [hinv.2]; scalar_tac))
      refine ⟨s, sib1, hs, hb, ?_, ?_⟩
      · have hx' : (sibs lvls query.val)[i.val]? = some (siblingIn pairs (query.val / 2 ^ i.val)) := by
          simp [sibs, hx]
        rw [h1, hs, List.take_add_one, hx']
        simp [h2, ← hinv.1]
      · rw [h1, hs, List.length_append, hinv.2]
        rfl)
    0#usize siblings (by simp) (by simp [hnil])
  refine spec_of_exists ⟨_, hr, ?_⟩
  rw [hv, List.take_of_length_le (by simp [sibs]; omega)]

/-- **`merkle_path`**: the opening the statement's `openWith` gives a query. -/
theorem merkle_path_spec (leaves : Slice (Std.U64 × alloc.vec.Vec field.K))
    (levels : Slice (alloc.vec.Vec (Std.U64 × hash.Digest))) (query : Std.U64)
    (lvls : List (List (Nat × Digest256 × Digest256)))
    (hl : levels.val.map (toNodes ·.val) = lvls.map flatOf)
    (hpar : ∀ k pairs, lvls[k]? = some pairs → ∃ p ∈ pairs, p.1 = query.val / 2 ^ k / 2)
    (h64 : lvls.length ≤ 64) (hq : ∃ x ∈ leaves.val, x.1 = query) :
    transcript.merkle_path leaves levels query ⦃ p =>
      toOpening p = ⟨query.val,
        (((toLeaves leaves.val).find? (·.1 = query.val)).map (·.2)).getD [],
        sibs lvls query.val⟩ ⦄ := by
  unfold transcript.merkle_path
  step
  step
  step with path_loop_spec levels query lvls hl hpar h64
  step*
  · exact (List.getElem?_eq_some_iff.mp i1_post).1
  · have hx : leaves.val[i1.val]? = some _ := List.getElem?_eq_getElem __post
    rw [← __post1, i1_post] at hx
    cases hx
    have hfind : (toLeaves leaves.val).find? (·.1 = query.val) =
        some (query.val, v.val.map toK) := by
      rw [toLeaves, List.find?_map]
      refine (congrArg (Option.map _) i1_post1).trans ?_
      rw [Option.map_some, ← query_post]
    simp [toOpening, hfind, siblings1_post, v1_post]

attribute [scoped step] merkle_path_spec

/-! ## The statement's opening, run -/

/-- The opening of position `q` the statement's `openWith` gives, from the leaves and levels. -/
def openingOf (leaves : List (Nat × List K)) (lvls : List (List (Nat × Digest256 × Digest256)))
    (q : Nat) : Opening :=
  ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], sibs lvls q⟩

/-- **The statement's `openWith`, run**: the leaves, the climb, the check and the paths. -/
theorem openWith_run (root : Digest256) (height width row : Nat) (positions : List Nat)
    (bs : Bytes) :
    Id.run (openWith perm root height width row positions bs) =
      match (positions.eraseDups.mergeSort (· ≤ ·)).foldlM (leafStep width row) ([], bs) with
      | none => none
      | some (leaves, bs1) =>
        match Id.run (climbLevels perm height (leaves.map leafNode) bs1) with
        | none => none
        | some (levels, top, bs2) =>
          if top.all (·.2 = root) then some (positions.map (openingOf leaves levels), bs2)
          else none := by
  unfold openWith
  have hf : ∀ (s : List (Nat × List K) × Bytes) (q : Nat),
      (match s with
        | (acc, bytes) => (takeRowBack row bytes).map fun (words, bytes) ↦
          (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)) =
        leafStep width row s q := by
    rintro ⟨acc, b⟩ q
    rfl
  simp only [hf]
  show Id.run (match List.foldlM (leafStep width row) ([], bs) _ with
    | none => _
    | some (leaves, bytes) => _) = _
  rcases List.foldlM (leafStep width row) ([], bs) _ with _ | ⟨leaves, b1⟩
  · rfl
  · simp only [Id.run_bind]
    rw [mapM_id]
    show Id.run (match Id.run (climbLevels perm height (leaves.map leafNode) b1) with
      | none => _
      | some (levels, top, bytes) => _) = _
    rcases Id.run (climbLevels perm height (leaves.map leafNode) b1) with _ | ⟨levels, top, b2⟩
    · rfl
    · simp only
      split <;> rfl

/-- Every level of a climb holds the parent of each node's ancestor there. -/
theorem climb_parents (h : Nat) :
    ∀ (nodes : List (Nat × Digest256)) (bs : Bytes) (lvls : List (List (Nat × Digest256 × Digest256)))
      (top : List (Nat × Digest256)) (bs' : Bytes),
      Id.run (climbLevels perm h nodes bs) = some (lvls, top, bs') →
      lvls.length = h ∧ ∀ k pairs, lvls[k]? = some pairs →
        ∀ n ∈ nodes, ∃ p ∈ pairs, p.1 = n.1 / 2 ^ k / 2 := by
  induction h with
  | zero =>
    intro nodes bs lvls top bs' hc
    rw [climbLevels_zero] at hc
    cases hc
    exact ⟨rfl, fun k pairs hk ↦ by simp at hk⟩
  | succ h ih =>
    intro nodes bs lvls top bs' hc
    rw [climbLevels_succ] at hc
    obtain ⟨⟨pairs, bs1⟩, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨⟨lv', top', bs2⟩, hc', hc⟩ := Option.map_eq_some_iff.mp hc
    cases hc
    obtain ⟨hlen, hpar⟩ := ih _ _ _ _ _ hc'
    refine ⟨by simp [hlen], fun k ps hk n hn ↦ ?_⟩
    obtain ⟨p, hpm, hp1⟩ := (pairUp_parents hp).1 n hn
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨p, hpm, by simpa using hp1⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at hk
      obtain ⟨p', hp', hp'1⟩ := hpar k ps hk (parentOf p) (List.mem_map_of_mem hpm)
      refine ⟨p', hp', ?_⟩
      rw [hp'1, show (parentOf p).1 = p.1 from rfl, hp1]
      simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]
      congr 1
      omega

/-! ## The top against the root -/

/-- `Digest::ne`. -/
theorem digest_ne_spec (a b : hash.Digest) :
    core.cmp.PartialEq.ne.default hash.Digest.Insts.CoreCmpPartialEqDigest a b
      ⦃ r => r = !decide (toDigest a = toDigest b) ⦄ := by
  obtain ⟨r, hr, hiff⟩ := Hash.digest_eq_eq a b
  refine spec_of_exists ⟨decide (r = false), show (do
    let b ← hash.Digest.Insts.CoreCmpPartialEqDigest.eq a b
    ok (decide (b = false))) = _ from by rw [hr]; exact Aeneas.Std.bind_ok _ _, ?_⟩
  cases r <;> simp_all [Hash.toDigest_inj]

attribute [local step] digest_ne_spec

/-- One turn of the loop checking the top against the root. -/
theorem top_body (t : transcript.Transcript) (root : hash.Digest)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest)) (i e nx : Std.Usize) (acc : Bool)
    (hi : i.val < e.val) (hs : nx.val = i.val + 1) (he : e.val = nodes.val.length) :
    transcript.Transcript.merkle_loop1.body t root nodes { start := i, «end» := e } acc ⦃ r =>
      ∃ x, nodes.val[i.val]? = some x ∧
        r = .cont ({ start := nx, «end» := e }, acc && decide (toDigest x.2 = toDigest root)) ⦄ := by
  unfold transcript.Transcript.merkle_loop1.body
  rw [range_step i e nx hi hs]
  simp only [Aeneas.Std.bind_ok]
  step*

/-- **The loop checking the top against the root**: whether every node reached is the root. -/
theorem top_spec (t : transcript.Transcript) (root : hash.Digest)
    (nodes : alloc.vec.Vec (Std.U64 × hash.Digest)) (e : Std.Usize)
    (he : e.val = nodes.val.length) :
    transcript.Transcript.merkle_loop1 { start := 0#usize, «end» := e } t root nodes true ⦃ p =>
      p.1 = t.proof ∧ p.2.1 = t.sponge ∧ p.2.2.1 = t.read ∧ p.2.2.2.1 = t.checked ∧
      p.2.2.2.2 = (toNodes nodes.val).all (·.2 = toDigest root) ⦄ := by
  obtain ⟨r, hr, hv⟩ := range_loop'
    (fun x : core.ops.range.Range Std.Usize × Bool ↦
      transcript.Transcript.merkle_loop1.body t root nodes x.1 x.2) e
    (fun i (acc : Bool) ↦ acc = ((toNodes nodes.val).take i).all (·.2 = toDigest root))
    (fun acc ↦ (t.proof, t.sponge, t.read, t.checked, acc))
    (fun i acc hi ↦ by
      show transcript.Transcript.merkle_loop1.body t root nodes _ acc = _
      unfold transcript.Transcript.merkle_loop1.body
      rw [range_stop i e hi]
      simp only [Aeneas.Std.bind_ok]
      rfl)
    (fun i acc hi hinv ↦ by
      obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt i e hi
      obtain ⟨r, hb, x, hx, rfl⟩ := exists_of_spec (top_body t root nodes i e s acc hi hs he)
      refine ⟨s, _, hs, hb, ?_⟩
      have hx' : (toNodes nodes.val)[i.val]? = some (x.1.val, toDigest x.2) := by
        simp [toNodes, hx]
      rw [hs, List.take_add_one, hx', hinv]
      simp)
    0#usize true (by simp) (by simp)
  refine spec_of_exists ⟨_, hr, rfl, rfl, rfl, rfl, ?_⟩
  rw [hv, List.take_of_length_le (by simp [toNodes, he])]

attribute [scoped step] top_spec

/-! ## The queries -/

/-- One turn of the loop over the queries: a query's path, and its row. -/
theorem queries_body (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K))
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest)))
    (lvls : List (List (Nat × Digest256 × Digest256)))
    (hl : levels.val.map (toNodes ·.val) = lvls.map flatOf) (h64 : lvls.length ≤ 64)
    (it it' : core.slice.iter.Iter Std.U64) (q : Std.U64)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
      ok (some q, it'))
    (hpar : ∀ k pairs, lvls[k]? = some pairs → ∃ p ∈ pairs, p.1 = q.val / 2 ^ k / 2)
    (hq : ∃ x ∈ leaves.val, x.1 = q)
    (paths : alloc.vec.Vec merkle.MerklePath) (rows : alloc.vec.Vec (alloc.vec.Vec field.K))
    (hp : paths.val.length < Usize.max) (hr : rows.val.length < Usize.max) :
    transcript.Transcript.merkle_loop2.body leaves levels it paths rows ⦃ r =>
      ∃ (path : merkle.MerklePath) (paths1 : alloc.vec.Vec merkle.MerklePath)
        (rows1 : alloc.vec.Vec (alloc.vec.Vec field.K)),
        r = .cont (it', paths1, rows1) ∧ paths1.val = paths.val ++ [path] ∧
        rows1.val = rows.val ++ [path.leaf] ∧
        toOpening path = openingOf (toLeaves leaves.val) lvls q.val ⦄ := by
  unfold transcript.Transcript.merkle_loop2.body
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨s, s_post⟩
  step as ⟨s1, s1_post⟩
  step with merkle_path_spec s s1 q lvls (by rw [s1_post]; exact hl) hpar h64
    (by rw [s_post]; exact hq) as ⟨path, path_post⟩
  step*
  exact ⟨path, paths1, rows1, rfl, paths1_post, by rw [rows1_post, v_post],
    by rw [path_post, s_post]; rfl⟩

/-- **The loop over the queries**: each query's opening, and the rows. -/
theorem queries_loop_spec (leaves : alloc.vec.Vec (Std.U64 × alloc.vec.Vec field.K))
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × hash.Digest)))
    (lvls : List (List (Nat × Digest256 × Digest256)))
    (hl : levels.val.map (toNodes ·.val) = lvls.map flatOf) (h64 : lvls.length ≤ 64)
    (l : List Std.U64) :
    ∀ (it : core.slice.iter.Iter Std.U64) (paths : alloc.vec.Vec merkle.MerklePath)
      (rows : alloc.vec.Vec (alloc.vec.Vec field.K)), it.val = l →
      (∀ q ∈ l, (∃ x ∈ leaves.val, x.1 = q) ∧
        ∀ k pairs, lvls[k]? = some pairs → ∃ p ∈ pairs, p.1 = q.val / 2 ^ k / 2) →
      paths.val.length + l.length ≤ Usize.max → rows.val = paths.val.map (·.leaf) →
      ∃ paths' rows', transcript.Transcript.merkle_loop2 it leaves levels paths rows =
          ok (paths', rows') ∧
        paths'.val.map toOpening = paths.val.map toOpening ++
          l.map (fun q ↦ openingOf (toLeaves leaves.val) lvls q.val) ∧
        rows'.val = paths'.val.map (·.leaf) := by
  induction l with
  | nil =>
    intro it paths rows hit _ _ hrows
    obtain ⟨r, hr, hm⟩ := iter_next_eq it
    rw [hit] at hm
    subst hm
    refine ⟨paths, rows, loop_done _ (it, paths, rows) _ ?_, by simp, hrows⟩
    simp only [transcript.Transcript.merkle_loop2.body, hr, Aeneas.Std.bind_ok]
    rfl
  | cons q qs ih =>
    intro it paths rows hit hall hlen hrows
    obtain ⟨⟨o, it'⟩, hnext, hm⟩ := iter_next_eq it
    rw [hit] at hm
    obtain ⟨rfl, hit'⟩ := hm
    have hlen' : paths.val.length < Usize.max := by
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨r, hbody, path, paths1, rows1, rfl, hp1, hr1, hop⟩ := exists_of_spec
      (queries_body leaves levels lvls hl h64 it it' q hnext (hall q (by simp)).2
        (hall q (by simp)).1 paths rows hlen' (by rw [hrows, List.length_map]; exact hlen'))
    obtain ⟨paths', rows', hloop, h1, h2⟩ := ih it' paths1 rows1 hit'
      (fun q' hq' ↦ hall q' (List.mem_cons_of_mem _ hq'))
      (by rw [hp1]; simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      (by rw [hr1, hp1, hrows]; simp)
    exact ⟨paths', rows',
      (loop_cont _ (it, paths, rows) (it', paths1, rows1) hbody).trans hloop,
      by rw [h1, hp1]; simp [hop], h2⟩

/-! ## The leaves -/

/-- **`merkle_leaves`**: the statement's fold over the positions. -/
theorem merkle_leaves_spec (t : transcript.Transcript) (positions : Slice Std.U64)
    (row_words leaf_words : Std.Usize) (hrow : row_words.val ≤ leaf_words.val)
    (h8 : 8 * row_words.val ≤ Usize.max) :
    transcript.Transcript.merkle_leaves t positions row_words leaf_words ⦃ p => Frame t p.2 ∧
      match p.1 with
      | .Ok lv =>
        (positions.val.map (·.val)).foldlM (leafStep leaf_words.val row_words.val)
          ([], bytes t.proof.val) = some (toLeaves lv.val, bytes p.2.proof.val) ∧
        lv.val.map (·.1) = positions.val ∧ ∀ x ∈ lv.val, x.2.val.length = leaf_words.val
      | .Err _ =>
        (positions.val.map (·.val)).foldlM (leafStep leaf_words.val row_words.val)
          ([], bytes t.proof.val) = none ⦄ := by
  unfold transcript.Transcript.merkle_leaves
  step*
  obtain ⟨r, t', hloop, hf, hres⟩ := leaves_loop_spec row_words leaf_words hrow h8 positions.val
    iter t leaves iter_post (by rw [leaves_post]; scalar_tac)
  refine spec_of_exists ⟨_, hloop, hf, ?_⟩
  cases r with
  | Err e => simpa [leaves_post, toLeaves] using hres
  | Ok lv =>
    obtain ⟨h1, h2, h3⟩ := hres
    exact ⟨by simpa [leaves_post, toLeaves] using h1, by simpa [leaves_post] using h2,
      h3 (by simp [leaves_post])⟩

attribute [scoped step] merkle_leaves_spec

end VerifierProofs.Transcript.Opening
