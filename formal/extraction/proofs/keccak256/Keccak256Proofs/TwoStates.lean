import Keccak256Proofs.Permutation

/-!
# The permutation that alternates between two states is the one in place

`keccak256::lanes` has two forms of the 24 rounds. Off x86-64, `permute` works in place: a round
builds its five rows from the state, then writes them back. On x86-64, `permute` keeps a second
state and each round reads one and writes the other, a row at a time. A patch gives every host the
first, which is what `keccak256::keccak_f` is in the extraction and what the theorems about the
hasher are about; the second is extracted beside it, as `lanes::permute_two_states`, with
`keccak256::keccak_f_two_states` for it at `u64`.

Here, at `u64`: the two-state form is Keccak-f[1600] (`keccak_f_two_states_spec`), and so it is
the in-place form, on every state (`keccak_f_two_states_eq_keccak_f`).

A round into another state is a round in place because a whole round writes all 25 lanes, and
reads the state it is given only to build its rows (`roundInto_eq`).

The two-state form as extracted has its loop over the round constants by index, where the
source's is by `as_chunks`; that is a patch, and tested. Nothing here is about the vector lane
types, which are not extracted.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do

namespace Keccak256Proofs

namespace Permutation
open keccak256

/-- The five rows `r0` to `r4` of a round's output written into a state and the parities. -/
def writeRows (rc : Std.U64) (s : List Std.U64 × List Std.U64) (r0 r1 r2 r3 r4 : List Std.U64) :
    List Std.U64 × List Std.U64 :=
  rowStep rc (rowStep rc (rowStep rc (rowStep rc (rowStep rc s 0 r0) 1 r1) 2 r2) 3 r3) 4 r4

/-- Five rows written over a state leave nothing of it: whatever the state was, the result is the
same. -/
theorem writeRows_state (rc : Std.U64) (a out c r0 r1 r2 r3 r4 : List Std.U64)
    (ha : a.length = 25) (ho : out.length = 25) :
    writeRows rc (out, c) r0 r1 r2 r3 r4 = writeRows rc (a, c) r0 r1 r2 r3 r4 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, rfl⟩ := list25 a ha
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12,
    o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, rfl⟩ := list25 out ho
  simp [writeRows, rowStep, chiStep]

/-- One round that reads the state `a` and writes the state `out`, on lists. -/
def roundInto (a out c : List Std.U64) (rc : Std.U64) : List Std.U64 × List Std.U64 :=
  writeRows rc (out, c) (piRow a (thetaD c) 0) (piRow a (thetaD c) 1) (piRow a (thetaD c) 2)
    (piRow a (thetaD c) 3) (piRow a (thetaD c) 4)

/-- **A round into another state is the round in place.** -/
theorem roundInto_eq (a out c : List Std.U64) (ha : a.length = 25) (ho : out.length = 25)
    (rc : Std.U64) : roundInto a out c rc = roundU a c rc :=
  writeRows_state rc a out c _ _ _ _ _ ha ho

/-- `round`, whole (`ROWS = 5`), from `a` into `out`: the round in place on `a`, whatever `out`
held. -/
theorem round_eq (a out : Array Std.U64 25#usize) (c : Array Std.U64 5#usize) (rc : Std.U64) :
    ∃ o' c', lanes.round 5#usize U64.Insts.Keccak256LanesLane a out c rc = ok (o', c') ∧
      (o'.val, c'.val) = roundU a.val c.val rc := by
  obtain ⟨d, hd, hdv⟩ := exists_of_spec (theta_spec c)
  obtain ⟨r0, e0, h0⟩ := exists_of_spec (pi_row0 a d)
  obtain ⟨r1, e1, h1⟩ := exists_of_spec (pi_row1 a d)
  obtain ⟨r2, e2, h2⟩ := exists_of_spec (pi_row2 a d)
  obtain ⟨r3, e3, h3⟩ := exists_of_spec (pi_row3 a d)
  obtain ⟨r4, e4, h4⟩ := exists_of_spec (pi_row4 a d)
  obtain ⟨⟨o1, c1⟩, f1, g1⟩ := exists_of_spec (chi_row_spec out c 0#usize r0 rc (by simp))
  obtain ⟨⟨o2, c2⟩, f2, g2⟩ := exists_of_spec (chi_row_spec o1 c1 1#usize r1 rc (by simp))
  obtain ⟨⟨o3, c3⟩, f3, g3⟩ := exists_of_spec (chi_row_spec o2 c2 2#usize r2 rc (by simp))
  obtain ⟨⟨o4, c4⟩, f4, g4⟩ := exists_of_spec (chi_row_spec o3 c3 3#usize r3 rc (by simp))
  obtain ⟨⟨o5, c5⟩, f5, g5⟩ := exists_of_spec (chi_row_spec o4 c4 4#usize r4 rc (by simp))
  refine ⟨o5, c5, ?_, ?_⟩
  · unfold lanes.round
    have k1 : (5#usize : Std.Usize) > 1#usize := by scalar_tac
    have k2 : (5#usize : Std.Usize) > 2#usize := by scalar_tac
    have k3 : (5#usize : Std.Usize) > 3#usize := by scalar_tac
    have k4 : (5#usize : Std.Usize) > 4#usize := by scalar_tac
    simp [k1, k2, k3, k4, hd, e0, e1, e2, e3, e4, f1, f2, f3, f4, f5]
  · simp only at g1 g2 g3 g4 g5
    rw [← roundInto_eq a.val out.val c.val (by simp) (by simp) rc, g5, g4, g3, g2, g1, h0, h1, h2,
      h3, h4, hdv]
    rfl

@[step] theorem round_spec (a out : Array Std.U64 25#usize) (c : Array Std.U64 5#usize)
    (rc : Std.U64) :
    lanes.round 5#usize U64.Insts.Keccak256LanesLane a out c rc
      ⦃ q => (q.1.val, q.2.val) = roundU a.val c.val rc ⦄ := by
  obtain ⟨o', c', h, hv⟩ := round_eq a out c rc
  rw [h]
  exact (WP.spec_ok _).2 hv

/-- One pass of `permute_two_states`'s loop: two rounds, the first into the second state and the
second back. -/
theorem pair_body (p e s : Std.Usize) (a ee : Array Std.U64 25#usize) (c : Array Std.U64 5#usize)
    (h : p.val < e.val) (h12 : p.val < 12) (hs : s.val = p.val + 1) :
    ∃ (a' e1 : Array Std.U64 25#usize) (c' c1 : Array Std.U64 5#usize),
      lanes.permute_two_states_loop.body U64.Insts.Keccak256LanesLane { start := p, «end» := e } a c
          ee = ok (.cont ({ start := s, «end» := e }, a', c', e1)) ∧
        (e1.val, c1.val) = roundU a.val c.val RC.val[2 * p.val]! ∧
        (a'.val, c'.val) = roundU e1.val c1.val RC.val[2 * p.val + 1]! := by
  have : lanes.permute_two_states_loop.body U64.Insts.Keccak256LanesLane { start := p, «end» := e }
      a c ee ⦃ q => ∃ (a' e1 : Array Std.U64 25#usize) (c' c1 : Array Std.U64 5#usize),
        q = .cont ({ start := s, «end» := e }, a', c', e1) ∧
        (e1.val, c1.val) = roundU a.val c.val RC.val[2 * p.val]! ∧
        (a'.val, c'.val) = roundU e1.val c1.val RC.val[2 * p.val + 1]! ⦄ := by
    unfold lanes.permute_two_states_loop.body
    rw [range_step p e s h hs]
    simp only [Aeneas.Std.bind_ok]
    step*
    have hrc0 : i1 = RC.val[2 * p.val]! := by
      rw [i1_post1, ← i_post, getElem!_pos RC.val i.val i1_post]
    have hrc1 : i3 = RC.val[2 * p.val + 1]! := by
      rw [i3_post1, ← i_post, ← i2_post, getElem!_pos RC.val i2.val i3_post]
    exact ⟨a1, e1, c2, c1, rfl, hrc0 ▸ e1_post, hrc1 ▸ a1_post⟩
  obtain ⟨q, hq, a', e1, c', c1, rfl, h1, h2⟩ := exists_of_spec this
  exact ⟨a', e1, c', c1, hq, h1, h2⟩

theorem pair_done (p e : Std.Usize) (a ee : Array Std.U64 25#usize) (c : Array Std.U64 5#usize)
    (h : e.val ≤ p.val) :
    lanes.permute_two_states_loop.body U64.Insts.Keccak256LanesLane { start := p, «end» := e } a c
      ee = ok (.done a) := by
  unfold lanes.permute_two_states_loop.body
  rw [range_stop _ _ h]
  simp

/-- The twelve pairs of rounds, from a state and its column parities, whatever the second state
holds: the reference's 24 rounds. -/
theorem pairs (e : Std.Usize) (he : e.val = 12) (a0 e0 : Array Std.U64 25#usize)
    (c0 : Array Std.U64 5#usize) (hc : c0.val = par a0.val) :
    ∃ a', lanes.permute_two_states_loop U64.Insts.Keccak256LanesLane
        { start := 0#usize, «end» := e } a0 c0 e0 = ok a' ∧
      lanesOf a' = Hash.Keccak.Fast.keccakF (lanesOf a0) := by
  unfold lanes.permute_two_states_loop
  refine loop_induct _
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize × Array Std.U64 5#usize ×
        Array Std.U64 25#usize =>
      x.1.«end» = e ∧ x.1.start.val ≤ 12 ∧ x.2.2.1.val = par x.2.1.val ∧
        lanesOf x.2.1 =
          (List.range (2 * x.1.start.val)).foldl Hash.Keccak.Fast.round (lanesOf a0))
    (fun a' => lanesOf a' = Hash.Keccak.Fast.keccakF (lanesOf a0))
    (fun x => 12 - x.1.start.val) ?_ _ ⟨rfl, by simp, hc, by simp⟩
  rintro ⟨⟨p, e'⟩, a, c, ee⟩ ⟨he', hp, hpar, hl⟩
  simp only at he' hp hpar hl
  subst he'
  by_cases hlt : p.val < 12
  · obtain ⟨s, hs, -⟩ := range_next_lt p e' (by omega)
    obtain ⟨a', e1, c', c1, hb, h1, h2⟩ := pair_body p e' s a ee c (by omega) hlt hs
    have hc1 : c1.val = par e1.val := by
      have := roundU_par a.val c.val (by simp) (by simp) RC.val[2 * p.val]!
      rw [← h1] at this
      exact this
    refine ⟨.cont ({ start := s, «end» := e' }, a', c', e1), hb, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [hs]; omega
    · have := roundU_par e1.val c1.val (by simp) (by simp) RC.val[2 * p.val + 1]!
      rw [← h2] at this
      exact this
    · have r1 := roundU_round a.val (by simp) RC.val[2 * p.val]! (2 * p.val)
        (rc_word _ (by omega))
      rw [← hpar, ← h1] at r1
      have r2 := roundU_round e1.val (by simp) RC.val[2 * p.val + 1]! (2 * p.val + 1)
        (rc_word _ (by omega))
      rw [← hc1, ← h2] at r2
      have hs2 : 2 * s.val = 2 * p.val + 1 + 1 := by omega
      simp only [hs2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hl]
      exact r2.trans (congrArg (fun z => Hash.Keccak.Fast.round z (2 * p.val + 1)) r1)
    · simp only [hs]; omega
  · refine ⟨.done a, pair_done p e' a ee c (by omega), ?_⟩
    have : p.val = 12 := by omega
    simpa [this, Hash.Keccak.Fast.keccakF] using hl

end Permutation

theorem lane64_inj {x y : Std.U64} (h : lane64 x = lane64 y) : x = y :=
  (U64.eq_equiv_bv_eq x y).2 (by simpa [lane64] using h)

/-- Two Rust states with the same lanes are the same state. -/
theorem lanesOf_inj {a b : Array Std.U64 25#usize} (h : lanesOf a = lanesOf b) : a = b := by
  have hl : a.val.map lane64 = b.val.map lane64 := by simpa [lanesOf] using h
  exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => lane64_inj) hl)

open Permutation in
/-- **The two-state permutation is Keccak-f[1600]**, on lanes: `keccak256::keccak_f_two_states`,
which is `keccak_f` as an x86-64 build without AVX-512 has it, returns on every state, and what
it returns is the reference's permutation of it. -/
theorem keccak_f_two_states_spec (a : Array Std.U64 25#usize) :
    ∃ a', keccak256.keccak_f_two_states a = ok a' ∧
      lanesOf a' = Hash.Keccak.Fast.keccakF (lanesOf a) := by
  obtain ⟨c, hc, hpar⟩ := exists_of_spec (parities_spec a)
  unfold keccak256.keccak_f_two_states keccak256.lanes.permute_two_states
  rw [hc]
  simp only [core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.slice.Slice.len,
    rust_primitives.slice.slice_length, Aeneas.Std.bind_ok]
  have hdiv : keccak256.RC.to_slice.len / 2#usize ⦃ n => n.val = 12 ⦄ := by
    step*
  obtain ⟨n, hn, hnv⟩ := exists_of_spec hdiv
  rw [hn]
  simp only [Aeneas.Std.bind_ok]
  exact pairs n hnv a a c hpar

/-- **The two-state permutation is the one in place**, on every state: the `keccak_f` of an
x86-64 build without AVX-512 and the `keccak_f` of the extraction, which the theorems about the
hasher are about, are the same computation. -/
theorem keccak_f_two_states_eq_keccak_f (a : Array Std.U64 25#usize) :
    keccak256.keccak_f_two_states a = keccak256.keccak_f a := by
  obtain ⟨a1, h1, l1⟩ := keccak_f_two_states_spec a
  obtain ⟨a2, h2, l2⟩ := keccak_f_spec a
  rw [h1, h2, lanesOf_inj (l1.trans l2.symm)]

end Keccak256Proofs
