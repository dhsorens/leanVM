import PcsProofs.RingSwitch.Defs

/-!
# `apply_map`'s loops

`apply_map` computes `Ψ` over `g` (a product, a sum and a squaring a challenge), then `Φ` over
`f` (a product, a sum and eight squarings a challenge): the folds of the statement's `ringPsi`
and `ringPhi`, a loop each, by induction on the challenges left.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.RingSwitch

/-- A squaring before the others is a squaring after them. -/
theorem repeat_sq_sq (n : ℕ) (a : E) :
    Nat.repeat (fun v : E ↦ v * v) n (a * a) = Nat.repeat (fun v : E ↦ v * v) (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.repeat (fun v : E ↦ v * v) n (a * a) * Nat.repeat (fun v : E ↦ v * v) n (a * a) = _
    rw [ih]
    rfl

/-- An `i32` range that is not exhausted gives its start and moves on. -/
theorem i32_next_lt (i e : Std.I32) (h : i.val < e.val) :
    ∃ s : Std.I32, s.val = i.val + 1 ∧
      core.IteratorRange.next core.I32.Insts.CoreIterRangeStep { start := i, «end» := e } =
        ok (some i, { start := s, «end» := e }) := by
  have := Keccak256Proofs.ok_of_triple (P := fun r ↦ ∃ s : Std.I32, s.val = i.val + 1 ∧
      r = (some i, ({ start := s, «end» := e } : core.ops.range.Range Std.I32)))
    (Hax.IteratorRange_next_spec i e (fun _ s hs ↦ by simpa using hs)
      (fun hge ↦ absurd h (by omega)))
  obtain ⟨v, hv, s, hs, rfl⟩ := this
  exact ⟨s, hs, hv⟩

/-- An exhausted `i32` range gives nothing. -/
theorem i32_next_ge (i e : Std.I32) (h : e.val ≤ i.val) :
    core.IteratorRange.next core.I32.Insts.CoreIterRangeStep { start := i, «end» := e } =
      ok (none, { start := i, «end» := e }) := by
  have := Keccak256Proofs.ok_of_triple (P := fun r ↦
      r = (none, ({ start := i, «end» := e } : core.ops.range.Range Std.I32)))
    (Hax.IteratorRange_next_spec i e (fun hlt ↦ absurd hlt (by omega)) (fun _ ↦ by simp))
  obtain ⟨v, hv, rfl⟩ := this
  exact hv

/-- **The squarings between two challenges of `f`**: the `n` left of the eight. -/
theorem squares_loop : ∀ (n : ℕ) (s : Std.I32) (psi : F192), s.val + n = 8 →
    ∃ r, ring_switch.apply_map_loop1_loop0 { start := s, «end» := 8#i32 } psi = ok r ∧
      toE r = Nat.repeat (fun v : E ↦ v * v) n (toE psi) := by
  have h8 : (8#i32 : Std.I32).val = 8 := rfl
  intro n
  induction n with
  | zero =>
    intro s psi hs
    refine ⟨psi, ?_, rfl⟩
    unfold ring_switch.apply_map_loop1_loop0
    refine Keccak256Proofs.Permutation.loop_done _ _ _ ?_
    exact (Keccak256Proofs.bind_of_eq (i32_next_ge s 8#i32 (by omega)) _).trans rfl
  | succ n ih =>
    intro s psi hs
    obtain ⟨s', hs', hnext⟩ := i32_next_lt s 8#i32 (by omega)
    obtain ⟨p, hp, hpv⟩ := Field.square_spec psi
    obtain ⟨r, hr, hrv⟩ := ih s' p (by omega)
    refine ⟨r, ?_, by rw [hrv, hpv, repeat_sq_sq]⟩
    have hstep : ring_switch.apply_map_loop1_loop0.body { start := s, «end» := 8#i32 } psi =
        ok (ControlFlow.cont ({ start := s', «end» := 8#i32 }, p)) :=
      (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hp _).trans rfl)
    unfold ring_switch.apply_map_loop1_loop0 at hr ⊢
    exact (Keccak256Proofs.Permutation.loop_cont _ _ _ hstep).trans hr

/-- **`apply_map`'s first loop is the fold of `Ψ`** over the challenges left. -/
theorem psi_loop : ∀ (l : List F192) (it : core.slice.iter.Iter F192) (frob psi : F192),
    (it : Slice F192).val = l →
    ∃ r, ring_switch.apply_map_loop0 it frob psi = ok r ∧
      toE r = ((es l).foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2))
        (toE psi, toE frob)).1 := by
  intro l
  induction l with
  | nil =>
    intro it frob psi hl
    refine ⟨psi, ?_, rfl⟩
    unfold ring_switch.apply_map_loop0
    refine Keccak256Proofs.Permutation.loop_done _ _ _ ?_
    exact (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.iter_next_nil it hl) _).trans rfl
  | cons x l ih =>
    intro it frob psi hl
    obtain ⟨it', hnext, hl'⟩ := VerifierProofs.Library.iter_next_cons it x l hl
    obtain ⟨m, hm, hmv⟩ := Field.mul_spec x frob
    obtain ⟨psi1, hpsi1, hpsi1v⟩ := Field.add_assign_spec psi m
    obtain ⟨frob1, hfrob1, hfrob1v⟩ := Field.square_spec frob
    obtain ⟨r, hr, hrv⟩ := ih it' frob1 psi1 hl'
    refine ⟨r, ?_, by rw [hrv, hpsi1v, hmv, hfrob1v]; rfl⟩
    have hstep : ring_switch.apply_map_loop0.body it frob psi =
        ok (ControlFlow.cont (it', frob1, psi1)) :=
      (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hm _).trans
        ((Keccak256Proofs.bind_of_eq hpsi1 _).trans
          ((Keccak256Proofs.bind_of_eq hfrob1 _).trans rfl)))
    unfold ring_switch.apply_map_loop0 at hr ⊢
    exact (Keccak256Proofs.Permutation.loop_cont _ _ _ hstep).trans hr

/-- **`apply_map`'s second loop is the fold of `Φ`** over the challenges left. -/
theorem phi_loop : ∀ (l : List F192) (it : core.slice.iter.Iter F192) (psi phi : F192),
    (it : Slice F192).val = l →
    ∃ r, ring_switch.apply_map_loop1 it psi phi = ok r ∧
      toE r = ((es l).foldl (fun (acc : E × E) fP ↦
        (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2))
        (toE phi, toE psi)).1 := by
  intro l
  induction l with
  | nil =>
    intro it psi phi hl
    refine ⟨phi, ?_, rfl⟩
    unfold ring_switch.apply_map_loop1
    refine Keccak256Proofs.Permutation.loop_done _ _ _ ?_
    exact (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.iter_next_nil it hl) _).trans rfl
  | cons x l ih =>
    intro it psi phi hl
    obtain ⟨it', hnext, hl'⟩ := VerifierProofs.Library.iter_next_cons it x l hl
    obtain ⟨m, hm, hmv⟩ := Field.mul_spec x psi
    obtain ⟨phi1, hphi1, hphi1v⟩ := Field.add_assign_spec phi m
    obtain ⟨psi1, hpsi1, hpsi1v⟩ := squares_loop 8 0#i32 psi rfl
    obtain ⟨r, hr, hrv⟩ := ih it' psi1 phi1 hl'
    refine ⟨r, ?_, by rw [hrv, hphi1v, hmv, hpsi1v]; rfl⟩
    have hstep : ring_switch.apply_map_loop1.body it psi phi =
        ok (ControlFlow.cont (it', psi1, phi1)) :=
      (Keccak256Proofs.bind_of_eq hnext _).trans ((Keccak256Proofs.bind_of_eq hm _).trans
        ((Keccak256Proofs.bind_of_eq hphi1 _).trans
          ((Keccak256Proofs.bind_of_eq hpsi1 _).trans rfl)))
    unfold ring_switch.apply_map_loop1 at hr ⊢
    exact (Keccak256Proofs.Permutation.loop_cont _ _ _ hstep).trans hr

/-- The challenges split in two: `f`, then `g`. -/
theorem split_challenges (challenges : Array F192 16#usize) :
    ∃ f g : Slice F192, core.slice.Slice.split_at challenges.to_slice 8#usize = ok (f, g) ∧
      f.val = challenges.val.take 8 ∧ g.val = challenges.val.drop 8 := by
  have hn : 8#usize ≤ challenges.to_slice.length := by
    have : challenges.val.length = 16 := challenges.property
    scalar_tac
  simp only [core.slice.Slice.split_at, rust_primitives.slice.slice_split_at,
    Aeneas.Std.core.slice.Slice.split_at, hn, ↓reduceDIte]
  exact ⟨_, _, rfl, by simp, by simp⟩

/-- **`apply_map` is the statement's `Φ`** (`ringPhi`). -/
theorem apply_map_eq (value : F192) (challenges : Array F192 16#usize) :
    ∃ r, ring_switch.apply_map value challenges = ok r ∧
      toE r = ringPhi (fOf challenges) (gOf challenges) (toE value) := by
  have hhalf : ring_switch.MAP_CHALLENGES / 2#usize = ok 8#usize := by
    unfold ring_switch.MAP_CHALLENGES
    rfl
  obtain ⟨f, g, hsplit, hf, hg⟩ := split_challenges challenges
  obtain ⟨psi, hpsi, hpsiv⟩ := psi_loop g.val g value ⟨0#u64, 0#u64, 0#u64⟩ rfl
  obtain ⟨phi, hphi, hphiv⟩ := phi_loop f.val f psi ⟨0#u64, 0#u64, 0#u64⟩ rfl
  refine ⟨phi, ?_, ?_⟩
  · unfold ring_switch.apply_map
    refine (Keccak256Proofs.bind_of_eq (v := challenges.to_slice) rfl _).trans
      ((Keccak256Proofs.bind_of_eq hhalf _).trans ((Keccak256Proofs.bind_of_eq hsplit _).trans
        ((Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_)))
    exact (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.slice_into_iter g) _).trans
      ((Keccak256Proofs.bind_of_eq hpsi _).trans
        ((Keccak256Proofs.bind_of_eq (VerifierProofs.Library.slice_into_iter f) _).trans hphi))
  · rw [hphiv, hpsiv, hf, hg]
    rfl

/-- **`coordinate_weights` is `Φ` on the coordinate basis.** -/
theorem coordinate_weights_eq (challenges : Array F192 16#usize) :
    ∃ phi, ring_switch.coordinate_weights challenges = ok phi ∧
      es phi.val = (List.range 192).map fun w ↦
        ringPhi (fOf challenges) (gOf challenges) (unitE w) := by
  obtain ⟨phi, hphi, hphiv⟩ := Keccak256Proofs.from_fn_pred 192#usize
    ring_switch.coordinate_weights.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192 challenges
    (fun w r ↦ toE r = ringPhi (fOf challenges) (gOf challenges) (unitE w)) (fun i hi ↦ by
      obtain ⟨b, hb, hbv⟩ := Field.unit_spec i hi
      obtain ⟨r, hr, hrv⟩ := apply_map_eq b challenges
      exact ⟨r, (Keccak256Proofs.bind_of_eq hb _).trans ((Keccak256Proofs.bind_of_eq hr _).trans
        rfl), by rw [hrv, hbv]; rfl⟩)
  refine ⟨phi, hphi, ?_⟩
  have hlen : phi.val.length = 192 := phi.property
  refine List.ext_getElem (by simp [es, hlen]) fun n h1 h2 ↦ ?_
  have hn : n < 192 := by simpa using h2
  have hp := hphiv n hn
  rw [getElem!_pos phi.val n (by omega)] at hp
  simp only [es, List.getElem_map, List.getElem_range]
  exact hp

end PcsProofs.RingSwitch
