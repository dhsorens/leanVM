import PcsProofs.Basis.SliceEq

/-!
# `initial_basis`: the patterns

`initial_basis` groups the point claims by their six low factors: a claim joins the pattern
with its factors, or starts one. Every claim ends in one pattern, once, and a pattern holds the
table of its factors over a block, eight values to a lane.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A list of `8 m` values is its `m` runs of eight. -/
theorem chunks8 {α : Type} : ∀ (m : ℕ) (l : List α), l.length = 8 * m →
    (List.range m).flatMap (fun n ↦ (l.drop (8 * n)).take 8) = l
  | 0, l, h => by
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | m + 1, l, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hfun : (fun n ↦ (l.drop (8 * (n + 1))).take 8) =
        fun n ↦ ((l.drop 8).drop (8 * n)).take 8 := by
      funext n
      rw [List.drop_drop]
      congr 2
      omega
    show (l.drop (8 * 0)).take 8 ++ (List.range m).flatMap (fun n ↦ (l.drop (8 * (n + 1))).take 8) = l
    rw [hfun, chunks8 m (l.drop 8) (by rw [List.length_drop]; omega)]
    exact List.take_append_drop 8 l

/-- A list is its entries in order. -/
theorem list_eq_range_map {α : Type} [Inhabited α] (l : List α) :
    l = (List.range l.length).map fun n ↦ l[n]! := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, getElem!_pos l i h1]

/-- `Vec::new` is empty. -/
theorem vec_new_ok (T : Type) : alloc.vec.Vec.new T = ok (Slice.new T) := by
  simp only [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact Aeneas.Std.bind_ok _ _

/-- `is_none` of a value. -/
theorem is_none_some {T : Type} (q : T) : core.option.Option.is_none (some q) = ok false := by
  simp [core.option.Option.is_none, core.option.Option.is_some]

/-- `is_none` of no value. -/
theorem is_none_none {T : Type} :
    core.option.Option.is_none (none : Option T) = ok true := by
  simp [core.option.Option.is_none, core.option.Option.is_some]

/-- **`in_lanes` keeps the 64 values of a block**, eight to a lane. -/
theorem in_lanes_eq (v : Array F192 64#usize) :
    ∃ a, stack_open.basis.in_lanes v = ok a ∧ lanesE a = es v.val := by
  have hv : v.val.length = 64 := v.property
  have hinh : Inhabited stable_primitives.field.lanes.portable.F192x8 :=
    ⟨Std.Array.make 8#usize (List.replicate 8 ⟨0#u64, 0#u64, 0#u64⟩) rfl⟩
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.from_fn_pred 8#usize
    stack_open.basis.in_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192x8 v
    (fun i (r : stable_primitives.field.lanes.portable.F192x8) ↦
      r.val = (v.val.drop (8 * i)).take 8)
    (fun i hi ↦ by
      have hi' : i.val < 8 := hi
      have h8 : (8#usize : Std.Usize).val = 8 := rfl
      obtain ⟨j, hj, hjv⟩ := VerifierProofs.Multilinear.usize_mul 8#usize i (by scalar_tac)
      have hjv' : j.val = 8 * i.val := hjv
      obtain ⟨s0, hs0, hs0v⟩ := Keccak256Proofs.array_as_slice v
      obtain ⟨s, hs, hsv⟩ := VerifierProofs.Library.slice_index_from s0 j (by
        show j.val ≤ s0.val.length
        rw [hs0v, hv]
        omega)
      obtain ⟨s1, hs1, hs1v⟩ := PcsProofs.Ntt.slice_range_to s 8#usize (by
        show 8 ≤ s.val.length
        rw [hsv, hs0v, List.length_drop, hv]
        omega)
      obtain ⟨fx, hfx, hfxv⟩ := load_eq s1 (by
        show s1.val.length = 8
        rw [hs1v, hsv, hs0v, List.length_take, List.length_drop, hv]
        omega)
      refine ⟨fx, ?_, by rw [hfxv, hs1v, hsv, hs0v, hjv']; rfl⟩
      have hidx : core.Array.Insts.CoreOpsIndexIndex.index
          (core.Slice.Insts.CoreOpsIndexIndex
            (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice F192))
          v { start := j } = ok s := (Keccak256Proofs.bind_of_eq hs0 _).trans hs
      show stack_open.basis.in_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192x8.call_mut
        v i = _
      unfold stack_open.basis.in_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF192x8.call_mut
      rust_run [hj, hidx, hs1, hfx])
  refine ⟨a, ha, ?_⟩
  have ha8 : a.val.length = 8 := a.property
  have hl := list_eq_range_map a.val
  rw [ha8] at hl
  rw [lanesE, hl, List.flatMap_map, ← chunks8 8 v.val hv, es, List.map_flatMap,
    List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun n hn ↦ ?_)
  have := hav n (List.mem_range.mp hn)
  rw [this]
  rfl

/-- **`initial_basis`'s search for a pattern**: a pattern it finds has the factors sought. -/
theorem find_loop (v : alloc.vec.Vec stack_open.basis.Pattern)
    (low : Slice (Array F192 2#usize)) :
    ∃ found, stack_open.basis.initial_basis_loop2_loop0
        { start := 0#usize, «end» := Slice.len v } v low none = ok found ∧
      ∀ q : Std.Usize, found = some q →
        ∃ p, v.val[q.val]? = some p ∧ p.factors.val = low.val := by
  unfold stack_open.basis.initial_basis_loop2_loop0
  refine VerifierProofs.Loops.range_loop _ (Slice.len v)
    (fun _ (found : Option Std.Usize) ↦ ∀ q : Std.Usize, found = some q →
      ∃ p, v.val[q.val]? = some p ∧ p.factors.val = low.val) _ ?_ ?_
    0#usize none (by scalar_tac) (by simp)
  · rintro i found hi hinv
    refine ⟨found, ?_, hinv⟩
    unfold stack_open.basis.initial_basis_loop2_loop0.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro i found hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hi2 : i.val < v.val.length := hi
    cases found with
    | some q =>
      refine ⟨i', some q, hi', ?_, hinv⟩
      unfold stack_open.basis.initial_basis_loop2_loop0.body
      refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      refine (Keccak256Proofs.bind_of_eq (is_none_some q) _).trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
    | none =>
      obtain ⟨p1, hp1, hp1v⟩ := VerifierProofs.Library.vec_index v i hi2
      obtain ⟨b1, hb1, hb1v⟩ := factors_eq_imp p1.factors low
      cases b1 with
      | false =>
        refine ⟨i', none, hi', ?_, hinv⟩
        unfold stack_open.basis.initial_basis_loop2_loop0.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq is_none_none _).trans ?_
        simp only [↓reduceIte]
        refine (Keccak256Proofs.bind_of_eq hp1 _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (vec_as_slice p1.factors) _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hb1 _).trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        refine ⟨i', some i, hi', ?_, fun q hq ↦ ?_⟩
        · unfold stack_open.basis.initial_basis_loop2_loop0.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          refine (Keccak256Proofs.bind_of_eq is_none_none _).trans ?_
          simp only [↓reduceIte]
          refine (Keccak256Proofs.bind_of_eq hp1 _).trans ?_
          refine (Keccak256Proofs.bind_of_eq (vec_as_slice p1.factors) _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hb1 _).trans ?_
          simp only [↓reduceIte]
        · obtain rfl : i = q := Option.some.inj hq
          exact ⟨p1, hp1v, hb1v rfl⟩

/-- Replacing an entry by one that maps to a value more appends the value, up to order. -/
theorem perm_flatMap_set {α β : Type} (f : α → List β) (x : α) (c : β) :
    ∀ (l : List α) (p : ℕ) (a : α), l[p]? = some a → f x = f a ++ [c] →
      ((l.set p x).flatMap f).Perm (l.flatMap f ++ [c])
  | [], p, a, h, _ => by simp at h
  | b :: l, 0, a, h, hx => by
    obtain rfl : b = a := by simpa using h
    rw [List.set_cons_zero, List.flatMap_cons, List.flatMap_cons, hx, List.append_assoc,
      List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  | b :: l, p + 1, a, h, hx => by
    rw [List.set_cons_succ, List.flatMap_cons, List.flatMap_cons, List.append_assoc]
    exact List.Perm.append_left _ (perm_flatMap_set f x c l p a (by simpa using h) hx)

/-- **What the patterns hold after the first `c` claims**, for claims with factors `fs`: each
pattern the table of its six factors and claims with those low factors, and every claim below
`c` in one pattern, once. -/
def PatsInv (fs : List (List (E × E))) (c : ℕ) (ps : List stack_open.basis.Pattern) : Prop :=
  (∀ p ∈ ps, lanesE p.pi = tableL (facs p.factors.val) ∧ p.factors.val.length = 6 ∧
    p.claims.val.length ≤ c ∧
    ∀ k ∈ p.claims.val, k.val < c ∧ (fs.getD k.val []).take 6 = facs p.factors.val) ∧
  (ps.flatMap fun p ↦ nats p.claims.val).Perm (List.range c) ∧ ps.length ≤ c

/-- **`initial_basis`'s loop over the claims' low factors**: the patterns. -/
theorem patterns_build (factors : alloc.vec.Vec (alloc.vec.Vec (Array F192 2#usize)))
    (hall : ∀ v ∈ factors.val, 6 ≤ v.val.length) :
    ∃ ps, stack_open.basis.initial_basis_loop2
        { start := 0#usize, «end» := Slice.len factors } factors
        (Slice.new stack_open.basis.Pattern) = ok ps ∧
      PatsInv (facss factors.val) factors.val.length ps.val := by
  have hmax := factors.property
  unfold stack_open.basis.initial_basis_loop2
  refine VerifierProofs.Loops.range_loop _ (Slice.len factors)
    (fun i (ps : alloc.vec.Vec stack_open.basis.Pattern) ↦
      PatsInv (facss factors.val) i ps.val) _ ?_ ?_
    0#usize _ (by scalar_tac) ⟨by simp, by simp, by simp⟩
  · rintro i ps hi hinv
    have hi' : i.val = factors.val.length := hi
    refine ⟨ps, ?_, by rw [← hi']; exact hinv⟩
    unfold stack_open.basis.initial_basis_loop2.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro c ps hc ⟨hpat, hperm, hlen⟩
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    have hc2 : c.val < factors.val.length := hc
    obtain ⟨v1, hv1, hv1v⟩ := VerifierProofs.Library.vec_index factors c hc2
    have h6 := hall v1 (List.mem_of_getElem? hv1v)
    have h6' : (6#usize : Std.Usize).val = 6 := rfl
    obtain ⟨low, hlow, hlowv⟩ := vec_range_to v1 6#usize (by omega)
    have hlowl : low.val.length = 6 := by
      rw [hlowv, List.length_take]
      omega
    have hfc : ((facss factors.val).getD c.val []).take 6 = facs low.val := by
      rw [hlowv, facs, List.map_take, ← facs]
      simp [facss, List.getD_eq_getElem?_getD, hv1v]
    obtain ⟨found, hfound, hfoundv⟩ := find_loop ps low
    cases found with
    | none =>
      obtain ⟨v2, hv2, hv2v⟩ := table_eq low (by
        show 2 ^ low.val.length ≤ _
        rw [hlowl]
        scalar_tac)
      have hv2l : v2.val.length = (64#usize : Std.Usize).val := by
        have := congrArg List.length hv2v
        rw [tableL_length, facs_length, hlowl] at this
        simpa [es] using this
      obtain ⟨a1, ha1, ha1v⟩ := in_lanes_eq (Std.Array.make 64#usize v2.val hv2l)
      rw [make_val] at ha1v
      obtain ⟨v3, hv3, hv3v⟩ := VerifierProofs.Library.to_vec
        (core.Array.Insts.CoreCloneClone 2#usize
          stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone)
        (fun x ↦ Keccak256Proofs.array_clone _ (fun _ ↦ rfl) x) low
      obtain ⟨y, hy, hyv⟩ : ∃ y : Slice Std.Usize,
          lift (Std.Array.to_slice (Std.Array.make 1#usize [c])) = ok y ∧ y.val = [c] :=
        ⟨_, rfl, by simp⟩
      obtain ⟨P, hP⟩ : ∃ P : stack_open.basis.Pattern, P =
        ({ factors := v3, pi := a1, claims := y, active := Slice.new Bool } :
          stack_open.basis.Pattern) := ⟨_, rfl⟩
      obtain ⟨ps', hps', hps'v⟩ := VerifierProofs.Loops.vec_push ps P (by
        show ps.val.length < _
        omega)
      have hc'v : c'.val = c.val + 1 := hc'
      refine ⟨c', ps', hc', ?_, ?_, ?_, ?_⟩
      · unfold stack_open.basis.initial_basis_loop2.body
        rw [hP] at hps'
        rw [LOW_VARS_eq]
        rust_run [hnext, hv1, hlow, VerifierProofs.Library.vec_len ps, hfound, hv2,
          vec_as_slice v2, try_from_ok 64#usize v2 hv2l, expect_ok _ _, ha1, hv3, hy,
          VerifierProofs.Whir.into_vec_ok y,
          vec_new_ok Bool, hps']
      · intro p hp
        rw [hps'v, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨h1, h2, h3, h4⟩ := hpat p hp
          exact ⟨h1, h2, by omega, fun k hk ↦ ⟨by have := (h4 k hk).1; omega, (h4 k hk).2⟩⟩
        · rw [hP]
          refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
          · show lanesE a1 = tableL (facs v3.val)
            rw [ha1v, hv2v, hv3v]
          · show v3.val.length = 6
            rw [hv3v, hlowl]
          · show y.val.length ≤ _
            rw [hyv]
            show 1 ≤ c'.val
            omega
          · have hk' : k ∈ y.val := hk
            rw [hyv, List.mem_singleton] at hk'
            subst hk'
            refine ⟨by omega, ?_⟩
            show _ = facs v3.val
            rw [hv3v]
            exact hfc
      · rw [hps'v, List.flatMap_append, hc'v, List.range_succ, hP]
        refine List.Perm.append hperm ?_
        show (nats y.val ++ []).Perm [c.val]
        rw [hyv]
        simp [nats]
      · rw [hps'v, List.length_append]
        show ps.val.length + 1 ≤ c'.val
        omega
    | some q =>
      obtain ⟨p0, hp0, hp0f⟩ := hfoundv q rfl
      have hq : q.val < ps.val.length := (List.getElem?_eq_some_iff.mp hp0).1
      obtain ⟨p1, back, hback, hp1v, hbackv⟩ :=
        VerifierProofs.Library.vec_index_mut ps q hq
      obtain rfl : p1 = p0 := Option.some.inj (hp1v.symm.trans hp0)
      obtain ⟨h1, h2, h3, h4⟩ := hpat p1 (List.mem_of_getElem? hp0)
      obtain ⟨v2, hv2, hv2v⟩ := VerifierProofs.Loops.vec_push p1.claims c (by
        show p1.claims.val.length < _
        omega)
      have hc'v : c'.val = c.val + 1 := hc'
      refine ⟨c', back { p1 with claims := v2 }, hc', ?_, ?_, ?_, ?_⟩
      · unfold stack_open.basis.initial_basis_loop2.body
        rw [LOW_VARS_eq]
        rust_run [hnext, hv1, hlow, VerifierProofs.Library.vec_len ps, hfound, hback, hv2]
      · intro p hp
        rw [hbackv] at hp
        rcases List.mem_or_eq_of_mem_set hp with hp | rfl
        · obtain ⟨g1, g2, g3, g4⟩ := hpat p hp
          exact ⟨g1, g2, by omega, fun k hk ↦ ⟨by have := (g4 k hk).1; omega, (g4 k hk).2⟩⟩
        · refine ⟨h1, h2, ?_, fun k hk ↦ ?_⟩
          · show v2.val.length ≤ _
            rw [hv2v, List.length_append]
            show p1.claims.val.length + 1 ≤ _
            omega
          · have hk' : k ∈ v2.val := hk
            rw [hv2v, List.mem_append, List.mem_singleton] at hk'
            rcases hk' with hk' | rfl
            · exact ⟨by have := (h4 k hk').1; omega, (h4 k hk').2⟩
            · refine ⟨by omega, ?_⟩
              show _ = facs p1.factors.val
              rw [hp0f]
              exact hfc
      · rw [hbackv, hc'v, List.range_succ]
        refine (perm_flatMap_set (fun p : stack_open.basis.Pattern ↦ nats p.claims.val) _ c.val
          ps.val q.val p1 hp0 ?_).trans (List.Perm.append_right _ hperm)
        show nats v2.val = _
        rw [hv2v, nats, List.map_append]
        rfl
      · rw [hbackv, List.length_set]
        show ps.val.length ≤ c'.val
        omega

end PcsProofs.Basis
