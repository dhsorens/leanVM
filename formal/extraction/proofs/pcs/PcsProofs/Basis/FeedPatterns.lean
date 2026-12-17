import PcsProofs.Basis.EndRun
import PcsProofs.Basis.LaneOps

/-!
# `Projection::feed`, the patterns

A block fed to a `Projection` is dotted with the table of every pattern active on it, once per
run of equal blocks, and the dot is written to the pattern's row of `q` at the block.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- A pattern's table against a block of words. -/
def dotP (pi : Array stable_primitives.field.lanes.portable.F192x8 8#usize)
    (W : Array F64 64#usize) : E :=
  ∑ x ∈ Finset.range 64, (lanesE pi).getD x 0 * ofK ((ks W.val).getD x 0)

/-- A row and a position in it, from the index of rows of `n`. -/
theorem idx_inj (n p p' x x' : ℕ) (hx : x < n) (hx' : x' < n) (h : p' * n + x' = p * n + x) :
    p' = p ∧ x' = x := by
  have hn : 0 < n := by omega
  have h1 : (p' * n + x') / n = p' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx', Nat.zero_add]
  have h2 : (p * n + x) / n = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hp : p' = p := by rw [← h1, h, h2]
  subst hp
  exact ⟨rfl, by omega⟩

/-- The length of a range of blocks. -/
theorem range_len (r : core.ops.range.Range Std.Usize) (h : r.start.val ≤ r.«end».val) :
    ∃ i, core.iter.traits.exact_size.ExactSizeIterator.len.default
        core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize r = ok i ∧
      i.val = r.«end».val - r.start.val := by
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_sub r.«end» r.start h
  refine ⟨i, ?_, hiv⟩
  show (if r.start ≤ r.«end» then r.«end» - r.start else ok 0#usize) = ok i
  rw [ite_eq_left (by scalar_tac), hi]

/-- An entry of a list of elements with one written. -/
theorem es_set_getD (l : List F192) (i m : ℕ) (x : F192) (hi : i < l.length) :
    (es (l.set i x)).getD m 0 = if m = i then toE x else (es l).getD m 0 := by
  simp only [es, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set]
  by_cases hm : m = i
  · subst hm
    simp [hi]
  · simp [hm, Ne.symm hm]

/-- **`feed`'s loop over the patterns**: the dot of every pattern active on the block, kept for
the run and written to `q`. -/
theorem feed_patterns (patterns : Slice stack_open.basis.Pattern)
    (blocks : core.ops.range.Range Std.Usize) (dots : alloc.vec.Vec (Option F192))
    (q : alloc.vec.Vec F192) (h : Std.Usize) (words : Array F64 64#usize)
    (Wd : ℕ → Array F64 64#usize) (n : ℕ)
    (hact : ∀ pat ∈ patterns.val, pat.active.val.length = n)
    (hb : blocks.start.val ≤ h.val) (he : h.val < blocks.«end».val) (hen : blocks.«end».val ≤ n)
    (hdl : dots.val.length = patterns.val.length)
    (hql : q.val.length = patterns.val.length * (blocks.«end».val - blocks.start.val))
    (hfit : (patterns.val.length + 1) * n ≤ Usize.max) (hW : Wd h.val = words)
    (hA : ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192), patterns.val[p]? = some pat →
      dots.val[p]? = some (some d) → toE d = dotP pat.pi words)
    (hB : ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ), patterns.val[p]? = some pat →
      blocks.start.val ≤ k → k < h.val → pat.active.val[k]? = some true →
      (es q.val).getD (p * (blocks.«end».val - blocks.start.val) + (k - blocks.start.val)) 0 =
        dotP pat.pi (Wd k)) :
    ∃ (dots' : alloc.vec.Vec (Option F192)) (q' : alloc.vec.Vec F192),
      stack_open.basis.Projection.feed_loop0 { iter := patterns, count := 0#usize } blocks dots q
        h words = ok (blocks, dots', q') ∧
      dots'.val.length = patterns.val.length ∧ q'.val.length = q.val.length ∧
      (∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192), patterns.val[p]? = some pat →
        dots'.val[p]? = some (some d) → toE d = dotP pat.pi words) ∧
      ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ), patterns.val[p]? = some pat →
        blocks.start.val ≤ k → k < h.val + 1 → pat.active.val[k]? = some true →
        (es q'.val).getD (p * (blocks.«end».val - blocks.start.val) + (k - blocks.start.val)) 0 =
          dotP pat.pi (Wd k) := by
  obtain ⟨b, hbd⟩ : ∃ b, b = blocks.start.val := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, e = blocks.«end».val := ⟨_, rfl⟩
  simp only [← hbd, ← hed] at hb he hen hql hB ⊢
  let full := patterns.val.zipIdx 0
  have hfl : full.length = patterns.val.length := by simp [full]
  have hloop : ∃ r : core.ops.range.Range Std.Usize × alloc.vec.Vec (Option F192) ×
      alloc.vec.Vec F192,
      stack_open.basis.Projection.feed_loop0 { iter := patterns, count := 0#usize } blocks dots q
        h words = ok r ∧ r.1 = blocks ∧
      r.2.1.val.length = patterns.val.length ∧ r.2.2.val.length = q.val.length ∧
      (∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192), patterns.val[p]? = some pat →
        r.2.1.val[p]? = some (some d) → toE d = dotP pat.pi words) ∧
      ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ), patterns.val[p]? = some pat →
        b ≤ k → k < h.val + 1 → pat.active.val[k]? = some true →
        (es r.2.2.val).getD (p * (e - b) + (k - b)) 0 = dotP pat.pi (Wd k) := by
    unfold stack_open.basis.Projection.feed_loop0
    refine VerifierProofs.Loops.list_loop _ VerifierProofs.Library.enumRep
      (fun l (acc : alloc.vec.Vec (Option F192) × alloc.vec.Vec F192) ↦ ∃ j, l = full.drop j ∧
        acc.1.val.length = patterns.val.length ∧ acc.2.val.length = q.val.length ∧
        (∀ (p : ℕ) (pat : stack_open.basis.Pattern) (d : F192), patterns.val[p]? = some pat →
          acc.1.val[p]? = some (some d) → toE d = dotP pat.pi words) ∧
        ∀ (p : ℕ) (pat : stack_open.basis.Pattern) (k : ℕ), patterns.val[p]? = some pat →
          b ≤ k → (k < h.val ∨ (k = h.val ∧ p < j)) → pat.active.val[k]? = some true →
          (es acc.2.val).getD (p * (e - b) + (k - b)) 0 = dotP pat.pi (Wd k)) _ ?_ ?_ full
      { iter := patterns, count := 0#usize } (dots, q)
      ⟨rfl, by
        have := patterns.property
        show 0 + patterns.val.length ≤ Usize.max
        scalar_tac⟩
      ⟨0, rfl, hdl, rfl, hA, fun p pat k hp hk hlt hak ↦ hB p pat k hp hk (by omega) hak⟩
    · rintro it ⟨D, Q⟩ hrep ⟨j, hl, hDl, hQl, hAi, hBi⟩
      dsimp only at hDl hQl hAi hBi
      have hj : patterns.val.length ≤ j := by
        have := congrArg List.length hl
        simp only [List.length_nil, List.length_drop, hfl] at this
        omega
      refine ⟨(blocks, D, Q), ?_, rfl, hDl, hQl, hAi, fun p pat k hp hk hlt hak ↦ ?_⟩
      · unfold stack_open.basis.Projection.feed_loop0.body
        rust_run [VerifierProofs.Library.enumRep_nil it hrep]
      · have hpl : p < patterns.val.length := (List.getElem?_eq_some_iff.mp hp).1
        exact hBi p pat k hp hk (by omega) hak
    · rintro it a xs ⟨D, Q⟩ hrep ⟨j, hl, hDl, hQl, hAi, hBi⟩
      dsimp only at hDl hQl hAi hBi
      have hjl : j < full.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hl
        cases hl
      have hjp : j < patterns.val.length := by omega
      have hdrop := List.drop_eq_getElem_cons hjl
      rw [← hl] at hdrop
      obtain ⟨ha, hxs⟩ := List.cons.inj hdrop
      have haj : a = (patterns.val[j], j) := by
        rw [ha]
        simp [full]
      obtain ⟨⟨p1, pattern⟩, it', hnext, ⟨hx2, hx1⟩, hrep'⟩ :=
        VerifierProofs.Library.enumRep_cons it a xs hrep
      rw [haj] at hx2 hx1
      replace hx2 : pattern = patterns.val[j] := hx2
      replace hx1 : p1.val = j := hx1
      have hpj : patterns.val[j]? = some pattern := by
        rw [List.getElem?_eq_getElem hjp, hx2]
      have hal : pattern.active.val.length = n := hact pattern (List.mem_of_getElem? hpj)
      obtain ⟨bv, hbv, hbvv⟩ := VerifierProofs.Library.vec_index pattern.active h (by
        show h.val < pattern.active.val.length
        omega)
      cases bv with
      | false =>
        refine ⟨it', (D, Q), ?_, hrep', j + 1, hxs, hDl, hQl, hAi,
          fun p pat k hp hk hlt hak ↦ ?_⟩
        · unfold stack_open.basis.Projection.feed_loop0.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hbv _).trans ?_
          rfl
        · by_cases hc : k = h.val ∧ p = j
          · obtain ⟨rfl, rfl⟩ := hc
            rw [hpj] at hp
            cases Option.some.inj hp
            rw [hbvv] at hak
            cases hak
          · exact hBi p pat k hp hk (by omega) hak
      | true =>
        obtain ⟨o1, ho1, ho1v⟩ := VerifierProofs.Library.vec_index D p1 (by
          show p1.val < D.val.length
          omega)
        obtain ⟨dot, hdot, hdotv⟩ : ∃ dot, (match o1 with
            | none => stack_open.basis.dot_block pattern.pi words
            | some dot1 => ok dot1) = ok dot ∧ toE dot = dotP pattern.pi words := by
          cases o1 with
          | none => exact dot_block_spec pattern.pi words
          | some d => exact ⟨d, rfl, hAi j pattern d hpj (by rw [← hx1]; exact ho1v)⟩
        obtain ⟨x0, back, hidx, -, hback⟩ := VerifierProofs.Library.vec_index_mut D p1 (by
          show p1.val < D.val.length
          omega)
        obtain ⟨i, hi, hiv⟩ := range_len blocks (by omega)
        rw [← hbd, ← hed] at hiv
        have hin : i.val ≤ n := by omega
        have hmul : p1.val * i.val ≤ patterns.val.length * n :=
          Nat.mul_le_mul (by omega) hin
        have hsucc : (patterns.val.length + 1) * n = patterns.val.length * n + n :=
          Nat.succ_mul _ _
        obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul p1 i (by omega)
        obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_add i1 h (by omega)
        obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_sub i2 blocks.start (by
          rw [← hbd]
          omega)
        have hi3v' : i3.val = j * (e - b) + (h.val - b) := by
          rw [hi3v, hi2v, hi1v, hiv, hx1, ← hbd]
          omega
        have hrow : (j + 1) * (e - b) ≤ patterns.val.length * (e - b) :=
          Nat.mul_le_mul_right _ (by omega)
        have hsj : (j + 1) * (e - b) = j * (e - b) + (e - b) := Nat.succ_mul _ _
        have hi3q : i3.val < Q.val.length := by
          rw [hQl, hql, hi3v']
          omega
        obtain ⟨x1, back1, hidx1, -, hback1⟩ := VerifierProofs.Library.vec_index_mut Q i3 hi3q
        refine ⟨it', (back (some dot), back1 dot), ?_, hrep', j + 1, hxs, ?_, ?_,
          fun p pat d hp hd ↦ ?_, fun p pat k hp hk hlt hak ↦ ?_⟩
        · unfold stack_open.basis.Projection.feed_loop0.body
          refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
          refine (Keccak256Proofs.bind_of_eq hbv _).trans ?_
          simp only [↓reduceIte]
          rust_run [ho1, hdot, hidx, hi, hi1, hi2, hi3, hidx1]
        · show (back (some dot)).val.length = _
          rw [hback, List.length_set, hDl]
        · show (back1 dot).val.length = _
          rw [hback1, List.length_set, hQl]
        · replace hd : (back (some dot)).val[p]? = some (some d) := hd
          rw [hback, hx1] at hd
          by_cases hpj' : p = j
          · subst hpj'
            rw [List.getElem?_set_self (by omega)] at hd
            rw [hpj] at hp
            cases Option.some.inj hp
            cases Option.some.inj (Option.some.inj hd)
            exact hdotv
          · rw [List.getElem?_set_ne (Ne.symm hpj')] at hd
            exact hAi p pat d hp hd
        · show (es (back1 dot).val).getD _ 0 = _
          have hke : k < e := by omega
          rw [hback1, es_set_getD _ _ _ _ hi3q, hi3v']
          by_cases hidxeq : p * (e - b) + (k - b) = j * (e - b) + (h.val - b)
          · obtain ⟨rfl, hkh⟩ := idx_inj (e - b) j p (h.val - b) (k - b) (by omega) (by omega)
              hidxeq
            have hkh' : k = h.val := by omega
            rw [hpj] at hp
            cases Option.some.inj hp
            rw [ite_eq_left hidxeq, hdotv, hkh', hW]
          · rw [ite_eq_right hidxeq]
            refine hBi p pat k hp hk ?_ hak
            by_contra hcon
            have hkh : k = h.val := by omega
            have hpp : p = j := by omega
            exact hidxeq (by rw [hkh, hpp])
  obtain ⟨⟨r1, d', q'⟩, h1, h2, h3, h4, h5, h6⟩ := hloop
  cases h2
  exact ⟨d', q', h1, h3, h4, h5, h6⟩

end PcsProofs.Basis
