import PcsProofs.Basis.LiftBlock

/-!
# `Terms::lift_block`: the ring claims

A ring claim adds to a position the row of its 192 terms against the coordinates of its weight
there (`coordSum`): `lift_block` folds the weight's bytes against the tables of the row.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- `&mut s[i]`, and the slice with a value written back. -/
theorem slice_index_mut {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧ s.val[i.val]? = some x ∧
      ∀ y, (back y : Slice T).val = s.val.set i.val y := by
  have hs : Slice.index_mut_usize s i ⦃ r => s.val[i.val]? = some r.1 ∧ r.2 = s.set i ⦄ := by
    step*
    simp_all
  obtain ⟨⟨x, back⟩, hx, hxv, hback⟩ := WP.spec_imp_exists hs
  exact ⟨x, back, hx, hxv, fun y ↦ by simp at hback; simp [hback]⟩

/-- The terms `ws` of a ring claim at the coordinates of `e`. -/
def coordSum (ws : List E) (e : E) : E :=
  ∑ w ∈ Finset.range 192, if coordE e w then ws.getD w 0 else 0

/-- Zero has no coordinate. -/
theorem coordSum_zero (ws : List E) : coordSum ws 0 = 0 := by
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have : coordE 0 w = false := by
    unfold coordE
    split_ifs <;> exact Nat.zero_testBit _
  rw [this]
  rfl

/-- **The fold of an element's bytes against tables of `ws`** is `ws` at its coordinates. -/
theorem fold_coord (x : F192) (l : List Std.U8)
    (hl : l = limbBytes x.c0 ++ limbBytes x.c1 ++ limbBytes x.c2) (ws : List E) :
    (∑ j ∈ Finset.range 24, ∑ b ∈ Finset.range 8,
      if (l[j]!).val.testBit b then ws.getD (8 * j + b) 0 else 0) = coordSum ws (toE x) := by
  rw [coordSum, show 192 = 24 * 8 from rfl, Multilinear.sum_range_rows]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [le_bytes_bit x l hl j b (Finset.mem_range.mp hj) (Finset.mem_range.mp hb), Nat.mul_comm j 8]

/-- **A ring claim added to a block**: `lift_block`'s loop over the positions. -/
theorem ring_loop (rings : alloc.vec.Vec stack_open.basis.Ring)
    (phis : Slice stable_primitives.bit_fold.BitFold) (r : Std.Usize) (R : stack_open.basis.Ring)
    (hR : rings.val[r.val]? = some R) (bf : stable_primitives.bit_fold.BitFold)
    (hbf : phis.val[r.val]? = some bf) (ws : List E) (hws : BitFoldIs bf ws)
    (h192 : ws.length = 192) (e_hi : F192) (out : Slice F192) (hout : out.length = 64) :
    ∃ out', stack_open.basis.Terms.lift_block_loop1_loop0 { start := 0#usize, «end» := 64#usize }
        rings phis out r e_hi = ok out' ∧ out'.length = 64 ∧
      ∀ x, x < 64 → (tableE out'.val).getD x 0 =
        (tableE out.val).getD x 0 + coordSum ws ((es R.e_lo.val).getD x 0 * toE e_hi) := by
  unfold stack_open.basis.Terms.lift_block_loop1_loop0
  refine VerifierProofs.Loops.range_loop _ 64#usize
    (fun k (o : Slice F192) ↦ o.length = 64 ∧ ∀ y, y < 64 → (tableE o.val).getD y 0 =
      if y < k then (tableE out.val).getD y 0 + coordSum ws ((es R.e_lo.val).getD y 0 * toE e_hi)
      else (tableE out.val).getD y 0) _ ?_ ?_ 0#usize out (by scalar_tac)
    ⟨hout, fun y hy ↦ by simp⟩
  · rintro i o hi ⟨hlen, hinv⟩
    refine ⟨o, ?_, hlen, fun y hy ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop1_loop0.body
      rust_run [Keccak256Proofs.range_next_ge i 64#usize hi.ge]
    · have hi64 : i.val = 64 := hi
      rw [hinv y hy, hi64]
      simp only [hy, ↓reduceIte]
  · rintro x o hx ⟨hlen, hinv⟩
    obtain ⟨x', hx', hnext⟩ := Keccak256Proofs.range_next_lt x 64#usize hx
    have hx64 : x.val < 64 := hx
    have holen : o.val.length = 64 := hlen
    obtain ⟨f, back, hback, hfv, hbackv⟩ := slice_index_mut o x (by omega)
    obtain ⟨bf', hbf', hbf'v⟩ := VerifierProofs.Library.slice_index phis r
      (List.getElem?_eq_some_iff.mp hbf).1
    obtain rfl : bf' = bf := Option.some.inj (hbf'v.symm.trans hbf)
    obtain ⟨R', hR', hR'v⟩ := VerifierProofs.Library.vec_index rings r
      (List.getElem?_eq_some_iff.mp hR).1
    obtain rfl : R' = R := Option.some.inj (hR'v.symm.trans hR)
    obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Layout.array_index R'.e_lo x (by
      rw [R'.e_lo.property]
      exact hx64)
    obtain ⟨f2, hf2, hf2v⟩ := Field.mul_spec f1 e_hi
    obtain ⟨arr, harr, harrv⟩ := to_le_bytes_eq f2
    obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice arr
    have hs24 : s.length = 24 := by
      show s.val.length = 24
      rw [hsv]
      exact arr.property
    have htab : bf'.tables.length = 24 := by
      have := hws.1
      show bf'.tables.val.length = 24
      omega
    obtain ⟨f3, hf3, hf3v⟩ := fold_row_spec bf' ws hws s (hs24.trans htab.symm)
    obtain ⟨f4, hf4, hf4v⟩ := Field.add_assign_spec f f3
    refine ⟨x', back f4, hx', ?_, ?_, fun y hy ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop1_loop0.body
      rust_run [hnext, hback, hbf', hR', hf1, hf2, harr, hs, hf3, hf4]
    · show (back f4).val.length = 64
      rw [hbackv, List.length_set]
      exact holen
    · rw [hbackv, Multilinear.tableE_set_getD _ _ _ _ (by omega), hx']
      by_cases hyx : y = x.val
      · have hfo : toE f = (tableE out.val).getD x.val 0 := by
          rw [← Multilinear.tableE_getD _ _ _ hfv, hinv _ hx64]
          simp only [lt_irrefl, ↓reduceIte]
        have he : (es R'.e_lo.val).getD x.val 0 = toE f1 := by
          rw [← tableE_es, Multilinear.tableE_getD _ _ _ hf1v]
        simp only [hyx, ↓reduceIte, show x.val < x.val + 1 by omega]
        rw [hf4v, hfo, hf3v, hs24, fold_coord f2 s.val (hsv.trans harrv) ws, hf2v, he]
      · simp only [hyx, ↓reduceIte, hinv y hy]
        by_cases h1 : y < x.val
        · simp only [h1, show y < x.val + 1 by omega, ↓reduceIte]
        · simp only [h1, show ¬ y < x.val + 1 by omega, ↓reduceIte]

/-- Ring claim `r`'s weight at position `x` of block `h`. -/
def ringAt (rings : List stack_open.basis.Ring) (h x r : ℕ) : E :=
  match rings[r]? with
  | some R => (es R.e_lo.val).getD x 0 * (es R.e_hi.val).getD h 0
  | none => 0

/-- **`lift_block`'s loop over the ring claims** adds each claim's terms `ws r` at the
coordinates of its weight. -/
theorem rings_loop (rings : alloc.vec.Vec stack_open.basis.Ring)
    (phis : Slice stable_primitives.bit_fold.BitFold) (ws : ℕ → List E)
    (hphis : ∀ r, r < rings.val.length →
      ∃ bf, phis.val[r]? = some bf ∧ BitFoldIs bf (ws r) ∧ (ws r).length = 192)
    (h : Std.Usize) (hh : ∀ R ∈ rings.val, h.val < R.e_hi.val.length) (out : Slice F192)
    (hout : out.length = 64) :
    ∃ out', stack_open.basis.Terms.lift_block_loop1
        { start := 0#usize, «end» := Slice.len rings } rings phis h out = ok out' ∧
      out'.length = 64 ∧ ∀ x, x < 64 → (tableE out'.val).getD x 0 = (tableE out.val).getD x 0 +
        ∑ r ∈ Finset.range rings.val.length, coordSum (ws r) (ringAt rings.val h.val x r) := by
  unfold stack_open.basis.Terms.lift_block_loop1
  refine VerifierProofs.Loops.range_loop _ (Slice.len rings)
    (fun i (o : Slice F192) ↦ o.length = 64 ∧ ∀ x, x < 64 → (tableE o.val).getD x 0 =
      (tableE out.val).getD x 0 +
        ∑ r ∈ Finset.range i, coordSum (ws r) (ringAt rings.val h.val x r)) _ ?_ ?_
    0#usize out (by scalar_tac) ⟨hout, fun x hx ↦ by simp⟩
  · rintro i o hi ⟨hlen, hinv⟩
    refine ⟨o, ?_, hlen, fun x hx ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop1.body
      rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
    · have hi' : i.val = rings.val.length := hi
      rw [hinv x hx, hi']
  · rintro r o hr ⟨hlen, hinv⟩
    obtain ⟨r', hr', hnext⟩ := Keccak256Proofs.range_next_lt r _ hr
    have hr'' : r.val < rings.val.length := hr
    obtain ⟨R, hR, hRv⟩ := VerifierProofs.Library.vec_index rings r hr''
    obtain ⟨e_hi, he_hi, he_hiv⟩ := VerifierProofs.Library.vec_index R.e_hi h
      (hh R (List.mem_of_getElem? hRv))
    have hat : ∀ x, ringAt rings.val h.val x r.val = (es R.e_lo.val).getD x 0 * toE e_hi := by
      intro x
      simp only [ringAt, hRv]
      rw [← tableE_es R.e_hi.val, Multilinear.tableE_getD _ _ _ he_hiv]
    by_cases hne : toE e_hi ≠ 0
    · obtain ⟨bf, hbf, hbfI, hl⟩ := hphis r.val hr''
      obtain ⟨o1, ho1, ho1l, ho1v⟩ := ring_loop rings phis r R hRv bf hbf (ws r.val) hbfI hl e_hi o
        hlen
      refine ⟨r', o1, hr', ?_, ho1l, fun x hx ↦ ?_⟩
      · unfold stack_open.basis.Terms.lift_block_loop1.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hR _).trans ?_
        refine (Keccak256Proofs.bind_of_eq he_hi _).trans ?_
        refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero e_hi) _).trans ?_
        rw [decide_eq_true hne]
        simp only [↓reduceIte]
        rust_run [BLOCK_eq, ho1]
      · rw [ho1v x hx, hinv x hx, hr', Finset.sum_range_succ, hat, add_assoc]
    · refine ⟨r', o, hr', ?_, hlen, fun x hx ↦ ?_⟩
      · unfold stack_open.basis.Terms.lift_block_loop1.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hR _).trans ?_
        refine (Keccak256Proofs.bind_of_eq he_hi _).trans ?_
        refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero e_hi) _).trans ?_
        rw [decide_eq_false hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hinv x hx, hr', Finset.sum_range_succ, hat, not_not.mp hne, mul_zero, coordSum_zero,
          add_zero]

/-- **`lift_block` adds the patterns and the ring claims to a block**, the ring claims' terms
`ws r` held by `phis`. -/
theorem lift_block_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : Slice F192) (ha : a.length = nTerms cl rg)
    (phis : Slice stable_primitives.bit_fold.BitFold) (ws : ℕ → List E)
    (hphis : ∀ r, r < terms.rings.val.length →
      ∃ bf, phis.val[r]? = some bf ∧ BitFoldIs bf (ws r) ∧ (ws r).length = 192)
    (h : Std.Usize) (hh : h.val < 2 ^ (lv - 6)) (out : Slice F192) (hout : out.length = 64) :
    ∃ out', stack_open.basis.Terms.lift_block terms a phis h out = ok out' ∧ out'.length = 64 ∧
      ∀ x, x < 64 → (tableE out'.val).getD x 0 = (tableE out.val).getD x 0 +
        patSum lv cl a.val h.val x terms.patterns.val +
        ∑ r ∈ Finset.range terms.rings.val.length,
          coordSum (ws r) (ringAt terms.rings.val h.val x r) := by
  obtain ⟨o1, ho1, ho1l, ho1v⟩ := patterns_loop hT a ha h hh out hout
  obtain ⟨o2, ho2, ho2l, ho2v⟩ := rings_loop terms.rings phis ws hphis h (fun R hR ↦ by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hR
    have hlen := congrArg List.length (hT.ring r hr).e_hi
    have hmem : rg.getD r [] ∈ cl ++ rg := by
      have hr' : r < rg.length := hT.rings ▸ hr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
      exact List.mem_append_right _ (List.getElem_mem hr')
    rw [tableL_length, hi_length hT _ hmem] at hlen
    have : terms.rings.val[r].e_hi.val.length = 2 ^ (lv - 6) := by simpa [es] using hlen
    rw [this]
    exact hh) o1 ho1l
  refine ⟨o2, ?_, ho2l, fun x hx ↦ by rw [ho2v x hx, ho1v x hx]⟩
  unfold stack_open.basis.Terms.lift_block
  rust_run [VerifierProofs.Library.vec_len terms.patterns, ho1,
    VerifierProofs.Library.vec_len terms.rings, ho2]

end PcsProofs.Basis
