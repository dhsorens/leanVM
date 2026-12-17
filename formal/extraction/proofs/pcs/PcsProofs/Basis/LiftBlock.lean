import PcsProofs.Basis.LaneOps
import PcsProofs.Basis.BitFold
import PcsProofs.Basis.Bytes

/-!
# `Terms::lift_block`

One block of 64 positions of `lift`. To the block it adds, for each pattern, the pattern's
table scaled by the weight of its claims on the block (`patWeight`), and for each ring claim,
the row of the claim's 192 terms against the coordinates of its weight.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The constants -/

/-- `DEGREE_E` is 192. -/
theorem DEGREE_E_eq : ring_switch.DEGREE_E = 192#usize := by
  unfold ring_switch.DEGREE_E
  rfl

/-- `LOW_VARS` is 6. -/
theorem LOW_VARS_eq : stack_open.basis.LOW_VARS = 6#usize := by
  unfold stack_open.basis.LOW_VARS
  rfl

/-- `BLOCK` is 64. -/
theorem BLOCK_eq : stack_open.basis.BLOCK = ok 64#usize := by
  obtain ⟨z, hz, hzv⟩ := VerifierProofs.Library.usize_shl_one 6#usize (by scalar_tac)
  have : z = 64#usize := by scalar_tac
  unfold stack_open.basis.BLOCK
  rw [LOW_VARS_eq, hz, this]

/-- `LANES` is 8. -/
theorem LANES_eq : stack_open.basis.LANES = ok 8#usize := by
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.KeccakGkr.usize_div 64#usize 8#usize (by scalar_tac)
  have : q = 8#usize := by scalar_tac
  unfold stack_open.basis.LANES
  exact (Keccak256Proofs.bind_of_eq BLOCK_eq _).trans (hq.trans (congrArg ok this))

/-! ## Lists -/

/-- An entry of rows of eight, flattened. -/
theorem flatMap_getD {α : Type} (f : α → List E) (hf : ∀ a, (f a).length = 8) :
    ∀ (L : List α) (k j : ℕ) (a : α), L[k]? = some a → j < 8 →
      (L.flatMap f).getD (8 * k + j) 0 = (f a).getD j 0
  | [], k, j, a, h, _ => by simp at h
  | b :: L, 0, j, a, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
    rw [List.getElem?_append_left (by rw [hf]; exact hj)]
  | b :: L, k + 1, j, a, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    have := flatMap_getD f hf L k j a h hj
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_append_right (by rw [hf]; omega), hf,
      show 8 * (k + 1) + j - 8 = 8 * k + j by omega]
    exact this

/-- An entry of a pattern's table, from its lane. -/
theorem lanesE_getD (pi : Array stable_primitives.field.lanes.portable.F192x8 8#usize) (k j : ℕ)
    (L : stable_primitives.field.lanes.portable.F192x8) (hL : pi.val[k]? = some L) (hj : j < 8) :
    (lanesE pi).getD (8 * k + j) 0 = (es L.val).getD j 0 :=
  flatMap_getD (fun lane : stable_primitives.field.lanes.portable.F192x8 ↦ es lane.val)
    (fun lane ↦ by simp [es]) pi.val k j L hL hj

/-- An entry of two lists combined entry by entry. -/
theorem zipWith_getD (f : E → E → E) (A B : List E) (j : ℕ) (hA : j < A.length)
    (hB : j < B.length) : (List.zipWith f A B).getD j 0 = f (A.getD j 0) (B.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB]

/-- An entry of a Rust table, as an entry of its list. -/
theorem tableE_es (l : List F192) (i : ℕ) : (tableE l).getD i 0 = (es l).getD i 0 := by
  simp [tableE, Array.getD_eq_getD_getElem?]

/-- An entry of three runs of a Rust table. -/
theorem es_three_getD (A B C : List F192) (x : ℕ) :
    (es (A ++ B ++ C)).getD x 0 = if x < A.length then (es A).getD x 0
      else if x < A.length + B.length then (es B).getD (x - A.length) 0
      else (es C).getD (x - A.length - B.length) 0 := by
  have := getD_three (es A) (es B) (es C) x
  simpa [es] using this

/-- An entry of the head of a Rust table. -/
theorem es_take_getD (l : List F192) (n x : ℕ) (h : x < n) :
    (es (l.take n)).getD x 0 = (es l).getD x 0 := by
  simp [es, List.getD_eq_getElem?_getD, h]

/-- An entry of the tail of a Rust table. -/
theorem es_drop_getD (l : List F192) (n x : ℕ) :
    (es (l.drop n)).getD x 0 = (es l).getD (n + x) 0 := by
  simp [es, List.getD_eq_getElem?_getD]

/-! ## The weight of a pattern on a block -/

/-- A claim's weight on block `h`. -/
def gammaAt (lv : ℕ) (cl : List (List (E × E))) (c h : ℕ) : E :=
  (tableL (((cl.getD c []).take lv).drop 6)).getD h 0

/-- The weight on block `h` of the claims `cs`, each scaled by its entry of `a`. -/
def patWeight (lv : ℕ) (cl : List (List (E × E))) (a : List F192) (h : ℕ)
    (cs : List Std.Usize) : E :=
  (cs.map fun c ↦ (tableE a).getD c.val 0 * gammaAt lv cl c.val h).sum

/-- The factors of a claim on the blocks: one per bit from 6 up. -/
theorem hi_length {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (fs : List (E × E)) (hfs : fs ∈ cl ++ rg) :
    ((fs.take lv).drop 6).length = lv - 6 := by
  have := hT.full fs hfs
  simp only [List.length_drop, List.length_take]
  omega

/-- **`pattern_weight` is the weight of the pattern's claims on the block.** -/
theorem pattern_weight_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (p : Std.Usize) (P : stack_open.basis.Pattern)
    (hP : terms.patterns.val[p.val]? = some P) (a : Slice F192) (ha : a.length = nTerms cl rg)
    (h : Std.Usize) (hh : h.val < 2 ^ (lv - 6)) :
    ∃ g, stack_open.basis.Terms.pattern_weight terms p a h = ok g ∧
      toE g = patWeight lv cl a.val h.val P.claims.val := by
  have hPI := hT.patterns P (List.mem_of_getElem? hP)
  obtain ⟨P', hP', hP'v⟩ := VerifierProofs.Library.vec_index terms.patterns p
    (List.getElem?_eq_some_iff.mp hP).1
  obtain rfl : P' = P := Option.some.inj (hP'v.symm.trans hP)
  unfold stack_open.basis.Terms.pattern_weight
  rust_steps [Field.zero_eq, hP', vec_ref_into_iter P'.claims]
  unfold stack_open.basis.Terms.pattern_weight_loop
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter Std.Usize) xs ↦ it.val = xs)
    (fun xs (acc : F192) ↦ ∃ pre, pre ++ xs = P'.claims.val ∧
      toE acc = patWeight lv cl a.val h.val pre) _ ?_ ?_ P'.claims.val _ _ rfl ⟨[], rfl, rfl⟩
  · rintro it acc hit ⟨pre, hpre, hacc⟩
    refine ⟨acc, ?_, ?_⟩
    · unfold stack_open.basis.Terms.pattern_weight_loop.body
      rust_run [VerifierProofs.Library.iter_next_nil it hit]
    · rw [hacc, ← hpre, List.append_nil]
  · rintro it c xs acc hit ⟨pre, hpre, hacc⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it c xs hit
    have hcm : c ∈ P'.claims.val := by
      rw [← hpre]
      simp
    obtain ⟨hcn, -⟩ := hPI.low c hcm
    have hcl : c.val < terms.claims.val.length := by
      rw [hT.claims]
      exact hcn
    obtain ⟨claim, hclaim, hclaimv⟩ := VerifierProofs.Library.vec_index terms.claims c hcl
    have hce : terms.claims.val[c.val] = claim := by
      rw [List.getElem?_eq_getElem hcl] at hclaimv
      exact Option.some.inj hclaimv
    have hgam := hT.gamma c.val hcl
    have hsup := hT.support c.val hcl h.val
    rw [hce] at hgam hsup
    have hgD : (tableE claim.gamma.val).getD h.val 0 = gammaAt lv cl c.val h.val := by
      rw [tableE_es, hgam]
      rfl
    have hpre' : pre ++ [c] ++ xs = P'.claims.val := by
      rw [List.append_assoc]
      exact hpre
    have hsum : patWeight lv cl a.val h.val (pre ++ [c]) =
        patWeight lv cl a.val h.val pre + (tableE a.val).getD c.val 0 * gammaAt lv cl c.val h.val := by
      simp [patWeight, List.map_append, List.sum_append]
    by_cases hin : claim.range.start ≤ h ∧ h < claim.range.end
    · have hmem : cl.getD c.val [] ∈ cl ++ rg := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcn]
        exact List.mem_append_left _ (List.getElem_mem hcn)
      have hglen : claim.gamma.val.length = 2 ^ (lv - 6) := by
        have := congrArg List.length hgam
        rw [tableL_length, hi_length hT _ hmem] at this
        simpa [es] using this
      obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.slice_index a c (by
        rw [ha, nTerms]
        omega)
      obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.vec_index claim.gamma h (by
        show h.val < claim.gamma.val.length
        rw [hglen]
        exact hh)
      obtain ⟨f2, hf2, hf2v⟩ := Field.mul_spec f f1
      obtain ⟨g1, hg1, hg1v⟩ := Field.add_assign_spec acc f2
      refine ⟨it', g1, ?_, hit'v, pre ++ [c], hpre', ?_⟩
      · unfold stack_open.basis.Terms.pattern_weight_loop.body
        refine (Keccak256Proofs.bind_of_eq hit' _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hclaim _).trans ?_
        simp only [hin.1, hin.2, ↓reduceIte]
        rust_run [hf, hf1, hf2, hg1]
      · rw [hsum, hg1v, hacc, hf2v, ← hgD, Multilinear.tableE_getD _ _ _ hfv,
          Multilinear.tableE_getD _ _ _ hf1v]
    · refine ⟨it', acc, ?_, hit'v, pre ++ [c], hpre', ?_⟩
      · unfold stack_open.basis.Terms.pattern_weight_loop.body
        refine (Keccak256Proofs.bind_of_eq hit' _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hclaim _).trans ?_
        by_cases h1 : claim.range.start ≤ h
        · have h2 : ¬ h < claim.range.end := fun h2 ↦ hin ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
      · have hzero : gammaAt lv cl c.val h.val = 0 := by
          by_contra hne
          rw [← hgD] at hne
          obtain ⟨h1, h2⟩ := hsup hne
          exact hin ⟨h1, h2⟩
        rw [hsum, hzero, mul_zero, add_zero, hacc]

/-! ## The patterns -/

/-- **A pattern's table, scaled, added to a block**: `lift_block`'s loop over the pattern's
lanes. -/
theorem add_pattern_loop (v : alloc.vec.Vec stack_open.basis.Pattern) (p : Std.Usize)
    (P : stack_open.basis.Pattern) (hP : v.val[p.val]? = some P)
    (g8 : stable_primitives.field.lanes.portable.F192x8) (g : E)
    (hg : es g8.val = List.replicate 8 g) (out : Slice F192) (hout : out.length = 64) :
    ∃ out', stack_open.basis.Terms.lift_block_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        v out p g8 = ok out' ∧ out'.length = 64 ∧
      ∀ x, x < 64 → (tableE out'.val).getD x 0 =
        (tableE out.val).getD x 0 + (lanesE P.pi).getD x 0 * g := by
  unfold stack_open.basis.Terms.lift_block_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ 8#usize
    (fun k (o : Slice F192) ↦ o.length = 64 ∧ ∀ x, x < 64 → (tableE o.val).getD x 0 =
      if x < 8 * k then (tableE out.val).getD x 0 + (lanesE P.pi).getD x 0 * g
      else (tableE out.val).getD x 0) _ ?_ ?_ 0#usize out (by scalar_tac)
    ⟨hout, fun x hx ↦ by simp⟩
  · rintro i o hi ⟨hlen, hinv⟩
    refine ⟨o, ?_, hlen, fun x hx ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop0_loop0.body
      rust_run [Keccak256Proofs.range_next_ge i 8#usize hi.ge]
    · have hi8 : i.val = 8 := hi
      rw [hinv x hx, hi8, ite_eq_left_iff.mpr (fun h ↦ absurd hx (by omega))]
  · rintro k o hk ⟨hlen, hinv⟩
    obtain ⟨k', hk', hnext⟩ := Keccak256Proofs.range_next_lt k 8#usize hk
    have hk8 : k.val < 8 := hk
    have holen : o.val.length = 64 := hlen
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul 8#usize k (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add i 8#usize (by scalar_tac)
    have hiv' : i.val = 8 * k.val := hiv
    have hi1v' : i1.val = 8 * k.val + 8 := by
      rw [hi1v, hiv']
      rfl
    obtain ⟨s, hs, hsv⟩ := PcsProofs.Ntt.slice_range o i i1 (by omega) (by omega)
    obtain ⟨fx, hfx, hfxv⟩ := load_eq s (by
      show s.val.length = 8
      rw [hsv, List.length_take, List.length_drop]
      omega)
    obtain ⟨P', hP', hP'v⟩ := VerifierProofs.Library.vec_index v p
      (List.getElem?_eq_some_iff.mp hP).1
    obtain rfl : P' = P := Option.some.inj (hP'v.symm.trans hP)
    obtain ⟨L, hL, hLv⟩ := VerifierProofs.Layout.array_index P'.pi k (by
      rw [P'.pi.property]
      exact hk8)
    obtain ⟨fx2, hfx2, hfx2v⟩ := lane_mul L g8
    obtain ⟨lane, hlane, hlanev⟩ := Lanes.add_spec fx fx2
    obtain ⟨s1, back, hback, hs1v, hbl, hbackv⟩ :=
      PcsProofs.Ntt.slice_range_mut o i i1 (by omega) (by omega)
    obtain ⟨s2, hs2, hs2v⟩ := store_eq lane s1 (by
      show s1.val.length = 8
      rw [hs1v, List.length_take, List.length_drop]
      omega)
    have hlane8 : lane.val.length = 8 := lane.property
    refine ⟨k', back s2, hk', ?_, (hbl s2).trans hlen, fun x hx ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop0_loop0.body
      rust_run [hnext, hi, hi1, hs, hfx, hP', hL, hfx2, hlane, hi1, hback, hs2]
    · rw [tableE_es, hbackv s2 (by
        show s2.val.length = _
        rw [hs2v, hlane8]
        omega), es_three_getD, List.length_take, hs2v, hlane8, hk', hiv', hi1v']
      have hmin : min (8 * k.val) o.val.length = 8 * k.val := by omega
      rw [hmin]
      by_cases h1 : x < 8 * k.val
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), es_take_getD _ _ _ h1, ← tableE_es,
          hinv x hx, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (show x < 8 * (k.val + 1) by omega) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        by_cases h2 : x < 8 * k.val + 8
        · obtain ⟨j, hj⟩ : ∃ j, j = x - 8 * k.val := ⟨_, rfl⟩
          have hx' : x = 8 * k.val + j := by omega
          have hj8 : j < 8 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (show x < 8 * (k.val + 1) by omega) h), ← hj,
            hlanev, zipWith_getD _ _ _ _ (by simp [es, fx.property, hj8])
              (by simp [es, fx2.property, hj8]),
            hfx2v, zipWith_getD _ _ _ _ (by simp [es, L.property, hj8])
              (by simp [es, g8.property, hj8]),
            hg, hfxv, hsv, es_take_getD _ _ _ (by omega), es_drop_getD, hiv', ← hx', ← tableE_es,
            hinv x hx, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), hx',
            lanesE_getD P'.pi k.val j L hLv hj8]
          rw [show (List.replicate 8 g).getD j 0 = g by
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            simp [hj8]]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (show ¬ x < 8 * (k.val + 1) by omega)),
            es_drop_getD, show 8 * k.val + 8 + (x - 8 * k.val - 8) = x by omega, ← tableE_es,
            hinv x hx, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- What the patterns `ps` add to position `x` of block `h`. -/
def patSum (lv : ℕ) (cl : List (List (E × E))) (a : List F192) (h x : ℕ)
    (ps : List stack_open.basis.Pattern) : E :=
  (ps.map fun P ↦ patWeight lv cl a h P.claims.val * (lanesE P.pi).getD x 0).sum

/-- **`lift_block`'s loop over the patterns** adds each pattern's table, scaled by its weight on
the block. -/
theorem patterns_loop {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : Slice F192) (ha : a.length = nTerms cl rg) (h : Std.Usize)
    (hh : h.val < 2 ^ (lv - 6)) (out : Slice F192) (hout : out.length = 64) :
    ∃ out', stack_open.basis.Terms.lift_block_loop0
        { start := 0#usize, «end» := Slice.len terms.patterns } terms.lane_vars terms.claims
        terms.patterns terms.rings a h out = ok out' ∧ out'.length = 64 ∧
      ∀ x, x < 64 → (tableE out'.val).getD x 0 =
        (tableE out.val).getD x 0 + patSum lv cl a.val h.val x terms.patterns.val := by
  unfold stack_open.basis.Terms.lift_block_loop0
  refine VerifierProofs.Loops.range_loop _ (Slice.len terms.patterns)
    (fun i (o : Slice F192) ↦ o.length = 64 ∧ ∀ x, x < 64 → (tableE o.val).getD x 0 =
      (tableE out.val).getD x 0 + patSum lv cl a.val h.val x (terms.patterns.val.take i)) _ ?_ ?_
    0#usize out (by scalar_tac) ⟨hout, fun x hx ↦ by simp [patSum]⟩
  · rintro i o hi ⟨hlen, hinv⟩
    refine ⟨o, ?_, hlen, fun x hx ↦ ?_⟩
    · unfold stack_open.basis.Terms.lift_block_loop0.body
      rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
    · have hi' : i.val = terms.patterns.val.length := hi
      rw [hinv x hx, hi', List.take_length]
  · rintro p o hp ⟨hlen, hinv⟩
    obtain ⟨p', hp', hnext⟩ := Keccak256Proofs.range_next_lt p _ hp
    have hp'' : p.val < terms.patterns.val.length := hp
    have hP : terms.patterns.val[p.val]? = some terms.patterns.val[p.val] :=
      List.getElem?_eq_getElem hp''
    obtain ⟨P, hPe⟩ : ∃ P, P = terms.patterns.val[p.val] := ⟨_, rfl⟩
    rw [← hPe] at hP
    obtain ⟨g, hg, hgv⟩ := pattern_weight_eq hT p P hP a ha h hh
    have htake : terms.patterns.val.take (p.val + 1) = terms.patterns.val.take p.val ++ [P] := by
      rw [List.take_add_one, hP]
      rfl
    have hsum : ∀ x, patSum lv cl a.val h.val x (terms.patterns.val.take (p.val + 1)) =
        patSum lv cl a.val h.val x (terms.patterns.val.take p.val) +
          toE g * (lanesE P.pi).getD x 0 := by
      intro x
      rw [htake, hgv]
      simp [patSum, List.map_append, List.sum_append]
    by_cases hne : toE g ≠ 0
    · obtain ⟨g1, hg1, hg1v⟩ := Lanes.splat_spec g
      obtain ⟨o1, ho1, ho1l, ho1v⟩ := add_pattern_loop terms.patterns p P hP g1 (toE g) hg1v o hlen
      refine ⟨p', o1, hp', ?_, ho1l, fun x hx ↦ ?_⟩
      · unfold stack_open.basis.Terms.lift_block_loop0.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hg _).trans ?_
        refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero g) _).trans ?_
        rw [decide_eq_true hne]
        simp only [↓reduceIte]
        rust_run [hg1, LANES_eq, ho1]
      · rw [ho1v x hx, hinv x hx, hp', hsum, add_assoc, mul_comm]
    · refine ⟨p', o, hp', ?_, hlen, fun x hx ↦ ?_⟩
      · unfold stack_open.basis.Terms.lift_block_loop0.body
        refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hg _).trans ?_
        refine (Keccak256Proofs.bind_of_eq Field.zero_eq _).trans ?_
        refine (Keccak256Proofs.bind_of_eq (ne_zero g) _).trans ?_
        rw [decide_eq_false hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hinv x hx, hp', hsum, not_not.mp hne, zero_mul, add_zero]

end PcsProofs.Basis
