import VerifierProofs.KeccakGkr.Consts
import VerifierProofs.Hash
import VerifierProofs.KeccakGkr.TransposeLists

/-!
# The round's linear map, transposed

`along` and `linear_transpose` against the statement's `keccakAlong` and `keccakLinearTranspose`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

namespace Transpose

/-! ## The first loop: `g` -/

/-- One write of the first loop: `g[64 * lane + z] = w[64 * KECCAK_PI[lane] + (z + KECCAK_RHO[lane]) % 64]`. -/
theorem fill_body {T : Type} (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i) (w : Slice T) (hw : w.length = 1600)
    (lane z e : Std.Usize) (g : Array T 1600#usize) (hl : lane.val < 25) (he : e.val = 64)
    (hz : z.val < e.val) :
    ∃ (s : Std.Usize) (g' : Array T 1600#usize) (t : T), s.val = z.val + 1 ∧
      keccak.linear_transpose_loop0_loop0.body w lane { start := z, «end» := e } g =
        ok (.cont ({ start := s, «end» := e }, g')) ∧
      w.val[src (64 * lane.val + z.val)]? = some t ∧
      g'.val = g.val.set (64 * lane.val + z.val) t := by
  obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt z e hz
  have hsrc : src (64 * lane.val + z.val) =
      64 * keccakPi lane.val + (z.val + keccakRho.getD lane.val 0) % 64 := by
    rw [src, show (64 * lane.val + z.val) / 64 = lane.val by omega,
      show (64 * lane.val + z.val) % 64 = z.val by omega]
  have : keccak.linear_transpose_loop0_loop0.body w lane { start := z, «end» := e } g ⦃ r =>
      ∃ g' t, r = .cont ({ start := s, «end» := e }, g') ∧
      w.val[src (64 * lane.val + z.val)]? = some t ∧
      g'.val = g.val.set (64 * lane.val + z.val) t ⦄ := by
    unfold keccak.linear_transpose_loop0_loop0.body
    rw [Keccak256Proofs.Permutation.range_step z e s hz hs]
    simp only [Aeneas.Std.bind_ok, hpi]
    have hrho := Hash.Permutation.rho_at ⟨lane.val, hl⟩
    have hpii := hpiv lane.val hl
    have hlt : keccakPi lane.val < 25 := by unfold keccakPi; omega
    step as ⟨i, i_post, i_post1⟩
    have hiv : i.val = keccakPi lane.val := by rw [i_post1, ← getElem!_pos pi.val _ i_post, hpii]
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post, i2_post1⟩
    have hi2 : i2.val = keccakRho.getD lane.val 0 := by
      rw [i2_post1, ← getElem!_pos hash.KECCAK_RHO.val _ i2_post, hrho.1]
    have hrho2 : keccakRho.getD lane.val 0 < 64 := hrho.2
    step as ⟨i3, i3_post⟩
    have hi3 : i3.val = keccakRho.getD lane.val 0 := by
      rw [i3_post, ← hi2]
      scalar_tac
    step*
    refine ⟨a1, t, rfl, ?_, ?_⟩
    · rw [hsrc, t_post1, ← hiv, ← hi3, ← i1_post, ← i4_post, ← i5_post, ← i6_post]
      simp
    · rw [a1_post, Array.set_val_eq, i8_post, i7_post]
  obtain ⟨r, hr, g', t, rfl, ht, hg⟩ := WP.spec_imp_exists this
  exact ⟨s, g', t, hs, hr, ht, hg⟩

theorem fill_done {T : Type} (w : Slice T) (lane i e : Std.Usize) (g : Array T 1600#usize)
    (hi : e.val ≤ i.val) :
    keccak.linear_transpose_loop0_loop0.body w lane { start := i, «end» := e } g =
      ok (.done g) := by
  unfold keccak.linear_transpose_loop0_loop0.body
  rw [Keccak256Proofs.Permutation.range_stop _ _ hi]
  simp

/-- `g` holds, below position `n`, the weights rho and pi send there. -/
def Filled {T : Type} (w : Slice T) (n : ℕ) (g : Array T 1600#usize) : Prop :=
  ∀ i < n, g.val[i]? = w.val[src i]?

theorem Filled.set {T : Type} {w : Slice T} {p : ℕ} {g g' : Array T 1600#usize} {t : T}
    (h : Filled w p g) (hp : p < 1600) (ht : w.val[src p]? = some t)
    (hg : g'.val = g.val.set p t) : Filled w (p + 1) g' := by
  intro i hi
  rw [hg]
  by_cases hip : i = p
  · subst hip
    rw [List.getElem?_set_self (by scalar_tac), ht]
  · rw [List.getElem?_set_ne (by omega)]
    exact h i (by omega)

/-- A lane of the first loop: its `64` positions of `g`. -/
theorem fill_lane {T : Type} (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i) (w : Slice T) (hw : w.length = 1600)
    (lane : Std.Usize) (g : Array T 1600#usize) (hl : lane.val < 25)
    (h : Filled w (64 * lane.val) g) :
    ∃ g', keccak.linear_transpose_loop0_loop0 { start := 0#usize, «end» := 64#usize } w g lane =
        ok g' ∧ Filled w (64 * (lane.val + 1)) g' := by
  unfold keccak.linear_transpose_loop0_loop0
  refine Loops.range_loop _ 64#usize (fun z g ↦ Filled w (64 * lane.val + z) g)
    (fun g' ↦ Filled w (64 * (lane.val + 1)) g') ?_ ?_ 0#usize g (by simp) (by simpa using h)
  · intro z g hz hinv
    refine ⟨g, fill_done w lane z _ g (by omega), ?_⟩
    have : z.val = 64 := hz
    rw [this] at hinv
    exact hinv
  · intro z g hz hinv
    obtain ⟨s, g', t, hs, hbody, ht, hg⟩ := fill_body pi hpi hpiv w hw lane z 64#usize g hl rfl hz
    have hz' : z.val < 64 := hz
    exact ⟨s, g', hs, hbody, by rw [hs]; exact hinv.set (by omega) ht hg⟩

/-- The first loop: every position of `g`. -/
theorem fill_spec {T : Type} (w : Slice T) (hw : w.length = 1600) (g : Array T 1600#usize) :
    ∃ g', keccak.linear_transpose_loop0 { start := 0#usize, «end» := hash.STATE_LANES } w g =
        ok g' ∧ Filled w 1600 g' := by
  obtain ⟨pi, hpi, hpiv⟩ := Hash.Permutation.keccak_pi_spec
  rw [STATE_LANES_eq]
  unfold keccak.linear_transpose_loop0
  refine Loops.range_loop _ 25#usize (fun l g ↦ Filled w (64 * l) g) (Filled w 1600) ?_ ?_
    0#usize g (by simp) (fun i hi ↦ absurd hi (by simp))
  · intro l g hl hinv
    have : l.val = 25 := hl
    rw [this] at hinv
    refine ⟨g, ?_, hinv⟩
    show keccak.linear_transpose_loop0.body w { start := l, «end» := 25#usize } g = _
    unfold keccak.linear_transpose_loop0.body
    rw [Keccak256Proofs.Permutation.range_stop _ _ (by omega)]
    simp
  · intro l g hl hinv
    have hl' : l.val < 25 := hl
    obtain ⟨s, hs, -⟩ := Keccak256Proofs.range_next_lt l 25#usize hl
    obtain ⟨g', hg', hfill⟩ := fill_lane pi hpi hpiv w hw l g hl' hinv
    refine ⟨s, g', hs, ?_, by rw [hs]; exact hfill⟩
    show keccak.linear_transpose_loop0.body w { start := l, «end» := 25#usize } g = _
    unfold keccak.linear_transpose_loop0.body
    rw [Keccak256Proofs.Permutation.range_step l _ s hl hs]
    simp only [Aeneas.Std.bind_ok]
    exact (bind_of_eq hg' _).trans rfl

/-! ## The second loop: the columns -/

/-- The scalar position `i` of `g` holds. -/
def entry (g : Array field.E 1600#usize) (i : ℕ) : E := (g.val.map toE).getD i 0

/-- With the positions `rest` of `g` still to add, each column holds the sum of those before. -/
def ColInv (g : Array field.E 1600#usize) (rest : List (field.E × ℕ))
    (cols : Array field.E 320#usize) : Prop :=
  ∃ j, rest = g.val.zipIdx.drop j ∧ j ≤ 1600 ∧
    ∀ c < 320, ∃ e, cols.val[c]? = some e ∧ toE e = colSum (entry g) c j

theorem add_assign_triple (a b : field.E) :
    field.E.Insts.CoreOpsArithAddAssignE.add_assign a b ⦃ c => toE c = toE a + toE b ⦄ := by
  obtain ⟨c, hc, hv⟩ := E.add_assign_spec a b
  rw [hc]
  exact (WP.spec_ok _).2 hv

theorem add_triple (a b : field.E) :
    field.E.Insts.CoreOpsArithAddEE.add a b ⦃ c => toE c = toE a + toE b ⦄ := by
  obtain ⟨c, hc, hv⟩ := E.add_spec a b
  rw [hc]
  exact (WP.spec_ok _).2 hv

/-- One turn of the second loop: `columns[64 * (j / 64 % 5) + j % 64] += g[j]`. -/
theorem columns_body (g : Array field.E 1600#usize)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter field.E))
    (x : field.E × ℕ) (xs : List (field.E × ℕ)) (cols : Array field.E 320#usize)
    (hrep : Library.enumRep it (x :: xs)) (hinv : ColInv g (x :: xs) cols) :
    ∃ it' cols', keccak.linear_transpose_loop1.body field.E.Insts.CoreOpsArithAddAssignE it cols =
        ok (.cont (it', cols')) ∧ Library.enumRep it' xs ∧ ColInv g xs cols' := by
  obtain ⟨⟨jU, weight⟩, it', hnext, ⟨hweight, hjU⟩, hrep'⟩ := Library.enumRep_cons it x xs hrep
  obtain ⟨j, hdrop, hj, hcols⟩ := hinv
  have hglen : g.val.length = 1600 := by scalar_tac
  have hclen : cols.val.length = 320 := by scalar_tac
  have hlen : g.val.zipIdx.length = 1600 := by rw [List.length_zipIdx, hglen]
  have hj' : j < 1600 := by
    by_contra hge
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    cases hdrop
  rw [List.drop_eq_getElem_cons (by omega), List.cons.injEq] at hdrop
  obtain ⟨hx, hxs⟩ := hdrop
  have hx1 : toE weight = entry g j := by
    simp only at hweight hjU
    rw [hweight, hx, List.getElem_zipIdx, entry, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have hx2 : jU.val = j := by
    simp only at hjU
    rw [hjU, hx]
    simp
  have hadd := add_assign_triple
  have hnext' : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT field.E) it =
        ok (some (jU, weight), it') := hnext
  have : keccak.linear_transpose_loop1.body field.E.Insts.CoreOpsArithAddAssignE it cols ⦃ r =>
      ∃ cols' t t1, r = .cont (it', cols') ∧ cols.val[64 * (j / 64 % 5) + j % 64]? = some t ∧
        toE t1 = toE t + toE weight ∧ cols'.val = cols.val.set (64 * (j / 64 % 5) + j % 64) t1 ⦄ := by
    unfold keccak.linear_transpose_loop1.body
    rw [hnext']
    simp only [Aeneas.Std.bind_ok]
    step*
    have hi4 : i4.val = 64 * (j / 64 % 5) + j % 64 := by omega
    refine ⟨_, t, t1, rfl, ?_, t1_post, ?_⟩
    · rw [t_post1, ← hi4]
      exact List.getElem?_eq_getElem _
    · rw [index_mut_back_post, Array.set_val_eq, hi4]
  obtain ⟨r, hr, cols', t, t1, rfl, ht, ht1, hcols'⟩ := WP.spec_imp_exists this
  refine ⟨it', cols', hr, hrep', j + 1, hxs, by omega, fun c hc ↦ ?_⟩
  rw [hcols', colSum]
  by_cases hcj : 64 * (j / 64 % 5) + j % 64 = c
  · subst hcj
    obtain ⟨e, he, hev⟩ := hcols _ hc
    rw [ht, Option.some.injEq] at he
    subst he
    refine ⟨t1, List.getElem?_set_self (by omega), ?_⟩
    rw [ite_eq_left rfl, ht1, hev, hx1]
  · rw [List.getElem?_set_ne hcj, ite_eq_right hcj]
    exact hcols c hc

theorem entry_eq (g : Array field.E 1600#usize) (i : ℕ) (h : i < g.val.length) :
    entry g i = toE g.val[i] := by
  rw [entry, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

/-- The second loop: each column's sum over the state. -/
theorem columns_spec (g : Array field.E 1600#usize) (s : Slice field.E) (hs : s.val = g.val)
    (zero : field.E) (hzero : toE zero = 0) (cols : Array field.E 320#usize)
    (hcols : cols.val = List.replicate 320 zero) :
    ∃ cols', keccak.linear_transpose_loop1 field.E.Insts.CoreOpsArithAddAssignE
        { iter := s, count := 0#usize } cols = ok cols' ∧
      ∀ c < 320, ∃ e, cols'.val[c]? = some e ∧ toE e = colSum (entry g) c 1600 := by
  have hglen : g.val.length = 1600 := by scalar_tac
  unfold keccak.linear_transpose_loop1
  refine Loops.list_loop _ Library.enumRep (ColInv g)
    (fun cols' : Array field.E 320#usize ↦ ∀ c < 320, ∃ e, cols'.val[c]? = some e ∧ toE e = colSum (entry g) c 1600) ?_ ?_
    g.val.zipIdx { iter := s, count := 0#usize } cols ?_ ?_
  · rintro it acc hrep ⟨j, hdrop, hj, hinv⟩
    have hj' : j = 1600 := by
      have := List.drop_eq_nil_iff.1 hdrop.symm
      rw [List.length_zipIdx] at this
      omega
    subst hj'
    refine ⟨acc, ?_, hinv⟩
    show keccak.linear_transpose_loop1.body field.E.Insts.CoreOpsArithAddAssignE it acc = _
    unfold keccak.linear_transpose_loop1.body
    exact (bind_of_eq (Library.enumRep_nil it hrep) _).trans rfl
  · intro it x xs acc hrep hinv
    exact columns_body g it x xs acc hrep hinv
  · refine ⟨?_, ?_⟩
    · show s.val.zipIdx (0#usize).val = g.val.zipIdx
      rw [hs]
      rfl
    · show (0#usize).val + s.val.length ≤ Usize.max
      rw [hs, hglen]
      scalar_tac
  · refine ⟨0, rfl, by omega, fun c hc ↦ ⟨zero, ?_, by rw [hzero]; rfl⟩⟩
    rw [hcols, List.getElem?_replicate, ite_eq_left hc]

/-! ## The result -/

/-- The closure of the result: position `j`'s weight and the two columns theta reads. -/
theorem closure_spec (g : Array field.E 1600#usize) (cols : Array field.E 320#usize) (C : ℕ → E)
    (hcols : ∀ c < 320, ∃ e, cols.val[c]? = some e ∧ toE e = C c) (j : Std.Usize)
    (hj : j.val < 1600) :
    ∃ y, keccak.linear_transpose.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
        field.E.Insts.CoreMarkerCopy field.E.Insts.CoreDefaultDefault
        field.E.Insts.CoreOpsArithAddEE field.E.Insts.CoreOpsArithAddAssignE (g, cols) j =
          ok (y, (g, cols)) ∧
      toE y = entry g j.val + C (64 * ((j.val / 64 % 5 + 1) % 5) + j.val % 64) +
        C (64 * ((j.val / 64 % 5 + 4) % 5) + (j.val % 64 + 1) % 64) := by
  have hadd := add_triple
  have hcol : ∀ (i : Std.Usize) (h : i.val < cols.val.length), i.val < 320 →
      toE cols.val[i.val] = C i.val := by
    intro i h hi
    obtain ⟨e, he, hev⟩ := hcols i.val hi
    rw [List.getElem?_eq_getElem h, Option.some.injEq] at he
    rw [he, hev]
  have : keccak.linear_transpose.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
      field.E.Insts.CoreMarkerCopy field.E.Insts.CoreDefaultDefault
      field.E.Insts.CoreOpsArithAddEE field.E.Insts.CoreOpsArithAddAssignE (g, cols) j ⦃ r =>
      r.2 = (g, cols) ∧
      toE r.1 = entry g j.val + C (64 * ((j.val / 64 % 5 + 1) % 5) + j.val % 64) +
        C (64 * ((j.val / 64 % 5 + 4) % 5) + (j.val % 64 + 1) % 64) ⦄ := by
    unfold keccak.linear_transpose.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
    step*
    have h4 : i4.val = 64 * ((j.val / 64 % 5 + 1) % 5) + j.val % 64 := by omega
    have h10 : i10.val = 64 * ((j.val / 64 % 5 + 4) % 5) + (j.val % 64 + 1) % 64 := by omega
    refine ⟨rfl, ?_⟩
    rw [t4_post, t2_post, t_post1, t1_post1, t3_post1, hcol i4 _ (by omega),
      hcol i10 _ (by omega), entry_eq, h4, h10]
  obtain ⟨⟨y, c⟩, hr, rfl, hy⟩ := WP.spec_imp_exists this
  exact ⟨y, hr, hy⟩

end Transpose

/-- **`along`**: the statement's `keccakAlong`, where the Rust's sums fit a `usize`. -/
theorem along_spec (j k : Std.Usize) (hj : j.val < 2 ^ 16) (hk : k.val < 2 ^ 16) :
    ∃ r, keccak.along j k = ok r ∧ r.val = keccakAlong j.val k.val := by
  have : keccak.along j k ⦃ r => r.val = keccakAlong j.val k.val ⦄ := by
    unfold keccak.along keccakAlong
    step*
  exact WP.spec_imp_exists this

/-- **`linear_transpose`**, on scalars: the statement's `keccakLinearTranspose`. The Rust
asserts a weight per bit position. -/
theorem linear_transpose_spec (w : Slice field.E) (hw : w.length = keccakBits) :
    ∃ v : alloc.vec.Vec field.E,
      keccak.linear_transpose field.E.Insts.CoreMarkerCopy field.E.Insts.CoreDefaultDefault
        field.E.Insts.CoreOpsArithAddEE field.E.Insts.CoreOpsArithAddAssignE w = ok v ∧
      v.length = keccakBits ∧ toEs v = keccakLinearTranspose (w.val.map toE) := by
  have hw' : w.length = 1600 := hw
  obtain ⟨zero, hzero, hzerov⟩ := E.default_spec
  obtain ⟨g0, hg0, -⟩ := Keccak256Proofs.array_repeat 1600#usize field.E.Insts.CoreCloneClone
    E.clone_spec zero
  obtain ⟨g, hg, hfill⟩ := Transpose.fill_spec w hw' g0
  obtain ⟨cols0, hcols0, hcols0v⟩ := Keccak256Proofs.array_repeat 320#usize
    field.E.Insts.CoreCloneClone E.clone_spec zero
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice g
  obtain ⟨cols, hcols, hcolsv⟩ := Transpose.columns_spec g s hsv zero hzerov cols0 hcols0v
  have hglen : g.val.length = 1600 := by scalar_tac
  have hentry : ∀ i < 1600, Transpose.entry g i = (w.val.map toE).getD (Transpose.src i) 0 := by
    intro i hi
    rw [Transpose.entry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map, hfill i hi]
  obtain ⟨r, hr, hall⟩ := Library.collect_map
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
    (keccak.linear_transpose.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      field.E.Insts.CoreMarkerCopy field.E.Insts.CoreDefaultDefault
      field.E.Insts.CoreOpsArithAddEE field.E.Insts.CoreOpsArithAddAssignE) (g, cols)
    Library.rangeRep (fun a x ↦ x.val = a) (fun it h ↦ ⟨it, Library.rangeRep_nil it h⟩)
    Library.rangeRep_cons
    (fun a y ↦ toE y = (w.val.map toE).getD (Transpose.src a) 0 +
      Transpose.colSum (fun i ↦ (w.val.map toE).getD (Transpose.src i) 0)
        (64 * ((a / 64 % 5 + 1) % 5) + a % 64) 1600 +
      Transpose.colSum (fun i ↦ (w.val.map toE).getD (Transpose.src i) 0)
        (64 * ((a / 64 % 5 + 4) % 5) + (a % 64 + 1) % 64) 1600)
    (List.range' 0 1600) { start := 0#usize, «end» := 1600#usize } (by simp [Library.rangeRep])
    (fun a ha x hx ↦ by
      have ha' : a < 1600 := by simpa using ha
      subst hx
      obtain ⟨y, hy, hyv⟩ := Transpose.closure_spec g cols
        (Transpose.colSum (fun i ↦ (w.val.map toE).getD (Transpose.src i) 0) · 1600)
        (fun c hc ↦ by
          obtain ⟨e, he, hev⟩ := hcolsv c hc
          exact ⟨e, he, hev.trans (Transpose.colSum_congr _ _ _ _ hentry)⟩) x ha'
      exact ⟨y, hy, by rw [hyv, hentry _ ha']⟩)
    (by simp only [List.length_range']; scalar_tac)
  have hlen : w.len = 1600#usize := by
    rw [UScalar.eq_equiv]
    simpa using hw'
  have hmap : core.iter.traits.iterator.Iterator.map.default
      (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
      (keccak.linear_transpose.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
        field.E.Insts.CoreMarkerCopy field.E.Insts.CoreDefaultDefault
        field.E.Insts.CoreOpsArithAddEE field.E.Insts.CoreOpsArithAddAssignE)
      ({ start := 0#usize, «end» := 1600#usize } : core.ops.range.Range Std.Usize) (g, cols) =
        ok { iter := { start := 0#usize, «end» := 1600#usize }, f := (g, cols) } := rfl
  refine ⟨r, ?_, ?_, ?_⟩
  · unfold keccak.linear_transpose
    exact (bind_of_eq (Library.slice_len w) _).trans ((bind_of_eq BITS_eq _).trans
      ((bind_of_eq (v := ()) (by simp [massert, hlen]) _).trans ((bind_of_eq hzero _).trans
      ((bind_of_eq hg0 _).trans ((bind_of_eq hg _).trans ((bind_of_eq hcols0 _).trans
      ((bind_of_eq hs _).trans ((bind_of_eq (Library.slice_iter s) _).trans
      ((bind_of_eq (v := ({ iter := s, count := 0#usize } :
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter field.E))) rfl _).trans
      ((bind_of_eq hcols _).trans ((bind_of_eq hmap _).trans hr)))))))))))
  · have := hall.length_eq
    simp only [List.length_range'] at this
    exact this.symm
  · show r.val.map toE = _
    rw [Library.forall₂_map _ _ _ _ hall, Transpose.keccakLinearTranspose_eq,
      List.range_eq_range']

end VerifierProofs.KeccakGkr
