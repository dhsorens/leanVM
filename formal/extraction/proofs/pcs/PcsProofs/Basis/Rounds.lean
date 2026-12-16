import PcsProofs.Basis.Inv
import PcsProofs.Basis.Project
import PcsProofs.Basis.Lift
import PcsProofs.Basis.FoldLoop
import PcsProofs.Basis.Finish
import PcsProofs.WhirLanes.Row

/-!
# Level 0's rounds: the Rust

`LaneRounds`'s `message` against the invariant (`LaneInv`): a row of `A` against a row of the
projections is `dot` of the two rows `row` returns, zero where the projections have no row.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`n_terms` is the number of terms.** -/
theorem n_terms_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (hfits : nTerms cl rg ≤ Usize.max) :
    ∃ nt, stack_open.basis.Terms.n_terms terms = ok nt ∧ nt.val = nTerms cl rg := by
  have hc : (Slice.len terms.claims).val = cl.length := hT.claims
  have hr : (Slice.len terms.rings).val = rg.length := hT.rings
  unfold nTerms at hfits ⊢
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 192#usize (Slice.len terms.rings)
    (by rw [hr]; show 192 * rg.length ≤ _; omega)
  obtain ⟨nt, hnt, hntv⟩ := VerifierProofs.Multilinear.usize_add (Slice.len terms.claims) i2 (by
    rw [hc, hi2v, hr]
    exact hfits)
  refine ⟨nt, ?_, by rw [hntv, hc, hi2v, hr]; rfl⟩
  unfold stack_open.basis.Terms.n_terms
  rw [DEGREE_E_eq]
  rust_run [VerifierProofs.Library.vec_len terms.claims, VerifierProofs.Library.vec_len terms.rings,
    hi2, hnt]

/-- The statement's `dot` of two lists of one length, as a sum. -/
theorem dot_eq_sum (a b : List E) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    LeanVM.Protocol.Verifier.dot a b = ∑ t ∈ Finset.range n, a.getD t 0 * b.getD t 0 := by
  have hz : (List.zipWith (· * ·) a b).length = n := by simp [ha, hb]
  show sumE (List.zipWith (· * ·) a b) = _
  rw [Multilinear.sumE_eq_sum, hz]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < n := Finset.mem_range.1 ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (ha ▸ ht'), List.getElem?_eq_getElem (hb ▸ ht')]
  rfl

/-- `dot` with nothing on the right is zero. -/
theorem dot_nil (a b : Slice F192) (hb : b.val = []) :
    stable_primitives.field.dot a b = ok ⟨0#u64, 0#u64, 0#u64⟩ := by
  unfold stable_primitives.field.dot
  rw [Field.is_empty_eq, Aeneas.Std.bind_ok]
  by_cases ha : a.val = []
  · rw [ite_eq_left (by simpa using ha)]
    exact Field.zero_eq
  · rw [ite_eq_right (by simpa using ha), Field.is_empty_eq, Aeneas.Std.bind_ok,
      ite_eq_left (by simpa using hb)]
    exact Field.zero_eq

/-- An entry of a row of a table. -/
theorem row_getD (a : List F192) (nt i t : ℕ) (ht : t < nt) :
    (es ((a.drop (i * nt)).take nt)).getD t 0 = (tableE a).getD (i * nt + t) 0 := by
  simp only [es, tableE, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, List.getElem?_map, List.getElem?_take, ht, ↓reduceIte,
    List.getElem?_drop]

/-- **Row `i` of `A` against row `k` of the projections**, as `dot` of the rows `row` returns:
zero where the projections have no row `k`. -/
theorem row_dot (a p : alloc.vec.Vec F192) (nt i k : Std.Usize) (hnt : 0 < nt.val)
    (ha : (i.val + 1) * nt.val ≤ a.val.length) (hp : ∃ np, p.val.length = np * nt.val)
    (hk : (k.val + 1) * nt.val ≤ Usize.max) :
    ∃ ra rp c, whir_lanes.row (a : Slice F192) nt i = ok ra ∧
      whir_lanes.row (p : Slice F192) nt k = ok rp ∧
      stable_primitives.field.dot ra rp = ok c ∧ toE c = rowDot a.val p.val nt.val i.val k.val := by
  have hamax := a.property
  have hle : i.val + 1 ≤ (i.val + 1) * nt.val := Nat.le_mul_of_pos_right _ hnt
  have hle' : k.val + 1 ≤ (k.val + 1) * nt.val := Nat.le_mul_of_pos_right _ hnt
  obtain ⟨ra, hra, hrav⟩ := WhirLanes.row_eq (a : Slice F192) nt i (by scalar_tac) (by scalar_tac)
  obtain ⟨rp, hrp, hrpv⟩ := WhirLanes.row_eq (p : Slice F192) nt k (by scalar_tac) hk
  rw [ite_eq_left ha] at hrav
  have hral : ra.val.length = nt.val := by
    rw [hrav, List.length_take, List.length_drop]
    have : i.val * nt.val + nt.val ≤ a.val.length := by
      rw [Nat.add_mul, Nat.one_mul] at ha
      exact ha
    omega
  have hA : ∀ t, t < nt.val → (es ra.val).getD t 0 = (tableE a.val).getD (i.val * nt.val + t) 0 :=
    fun t ht ↦ by rw [hrav, row_getD _ _ _ _ ht]
  by_cases hin : (k.val + 1) * nt.val ≤ (p : Slice F192).length
  · rw [ite_eq_left hin] at hrpv
    have hrpl : rp.val.length = nt.val := by
      rw [hrpv, List.length_take, List.length_drop]
      have : k.val * nt.val + nt.val ≤ p.val.length := by
        rw [Nat.add_mul, Nat.one_mul] at hin
        exact hin
      omega
    obtain ⟨c, hc, hcv⟩ := Field.dot_spec ra rp (by
      show ra.val.length = rp.val.length
      rw [hral, hrpl])
    refine ⟨ra, rp, c, hra, hrp, hc, ?_⟩
    rw [hcv, dot_eq_sum _ _ nt.val (by simp [es, hral]) (by simp [es, hrpl]), rowDot]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hA t (Finset.mem_range.1 ht), hrpv, row_getD _ _ _ _ (Finset.mem_range.1 ht)]
  · rw [ite_eq_right hin] at hrpv
    refine ⟨ra, rp, _, hra, hrp, dot_nil ra rp hrpv, ?_⟩
    obtain ⟨np, hnp⟩ := hp
    have hknp : np ≤ k.val := by
      by_contra hlt
      exact hin (by
        show (k.val + 1) * nt.val ≤ p.val.length
        rw [hnp]
        exact Nat.mul_le_mul_right _ (by omega))
    rw [rowDot]
    refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
    rw [Multilinear.tableE_getD_none p.val _ (by
      rw [hnp]
      have := Nat.mul_le_mul_right nt.val hknp
      omega), mul_zero]

/-- **`message`'s loop**: over the pairs of lanes, the even rows' product, and the four
products of the pair's rows. -/
theorem message_loop (a p : alloc.vec.Vec F192) (nt e : Std.Usize) (hnt : 0 < nt.val)
    (ha : 2 * e.val * nt.val ≤ a.val.length) (hp : ∃ np, p.val.length = np * nt.val) :
    ∃ z f, whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message_loop
        { start := 0#usize, «end» := e } a p nt ⟨0#u64, 0#u64, 0#u64⟩ ⟨0#u64, 0#u64, 0#u64⟩ =
          ok (z, f) ∧
      toE z = ∑ m ∈ Finset.range e.val, rowDot a.val p.val nt.val (2 * m) (2 * m) ∧
      toE f = ∑ m ∈ Finset.range e.val,
        (rowDot a.val p.val nt.val (2 * m) (2 * m) +
          rowDot a.val p.val nt.val (2 * m) (2 * m + 1) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m + 1)) := by
  have hamax := a.property
  unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message_loop
  suffices hs : ∃ r : F192 × F192, loop (fun x ↦ match x with
        | (iter1, zero1, infinity1) =>
          whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message_loop.body a p nt iter1 zero1
            infinity1)
        ({ start := 0#usize, «end» := e }, (⟨0#u64, 0#u64, 0#u64⟩ : F192),
          (⟨0#u64, 0#u64, 0#u64⟩ : F192)) = ok r ∧
      (toE r.1 = ∑ m ∈ Finset.range e.val, rowDot a.val p.val nt.val (2 * m) (2 * m) ∧
      toE r.2 = ∑ m ∈ Finset.range e.val,
        (rowDot a.val p.val nt.val (2 * m) (2 * m) +
          rowDot a.val p.val nt.val (2 * m) (2 * m + 1) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m + 1))) by
    obtain ⟨⟨z, f⟩, hrun, hz, hf⟩ := hs
    exact ⟨z, f, hrun, hz, hf⟩
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (acc : F192 × F192) ↦
      toE acc.1 = ∑ m ∈ Finset.range i, rowDot a.val p.val nt.val (2 * m) (2 * m) ∧
      toE acc.2 = ∑ m ∈ Finset.range i,
        (rowDot a.val p.val nt.val (2 * m) (2 * m) +
          rowDot a.val p.val nt.val (2 * m) (2 * m + 1) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m) +
          rowDot a.val p.val nt.val (2 * m + 1) (2 * m + 1))) _ ?_ ?_
    0#usize (⟨0#u64, 0#u64, 0#u64⟩, ⟨0#u64, 0#u64, 0#u64⟩) (by scalar_tac)
    ⟨by simp; rfl, by simp; rfl⟩
  · rintro i ⟨z, f⟩ hi hinv
    refine ⟨(z, f), ?_, by rw [← hi]; exact hinv⟩
    unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message_loop.body
    rust_run [Keccak256Proofs.range_next_ge i e hi.ge]
  · rintro m ⟨z, f⟩ hm ⟨hz, hf⟩
    obtain ⟨m', hm', hnext⟩ := Keccak256Proofs.range_next_lt m e hm
    have hrows : (2 * m.val + 1 + 1) * nt.val ≤ a.val.length :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) ha
    have hone : 2 * m.val + 1 + 1 ≤ (2 * m.val + 1 + 1) * nt.val := Nat.le_mul_of_pos_right _ hnt
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Multilinear.usize_mul 2#usize m (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add i 1#usize (by scalar_tac)
    have hiv' : i.val = 2 * m.val := hiv
    have hi1v' : i1.val = 2 * m.val + 1 := by rw [hi1v, hiv']; rfl
    have h0 : (i.val + 1) * nt.val ≤ a.val.length :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hrows
    have h1 : (i1.val + 1) * nt.val ≤ a.val.length := by rw [hi1v']; exact hrows
    obtain ⟨a0, p0, c00, ha0, hp0, hc00, hc00v⟩ := row_dot a p nt i i hnt h0 hp (by omega)
    obtain ⟨a0', p1, c01, ha0', hp1, hc01, hc01v⟩ := row_dot a p nt i i1 hnt h0 hp (by omega)
    obtain ⟨a1, p0', c10, ha1, hp0', hc10, hc10v⟩ := row_dot a p nt i1 i hnt h1 hp (by omega)
    obtain ⟨a1', p1', c11, ha1', hp1', hc11, hc11v⟩ := row_dot a p nt i1 i1 hnt h1 hp (by omega)
    obtain rfl : a0' = a0 := RustM.ok_injective (ha0'.symm.trans ha0)
    obtain rfl : p0' = p0 := RustM.ok_injective (hp0'.symm.trans hp0)
    obtain rfl : a1' = a1 := RustM.ok_injective (ha1'.symm.trans ha1)
    obtain rfl : p1' = p1 := RustM.ok_injective (hp1'.symm.trans hp1)
    obtain ⟨z1, hz1, hz1v⟩ := Field.add_assign_spec z c00
    obtain ⟨f2, hf2, hf2v⟩ := Field.add_spec c00 c01
    obtain ⟨f4, hf4, hf4v⟩ := Field.add_spec f2 c10
    obtain ⟨f6, hf6, hf6v⟩ := Field.add_spec f4 c11
    obtain ⟨f', hf', hf'v⟩ := Field.add_assign_spec f f6
    refine ⟨m', (z1, f'), hm', ?_, ?_, ?_⟩
    · unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message_loop.body
      rust_run [hnext, VerifierProofs.Library.vec_deref p, hi, hp0, hi1, hp1,
        VerifierProofs.Library.vec_deref a, ha0, hi1, ha1, hc00, hz1, hc01, hf2, hc10, hf4, hc11,
        hf6, hf']
    · show toE z1 = _
      rw [hm', Finset.sum_range_succ, hz1v, hz, hc00v, hiv']
    · show toE f' = _
      rw [hm', Finset.sum_range_succ, hf'v, hf, hf6v, hf4v, hf2v, hc00v, hc01v, hc10v, hc11v,
        hiv', hi1v']

variable {lv : ℕ} {cl rg : List (List (E × E))} {j : ℕ} {l : whir_lanes.LaneRounds}
  {st : Array E × Array E}

/-- **`message` is the round polynomial's constant and leading coefficients**, and leaves the
rounds as they are. -/
theorem message_inv (h : LaneInv lv cl rg j l st) (hj : j < 6) :
    ∃ m, laneRounds.message l = ok (m, l) ∧ (es m.val).getD 0 0 = (prodRound st).getD 0 0 ∧
      (es m.val).getD 1 0 = (prodRound st).getD 2 0 := by
  have hfits := h.fits
  have hpos := h.pos
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq h.terms (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize nt (by scalar_tac)
  have hi1v' : i1.val = 2 * nTerms cl rg := by rw [hi1v, hntv]; rfl
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len l.a) i1 (by omega)
  have h6 : 2 ^ (6 - j) = 2 ^ (5 - j) * 2 := by
    rw [show 6 - j = (5 - j) + 1 by omega, pow_succ]
  have hi2v' : i2.val = 2 ^ (5 - j) := by
    rw [hi2v, hi1v']
    show l.a.val.length / _ = _
    rw [h.a_len, h6, Nat.mul_assoc]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨z, f, hloop, hz, hf⟩ := message_loop l.a l.p nt i2 (by omega) (by
    rw [hi2v', hntv, h.a_len, h6]
    exact le_of_eq (by ring)) (by rw [hntv]; exact let ⟨np, _, hnp⟩ := h.p_len; ⟨np, hnp⟩)
  refine ⟨Array.make 2#usize [z, f], ?_, ?_, ?_⟩
  · show whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message l = _
    unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.message
    rust_run [hnt, Field.zero_eq, VerifierProofs.Library.vec_len l.a, hi1, hi2, hloop]
  · show toE z = _
    rw [hz, h.round_zero hj, hi2v', hntv]
  · show toE f = _
    rw [hf, h.round_two hj, hi2v', hntv]

/-! ## `new` -/

/-- An entry of the stack's table: the word of its lane and position. -/
theorem stackTable_getD (lv : ℕ) (stack : List F64) (i x : ℕ) (hi : i < 64) (hx : x < 2 ^ lv) :
    (stackTableA (lv + 6) (stackOf (lv + 6) stack)).getD (x * 64 + i) 0 =
      ofK ((tableK stack).getD (i * 2 ^ lv + x) 0) := by
  have hlt : x * 64 + i < 2 ^ (lv + 6) := by
    rw [pow_add]
    have : (x + 1) * 64 ≤ 2 ^ lv * 2 ^ 6 := Nat.mul_le_mul_right _ hx
    omega
  have hpos : x + 2 ^ lv * i < 2 ^ (lv + 6) := by
    rw [pow_add]
    have : 2 ^ lv * (i + 1) ≤ 2 ^ lv * 2 ^ 6 := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hdiv : (x * 64 + i) / 2 ^ 6 = x := by
    rw [show (2 : ℕ) ^ 6 = 64 by norm_num]
    omega
  have hmod : (x * 64 + i) % 2 ^ 6 = i := by
    rw [show (2 : ℕ) ^ 6 = 64 by norm_num]
    omega
  simp only [stackTableA, stackOf, padK, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some, hdiv, hmod, Nat.add_sub_cancel, hpos]
  rw [Nat.mul_comm (2 ^ lv) i, Nat.add_comm]

/-- **`new` starts the rounds**: on terms and a table `a` that stand for the weight table `W`,
and a stack of whole lanes, the rounds of `W` and the stack's table. -/
theorem new_inv (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24) (hpos : 0 < nTerms cl rg)
    (hfits : 64 * nTerms cl rg ≤ Usize.max) (a : alloc.vec.Vec F192)
    (ha : a.val.length = 64 * nTerms cl rg) (W : Array E) (hWs : W.size = 2 ^ lv * 64)
    (hW : ∀ i x, i < 64 → x < 2 ^ lv → W.getD (x * 64 + i) 0 =
      ∑ t ∈ Finset.range (nTerms cl rg),
        (tableE a.val).getD (i * nTerms cl rg + t) 0 * termAt lv cl rg t x)
    (stack : alloc.vec.Vec F64) (lanes : ℕ) (hl1 : 1 ≤ lanes) (hl : lanes ≤ 64)
    (hstack : stack.val.length = lanes * 2 ^ lv)
    (hthreads : ∃ n, stable_parallel.num_threads = ok n ∧ 8 * n.val ≤ Usize.max) :
    ∃ l, whir_lanes.LaneRounds.new stack terms a = ok l ∧
      LaneInv lv cl rg 0 l (W, stackTableA (lv + 6) (stackOf (lv + 6) stack.val)) := by
  have hmax := usize_max h64
  have hpow : 2 ^ lv ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hlv
  have hpos2 : 0 < 2 ^ lv := Nat.two_pow_pos lv
  obtain ⟨len, hlen, hlenv⟩ := VerifierProofs.Library.usize_shl_one terms.lane_vars (by
    rw [hT.lane_vars]
    omega)
  have hlenv' : len.val = 2 ^ lv := by rw [hlenv, hT.lane_vars]
  have hsl : (Slice.len stack).val = lanes * 2 ^ lv := hstack
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len stack) len (by omega)
  have hqv' : q.val = lanes := by
    rw [hqv, hsl, hlenv']
    exact Nat.mul_div_cancel _ hpos2
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq hT (by omega)
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Multilinear.usize_mul q nt (by
    rw [hqv', hntv]
    exact le_trans (Nat.mul_le_mul_right _ hl) hfits)
  obtain ⟨p, hp, hpl, hpv⟩ := project_spec h64 hT hlv hfits (stack : Slice F64) lanes hl hstack
    hthreads
  obtain ⟨v, hv, hvv⟩ := VerifierProofs.Loops.vec_new F192
  refine ⟨{ terms, a, stack, p, alphas := v }, ?_, ?_⟩
  · unfold whir_lanes.LaneRounds.new
    rust_run [hlen, VerifierProofs.Library.vec_len stack,
      Multilinear.is_multiple_of_dvd (Slice.len stack) len (by omega)
        (by rw [hsl, hlenv']; exact Dvd.intro_left _ rfl),
      massert_true _ rfl, hq, VerifierProofs.Library.vec_len a, hnt, hi3,
      massert_true _ (by
        show i3.val ≤ a.val.length
        rw [hi3v, hqv', hntv, ha]
        exact Nat.mul_le_mul_right _ hl),
      VerifierProofs.Library.vec_deref stack, hp, hv]
  · refine
      { terms := hT
        round := by omega
        pos := hpos
        fits := hfits
        a_len := ha
        w_size := hWs
        p_size := by simp [stackTableA, pow_add]
        weight := hW
        p_len := ⟨lanes, hl, hpl⟩
        proj := ?_
        alphas := by simp [hvv]
        stack := ⟨lanes, hl1, hl, hstack⟩
        poly := ?_ }
    · intro i t hi ht
      show (tableE p.val).getD _ 0 = ∑ x ∈ Finset.range (2 ^ lv),
        (stackTableA (lv + 6) (stackOf (lv + 6) stack.val)).getD (x * 64 + i) 0 * _
      have hsum : ∀ x ∈ Finset.range (2 ^ lv),
          (stackTableA (lv + 6) (stackOf (lv + 6) stack.val)).getD (x * 64 + i) 0 *
            termAt lv cl rg t x =
          ofK ((tableK stack.val).getD (i * 2 ^ lv + x) 0) * termAt lv cl rg t x := fun x hx ↦ by
        rw [stackTable_getD lv _ i x hi (Finset.mem_range.1 hx)]
      rw [Finset.sum_congr rfl hsum]
      by_cases hil : i < lanes
      · exact hpv i t hil ht
      · rw [Multilinear.tableE_getD_none _ _ (by
          rw [hpl]
          have := Nat.mul_le_mul_right (nTerms cl rg) (Nat.le_of_not_lt hil)
          omega)]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        have hnone : (tableK stack.val).getD (i * 2 ^ lv + x) 0 = 0 := by
          simp only [tableK, ks, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
          rw [List.getElem?_eq_none (by
            rw [List.length_map, hstack]
            have := Nat.mul_le_mul_right (2 ^ lv) (Nat.le_of_not_lt hil)
            omega)]
          rfl
        rw [hnone]
        exact zero_mul _
    · intro i x hi hx
      show (stackTableA (lv + 6) (stackOf (lv + 6) stack.val)).getD (x * 64 + i) 0 = _
      rw [stackTable_getD lv _ i x hi hx, hvv]
      simp [es, eqTable]

/-! ## `fold`, `finish`, and the rounds -/

/-- **`fold` keeps the invariant**, at the tables folded at the challenge. -/
theorem fold_inv (h : LaneInv lv cl rg j l st) (hj : j < 6) (alpha : F192) :
    ∃ l', laneRounds.fold l alpha = ok l' ∧
      LaneInv lv cl rg (j + 1) l' (prodFold st (toE alpha)) := by
  have hfits := h.fits
  have hpos := h.pos
  have h6 : 2 ^ (6 - j) = 2 * 2 ^ (5 - j) := by
    rw [show 6 - j = (5 - j) + 1 by omega, pow_succ']
  have h5 : 2 ^ (5 - j) ≤ 32 := by
    calc 2 ^ (5 - j) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 32 := by norm_num
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq h.terms (by omega)
  obtain ⟨np, hnp, hpl⟩ := h.p_len
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len l.p) nt (by omega)
  have hi1v' : i1.val = np := by
    rw [hi1v, hntv]
    show l.p.val.length / _ = _
    rw [hpl]
    exact Nat.mul_div_cancel _ hpos
  obtain ⟨z, hz, hz1, hz2⟩ := div_ceil_two i1 (by scalar_tac)
  rw [hi1v'] at hz1 hz2
  have hz5 : z.val ≤ 2 ^ (5 - j) := by omega
  have hznt : z.val * nTerms cl rg ≤ 32 * nTerms cl rg := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul z nt (by rw [hntv]; omega)
  have hi2v' : i2.val = z.val * nTerms cl rg := by rw [hi2v, hntv]
  obtain ⟨p1, hp1, hp1v⟩ := fold_loop l.p alpha nt i2 (by omega) (by
    rw [hi2v]
    exact Dvd.intro_left _ rfl) (by omega)
  rw [hntv, hi2v'] at hp1v
  obtain ⟨v, hv, hvl, hvv⟩ := Multilinear.fold_spec (l.a : Slice F192) nt alpha (by omega)
    (by omega)
  have hrows : (l.a : Slice F192).length / (2 * nt.val) = 2 ^ (5 - j) := by
    show l.a.val.length / _ = _
    rw [h.a_len, hntv, h6, Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc,
      Nat.mul_comm (nTerms cl rg) 2]
    exact Nat.mul_div_cancel _ (by omega)
  rw [hrows, hntv] at hvl hvv
  obtain ⟨v1, hv1, hv1v⟩ := VerifierProofs.Loops.vec_push l.alphas alpha (by
    show l.alphas.val.length < _
    rw [h.alphas]
    scalar_tac)
  have hp1l : p1.val.length = z.val * nTerms cl rg := by
    have := congrArg List.length hp1v
    simpa [es] using this
  refine ⟨{ l with a := v, p := p1, alphas := v1 }, ?_, ?_⟩
  · show whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold l alpha = _
    unfold whir_lanes.LaneRounds.Insts.Stable_pcsWhirFoldRounds.fold
    rust_run [hnt, VerifierProofs.Library.vec_len l.p, hi1, hz, hi2,
      VerifierProofs.Whir.with_capacity_ok F192 i2, hp1, VerifierProofs.Library.vec_deref l.a, hv,
      hv1]
  · refine h.fold hj _ alpha rfl rfl hv1v hvl (fun i t hi ht ↦ hvv i t hi ht)
      ⟨z.val, hz5, hp1l⟩ fun i t hi ht ↦ ?_
    show (tableE p1.val).getD _ 0 = _
    rw [fold_loop_getD _ _ _ _ _ hp1v]
    obtain ⟨hdv, hmd⟩ := Multilinear.row_div_mod i t (nTerms cl rg) ht
    by_cases hiz : i < z.val
    · rw [ite_eq_left (by
        calc i * nTerms cl rg + t < i * nTerms cl rg + nTerms cl rg := by omega
          _ = (i + 1) * nTerms cl rg := by ring
          _ ≤ z.val * nTerms cl rg := Nat.mul_le_mul_right _ hiz), foldEntry, hdv, hmd]
    · have hge : z.val * nTerms cl rg ≤ i * nTerms cl rg :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hiz)
      rw [ite_eq_right (by omega)]
      have hnone : ∀ k, 2 * i ≤ k → (tableE l.p.val).getD (k * nTerms cl rg + t) 0 = 0 :=
        fun k hk ↦ Multilinear.tableE_getD_none _ _ (by
          rw [hpl]
          have := Nat.mul_le_mul_right (nTerms cl rg) (show np ≤ k by omega)
          omega)
      rw [hnone _ le_rfl, hnone _ (by omega), zero_mul, zero_mul, add_zero]

/-- **`finish`, after the six rounds, returns the two tables**: the stack's lanes at the
challenges, and the weight lifted over a lane block. -/
theorem finish_inv (h64 : System.Platform.numBits = 64) (hlv : lv ≤ 24)
    (h : LaneInv lv cl rg 6 l st) : LaneDone l st := by
  have hmax := usize_max h64
  have hT := h.terms
  have hlow := hT.low
  have hfits := h.fits
  have hpow : 2 ^ lv ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hlv
  have hpos : 0 < 2 ^ lv := Nat.two_pow_pos lv
  have halen : l.a.val.length = nTerms cl rg := by
    have := h.a_len
    simpa using this
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq hT (by omega)
  have heqlen : Slice.len l.a = nt := UScalar.eq_of_val_eq (by
    rw [hntv]
    exact halen)
  obtain ⟨len, hlen, hlenv⟩ := VerifierProofs.Library.usize_shl_one l.terms.lane_vars (by
    rw [hT.lane_vars]
    omega)
  have hlenv' : len.val = 2 ^ lv := by rw [hlenv, hT.lane_vars]
  obtain ⟨eq, heq, heqv⟩ := Multilinear.eq_table_spec l.alphas (by
    show 2 ^ l.alphas.val.length ≤ _
    rw [h.alphas]
    omega)
  have heql : eq.val.length = 64 := by
    have := congrArg Array.size heqv
    rw [Multilinear.eqTable_size] at this
    simpa [tableE, es, h.alphas] using this
  obtain ⟨ws, hws, hwsl, hwsv⟩ := weights_loop eq (Slice.len eq) rfl
  obtain ⟨lanes, hl1, hl64, hstack⟩ := h.stack
  obtain ⟨p, hp, hpl, hpv⟩ := folded_stack l.stack ws (es eq.val) hwsv len (by
      rw [hlenv', show lv = 3 + (lv - 3) by omega, pow_add]
      exact Dvd.intro _ rfl) (by omega) (by omega) lanes (by rw [hstack, hlenv']) (by
      rw [hwsl, heql]
      exact hl64)
  obtain ⟨w, hw, hwl, hwv⟩ := lift_spec h64 hT hlv l.a halen
  refine ⟨p, w, ?_, ?_, ?_⟩
  · unfold whir_lanes.LaneRounds.finish
    refine (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.vec_len l.a) _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hnt _).trans ?_
    simp only [heqlen, ↓reduceIte]
    rust_run [hlen, VerifierProofs.Library.vec_deref l.alphas, heq,
      VerifierProofs.Library.vec_len eq,
      VerifierProofs.Whir.with_capacity_ok stable_primitives.field.lanes.portable.F192x8 _, hws,
      vec_range_full l.stack, vec_range_full ws, hp, VerifierProofs.Library.vec_deref l.a, hw]
  · refine Multilinear.array_ext_getD _ _ (by
      rw [h.p_size]
      simp [tableE, es, hpl, hlenv']) fun x hx ↦ ?_
    have hx' : x < 2 ^ lv := by
      simpa [tableE, es, hpl, hlenv'] using hx
    have hpoly := h.poly 0 x (by norm_num) hx'
    simp only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      at hpoly
    rw [hpv x (by omega), hpoly, ← heqv, hlenv']
    have hsub : Finset.range lanes ⊆ Finset.range (2 ^ 6) := fun i hi ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hl64)
    simp only [tableE_es]
    apply Finset.sum_subset hsub
    intro i _ hi
    have hil : lanes ≤ i := by simpa using hi
    have hout : l.stack.val.length ≤ i * 2 ^ lv + x := by
      rw [hstack]
      exact le_trans (Nat.mul_le_mul_right _ hil) (Nat.le_add_right _ _)
    rw [tableK_ks, show (ks l.stack.val).getD (i * 2 ^ lv + x) 0 = 0 by
      simp [ks, List.getD_eq_getElem?_getD, hout], Multilinear.ofK_zero, mul_zero]
  · refine Multilinear.array_ext_getD _ _ (by
      rw [h.w_size]
      simp [tableE, es, hwl]) fun x hx ↦ ?_
    have hx' : x < 2 ^ lv := by
      simpa [tableE, es, hwl] using hx
    have hweight := h.weight 0 x (by norm_num) hx'
    simp only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      at hweight
    rw [hwv x hx', hweight]

/-- **A `LaneRounds` after `j` rounds is the statement's remaining rounds** on its tables. -/
theorem rounds_of_inv (h64 : System.Platform.numBits = 64) (hlv : lv ≤ 24) :
    ∀ (k j : ℕ) (l : whir_lanes.LaneRounds) (st : Array E × Array E), j + k = 6 →
      LaneInv lv cl rg j l st → Rounds laneRounds LaneDone k l st := by
  intro k
  induction k with
  | zero =>
    intro j l st hjk h
    obtain rfl : j = 6 := by omega
    exact finish_inv h64 hlv h
  | succ k ih =>
    intro j l st hjk h
    obtain ⟨m, hm, h0, h2⟩ := message_inv h (by omega)
    refine ⟨m, l, hm, h0, h2, fun alpha ↦ ?_⟩
    obtain ⟨l', hl', hinv⟩ := fold_inv h (by omega) alpha
    exact ⟨l', hl', ih (j + 1) l' _ (by omega) hinv⟩

end PcsProofs.Basis
