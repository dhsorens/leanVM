import PcsProofs.Multilinear.Lib

/-!
# `multilinear::eq_table_serial` and `eq_table`

`eq_table_serial` writes the table in place, a coordinate at a time: at coordinate `i` the first
`2^i` entries are the table of the coordinates before it, and entry `l` gives entry `2^i + l`
its product with the coordinate and keeps the rest. After `i` coordinates the vector is the
statement's `eqTable` of those coordinates, zero past its `2^i` entries.

`eq_table` splits a point of sixteen coordinates or more into its first ten and the rest, and
has the pool multiply the two tables entry by entry (`eqTable_append_getD`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs.Hasher (loop_induct)
open stable_primitives

namespace PcsProofs.Multilinear

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`eq_table_serial`'s inner loop**: one coordinate, over a vector whose entries are `G`. -/
theorem eq_level (r : Slice F192) (i half : Std.Usize) (rk : F192) (hrk : r.val[i.val]? = some rk)
    (n : ℕ) (hfit : 2 * half.val ≤ 2 ^ n) (G : ℕ → E) (eq : alloc.vec.Vec F192)
    (hlen : eq.val.length = 2 ^ n) (hinv : ∀ j, (tableE eq.val).getD j 0 = G j) :
    ∃ v, multilinear.eq_table_serial_loop0_loop0 r eq i half 0#usize = ok v ∧
      v.val.length = 2 ^ n ∧ ∀ j, (tableE v.val).getD j 0 =
        if j < half.val then G j * (1 + toE rk)
        else if j < 2 * half.val then G (j - half.val) * toE rk else G j := by
  have hmax := eq.property
  unfold multilinear.eq_table_serial_loop0_loop0
  refine loop_induct _
    (fun x : alloc.vec.Vec F192 × Std.Usize ↦ x.2.val ≤ half.val ∧ x.1.val.length = 2 ^ n ∧
      ∀ j, (tableE x.1.val).getD j 0 =
        if j < x.2.val then G j * (1 + toE rk)
        else if half.val ≤ j ∧ j < half.val + x.2.val then G (j - half.val) * toE rk else G j)
    _ (fun x ↦ half.val - x.2.val) ?_ (eq, 0#usize) ⟨by scalar_tac, hlen, fun j ↦ by
      rw [hinv]
      simp⟩
  rintro ⟨v, l⟩ ⟨hl, hvl, hv⟩
  replace hl : l.val ≤ half.val := hl
  replace hvl : v.val.length = 2 ^ n := hvl
  replace hv : ∀ j, (tableE v.val).getD j 0 =
      if j < l.val then G j * (1 + toE rk)
      else if half.val ≤ j ∧ j < half.val + l.val then G (j - half.val) * toE rk else G j := hv
  by_cases hlt : l < half
  · have hlh : l.val < half.val := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index v l (by
      show l.val < v.val.length
      omega)
    obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.slice_index r i (by
      by_contra hge
      rw [List.getElem?_eq_none (by
        have : r.val.length = r.length := rfl
        omega)] at hrk
      cases hrk)
    obtain rfl : f1 = rk := Option.some.inj (hf1v.symm.trans hrk)
    obtain ⟨h, hh, hhv⟩ := Field.mul_spec f f1
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_add half l (by scalar_tac)
    obtain ⟨x0, back, hback, -, hbackv⟩ := VerifierProofs.Library.vec_index_mut v i1 (by
      show i1.val < v.val.length
      omega)
    obtain ⟨f2, back1, hback1, hf2v, hback1v⟩ := VerifierProofs.Library.vec_index_mut (back h) l (by
      show l.val < (back h).val.length
      rw [hbackv, List.length_set]
      omega)
    obtain rfl : f2 = f := by
      rw [hbackv, List.getElem?_set_ne (by omega)] at hf2v
      exact Option.some.inj (hf2v.symm.trans hfv)
    obtain ⟨f3, hf3, hf3v⟩ := Field.add_assign_spec f2 h
    obtain ⟨l1, hl1, hl1v⟩ := VerifierProofs.Multilinear.usize_add l 1#usize (by scalar_tac)
    have hl1' : l1.val = l.val + 1 := hl1v
    have hfG : toE f2 = G l.val := by
      rw [← tableE_getD _ _ _ hfv, hv]
      simp only [lt_irrefl, ↓reduceIte,
        show ¬ (half.val ≤ l.val ∧ l.val < half.val + l.val) by omega]
    refine ⟨.cont (back1 f3, l1), ?_, ⟨by scalar_tac, ?_, fun j ↦ ?_⟩, by scalar_tac⟩
    · simp only [multilinear.eq_table_serial_loop0_loop0.body, hlt, ↓reduceIte, hf, hf1, hh, hi1,
        hback, hl1, Aeneas.Std.bind_ok]
      exact (Keccak256Proofs.bind_of_eq hback1 _).trans
        ((Keccak256Proofs.bind_of_eq hf3 _).trans rfl)
    · show (back1 f3).val.length = _
      rw [hback1v, hbackv, List.length_set, List.length_set, hvl]
    · show (tableE (back1 f3).val).getD j 0 = _
      rw [hback1v, hbackv, tableE_set_getD _ _ _ _ (by rw [List.length_set]; omega),
        tableE_set_getD _ _ _ _ (by omega), hv, hl1', hi1v]
      by_cases h1 : j = l.val
      · subst h1
        simp only [↓reduceIte, Nat.lt_add_one, hf3v, hhv, hfG]
        ring
      · by_cases h2 : j = half.val + l.val
        · subst h2
          simp only [h1, ↓reduceIte, show ¬ (half.val + l.val < l.val + 1) by omega,
            show half.val ≤ half.val + l.val ∧ half.val + l.val < half.val + (l.val + 1) by omega,
            and_self, hhv, hfG, Nat.add_sub_cancel_left]
        · simp only [h1, h2, ↓reduceIte, show (j < l.val + 1) = (j < l.val) by
              exact propext ⟨by omega, by omega⟩,
            show (half.val ≤ j ∧ j < half.val + (l.val + 1)) =
                (half.val ≤ j ∧ j < half.val + l.val) by
              exact propext ⟨by omega, by omega⟩]
  · have hle : l.val = half.val := by scalar_tac
    refine ⟨.done v, ?_, hvl, fun j ↦ ?_⟩
    · simp only [multilinear.eq_table_serial_loop0_loop0.body, hlt, ↓reduceIte]
    · rw [hv, hle]
      by_cases h1 : j < half.val
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte, show (half.val ≤ j ∧ j < half.val + half.val) =
          (j < 2 * half.val) by exact propext ⟨by omega, by omega⟩]

/-- **`eq_table_serial` is `eqTable`**: the `2^n` equality weights of a point of `n`
coordinates, the first coordinate the lowest bit. -/
theorem eq_table_serial_eq (r : Slice F192) (h : 2 ^ r.length ≤ Usize.max) :
    ∃ v, multilinear.eq_table_serial r = ok v ∧ tableE v.val = eqTable (es r.val) := by
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Library.usize_shl_one r.len h
  have hi1v' : i1.val = 2 ^ r.length := hi1v
  obtain ⟨eq, heq, heqv⟩ := VerifierProofs.Library.from_elem
    field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl) ⟨0#u64, 0#u64, 0#u64⟩ i1
  have hpos : 0 < 2 ^ r.length := Nat.two_pow_pos _
  obtain ⟨x0, back, hback, -, hbackv⟩ := VerifierProofs.Library.vec_index_mut eq 0#usize (by
    show 0 < eq.val.length
    rw [heqv, List.length_replicate, hi1v']
    exact hpos)
  unfold multilinear.eq_table_serial
  rust_steps [VerifierProofs.Library.slice_len r, hi1, Field.zero_eq, heq, hback, Field.one_eq]
  unfold multilinear.eq_table_serial_loop0
  have hrl : r.val.length = r.length := rfl
  refine loop_induct _
    (fun x : alloc.vec.Vec F192 × Std.Usize ↦ x.2.val ≤ r.length ∧
      x.1.val.length = 2 ^ r.length ∧
      ∀ j, (tableE x.1.val).getD j 0 = (eqTable (es (r.val.take x.2.val))).getD j 0)
    _ (fun x ↦ r.length - x.2.val) ?_ (back ⟨1#u64, 0#u64, 0#u64⟩, 0#usize)
    ⟨by scalar_tac, by
      show (back _).val.length = _
      rw [hbackv, List.length_set, heqv, List.length_replicate, hi1v'], fun j ↦ by
      show (tableE (back _).val).getD j 0 = (eqTable (es (r.val.take 0))).getD j 0
      rw [hbackv]
      show (tableE (eq.val.set 0 _)).getD j 0 = _
      rw [tableE_set_getD _ _ _ _ (by rw [heqv, List.length_replicate, hi1v']; exact hpos), heqv]
      by_cases hj : j = 0
      · subst hj
        rfl
      · simp only [hj, ↓reduceIte, List.take_zero]
        have h0 : (eqTable (es [])).getD j 0 = 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by
            show 1 ≤ j
            omega)]
          rfl
        rw [h0]
        by_cases hj' : j < i1.val
        · exact (tableE_getD _ _ ⟨0#u64, 0#u64, 0#u64⟩ (by
            simp only [List.getElem?_replicate, hj', ↓reduceIte])).trans rfl
        · exact tableE_getD_none _ _ (by rw [List.length_replicate]; omega)⟩
  rintro ⟨v, i⟩ ⟨hi, hvl, hv⟩
  replace hi : i.val ≤ r.length := hi
  replace hvl : v.val.length = 2 ^ r.length := hvl
  replace hv : ∀ j, (tableE v.val).getD j 0 = (eqTable (es (r.val.take i.val))).getD j 0 := hv
  by_cases hlt : i < r.len
  · have hir : i.val < r.length := by scalar_tac
    have hpow : 2 * 2 ^ i.val ≤ 2 ^ r.length := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) hir
    obtain ⟨half, hhalf, hhalfv⟩ := VerifierProofs.Library.usize_shl_one i (by omega)
    obtain ⟨rk, hrk⟩ : ∃ rk, r.val[i.val]? = some rk :=
      ⟨r.val[i.val]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨v', hv', hv'l, hv'v⟩ := eq_level r i half rk hrk r.length (by omega) _ v hvl hv
    obtain ⟨i', hi', hi'v⟩ := VerifierProofs.Multilinear.usize_add i 1#usize (by scalar_tac)
    have hi1' : i'.val = i.val + 1 := hi'v
    refine ⟨.cont (v', i'), ?_, ⟨by scalar_tac, hv'l, fun j ↦ ?_⟩, by scalar_tac⟩
    · simp only [multilinear.eq_table_serial_loop0.body, VerifierProofs.Library.slice_len, hlt,
        ↓reduceIte, hhalf, hv', hi', Aeneas.Std.bind_ok]
    · show (tableE v'.val).getD j 0 = (eqTable (es (r.val.take i'.val))).getD j 0
      have htake : es (r.val.take i'.val) = es (r.val.take i.val) ++ [toE rk] := by
        rw [hi1', List.take_add_one, hrk]
        simp [es]
      have hsz : (es (r.val.take i.val)).length = i.val := by
        simp only [es, List.length_map, List.length_take]
        omega
      rw [hv'v, htake, eqTable_snoc_getD, hsz, hhalfv]
      by_cases h1 : j < 2 ^ i.val
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j < 2 * 2 ^ i.val
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have hz : ∀ k, 2 ^ i.val ≤ k → (eqTable (es (r.val.take i.val))).getD k 0 = 0 := by
            intro k hk
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by
              rw [eqTable_size, hsz]
              exact hk)]
            rfl
          rw [hz j (by omega), hz (j - 2 ^ i.val) (by omega)]
          exact (zero_mul _).symm
  · have hie : i.val = r.length := by scalar_tac
    refine ⟨.done v, ?_, ?_⟩
    · simp only [multilinear.eq_table_serial_loop0.body, VerifierProofs.Library.slice_len, hlt,
        ↓reduceIte, Aeneas.Std.bind_ok]
    · show tableE v.val = _
      rw [hie, ← hrl, List.take_length] at hv
      refine array_ext_getD _ _ ?_ fun j _ ↦ hv j
      rw [eqTable_size]
      simp [tableE, es, hvl]

/-- `EQ_PAR_VARS` is sixteen. -/
theorem EQ_PAR_VARS_eq : multilinear.EQ_PAR_VARS = 16#usize := by
  unfold multilinear.EQ_PAR_VARS
  rfl

/-- `EQ_LOW_VARS` is ten. -/
theorem EQ_LOW_VARS_eq : multilinear.EQ_LOW_VARS = 10#usize := by
  unfold multilinear.EQ_LOW_VARS
  rfl

/-- `x >> 10`. -/
theorem usize_shr_ten (x : Std.Usize) :
    ∃ z : Std.Usize, x >>> 10#usize = ok z ∧ z.val = x.val / 2 ^ 10 := by
  have hs : (10#usize).val < UScalarTy.Usize.numBits := by
    have := VerifierProofs.Field.numBits_ge
    scalar_tac
  have : x >>> 10#usize ⦃ z => z.val = x.val / 2 ^ 10 ⦄ := by
    step*
  exact WP.spec_imp_exists this

/-- **`eq_table`'s task**: entry `k` of the table of the whole point, from the tables of its
first ten coordinates and of the rest. -/
theorem eq_table_task (lo hi : List E) (hlo : lo.length = 10) (high low : alloc.vec.Vec F192)
    (hhigh : tableE high.val = eqTable hi) (hlow : tableE low.val = eqTable lo) (k : Std.Usize)
    (hk : k.val < 2 ^ (lo ++ hi).length) :
    ∃ y, multilinear.eq_table.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call (high, low) k =
        ok y ∧ toE y = (eqTable (lo ++ hi)).getD k.val 0 := by
  have hll : low.val.length = 2 ^ 10 := by
    have := congrArg Array.size hlow
    rw [eqTable_size, hlo] at this
    simpa [tableE, es] using this
  have hhl : high.val.length = 2 ^ hi.length := by
    have := congrArg Array.size hhigh
    rw [eqTable_size] at this
    simpa [tableE, es] using this
  rw [List.length_append, hlo, pow_add] at hk
  obtain ⟨q, hq, hqv⟩ := usize_shr_ten k
  obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index high q (by
    show q.val < high.val.length
    rw [hhl, hqv]
    exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega))
  have hlen : (Slice.len low).val = 2 ^ 10 := hll
  obtain ⟨m, hm, hmv⟩ := VerifierProofs.KeccakGkr.usize_mod k (Slice.len low) (by omega)
  obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.vec_index low m (by
    show m.val < low.val.length
    rw [hmv, hlen, hll]
    exact Nat.mod_lt _ (by norm_num))
  obtain ⟨y, hy, hyv⟩ := Field.mul_spec f f1
  refine ⟨y, ?_, ?_⟩
  · simp only [multilinear.eq_table.closure.Insts.CoreOpsFunctionFnTupleUsizeF192.call,
      EQ_LOW_VARS_eq, hq, Aeneas.Std.bind_ok]
    exact (Keccak256Proofs.bind_of_eq hf _).trans
      ((Keccak256Proofs.bind_of_eq (VerifierProofs.Library.vec_len low) _).trans
        ((Keccak256Proofs.bind_of_eq hm _).trans ((Keccak256Proofs.bind_of_eq hf1 _).trans hy)))
  · rw [hyv, eqTable_append_getD, hlo, ← hhigh, ← hlow, ← tableE_getD _ _ _ hfv,
      ← tableE_getD _ _ _ hf1v, hqv, hmv, hlen]

/-- **`eq_table` is `eqTable`**, on the pool from sixteen coordinates. -/
theorem eq_table_eq : ∀ (n : ℕ) (r : Slice F192), r.length = n → 2 ^ r.length ≤ Usize.max →
    ∃ v, multilinear.eq_table r = ok v ∧ tableE v.val = eqTable (es r.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hn h
    rw [multilinear.eq_table.eq_1, VerifierProofs.Library.slice_len, Aeneas.Std.bind_ok,
      EQ_PAR_VARS_eq]
    by_cases hlt : r.len < 16#usize
    · simp only [hlt, ↓reduceIte]
      exact eq_table_serial_eq r h
    · have hge : 16 ≤ r.length := by scalar_tac
      have hrl : r.val.length = r.length := rfl
      simp only [hlt, ↓reduceIte, EQ_LOW_VARS_eq]
      obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.slice_index_to r 10#usize (by scalar_tac)
      have hsl : s.length = 10 := by
        show s.val.length = 10
        rw [hsv, List.length_take]
        scalar_tac
      obtain ⟨low, hlow, hlowv⟩ := eq_table_serial_eq s (by
        rw [hsl]
        exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ r.length)) h)
      obtain ⟨s1, hs1, hs1v⟩ := VerifierProofs.Library.slice_index_from r 10#usize (by scalar_tac)
      have hs1l : s1.length = r.length - 10 := by
        show s1.val.length = _
        rw [hs1v, List.length_drop]
        rfl
      obtain ⟨high, hhigh, hhighv⟩ := ih s1.length (by omega) s1 rfl (by
        rw [hs1l]
        exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h)
      obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Library.usize_shl_one r.len h
      have hsplit : es r.val = es s.val ++ es s1.val := by
        rw [hsv, hs1v]
        simp only [es, ← List.map_append]
        rw [List.take_append_drop]
      have hlo : (es s.val).length = 10 := by simpa [es] using hsl
      have hsz : (es s.val ++ es s1.val).length = r.length := by
        rw [← hsplit]
        simp [es]
      obtain ⟨v, hv, hvl, hvv⟩ := map_collect_rel
        multilinear.eq_table.closure.Insts.CoreOpsFunctionFnTupleUsizeF192 i1 (high, low)
        (fun k y ↦ toE y = (eqTable (es s.val ++ es s1.val)).getD k 0) fun k hk ↦
          eq_table_task (es s.val) (es s1.val) hlo high low hhighv hlowv k (by
            rw [hsz]
            have : i1.val = 2 ^ r.length := hi1v
            omega)
      rust_steps [hs, hlow, hs1, hhigh, hi1]
      refine ⟨v, hv, ?_⟩
      have hi1v' : i1.val = 2 ^ r.length := hi1v
      refine array_ext_getD _ _ (by
        rw [eqTable_size]
        simp [tableE, es, hvl, hi1v']) fun j hj ↦ ?_
      have hj' : j < i1.val := by simpa [tableE, es, hvl] using hj
      obtain ⟨y, hy, hyv⟩ := hvv j hj'
      rw [tableE_getD _ _ _ hy, hyv, hsplit]

end PcsProofs.Multilinear
