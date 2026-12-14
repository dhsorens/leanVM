import VerifierProofs.Whir.Defs

/-!
# The WHIR configuration: `whir_queries`, `derive_config`, `level_shapes`

The Rust derives the ladder's geometry by a loop and reads the query counts from a table padded
with zeros (`patches/pre/13-whir-helpers-by-index.patch`); the statement's `Whir.ladder` zips
`ladderShape` with `queryTable`. Both reject outside the admitted window, and where the table's
row does not have one count per level.

`ladder_facts` is what the level loop needs of a ladder: its bounds.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier
open VerifierProofs.Library

namespace VerifierProofs.Whir.Config

/-- The Rust table as numbers, each row cut at its first zero: the padding the patched table
carries dropped. -/
def rustTable : List (List (List Nat)) :=
  whir.WHIR_QUERIES.val.map fun a ↦ a.val.map fun r ↦ (r.val.map (·.val)).takeWhile (· ≠ 0)

/-- The Rust table, its padding dropped, is the statement's. -/
theorem rustTable_eq : rustTable = Whir.queryTable := by
  unfold rustTable whir.WHIR_QUERIES
  decide

/-- `a.checked_sub(b)` below `b`: `None`. -/
theorem checked_sub_none (a b : Std.Usize) (h : a.val < b.val) :
    core.num.Usize.checked_sub a b = ok none := by
  simp [core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, h]

/-- `a.checked_sub(b)` from `b` on: the difference. -/
theorem checked_sub_some (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ c : Std.Usize, core.num.Usize.checked_sub a b = ok (some c) ∧ c.val = a.val - b.val := by
  have hle : b.bv ≤ a.bv := by
    simp only [BitVec.le_def]
    exact h
  refine ⟨UScalar.mk (a.bv - b.bv), ?_, ?_⟩
  · simp [core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
      rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, Nat.not_lt.mpr h]
  · show (a.bv - b.bv).toNat = _
    rw [BitVec.toNat_sub_of_le hle]
    rfl

/-- A list's longest prefix satisfying `p`, taken by its length. -/
theorem take_takeWhile_length {α : Type} (p : α → Bool) (l : List α) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]

/-- **`whir_queries`' loop** counts the row's entries from `k` to the first zero. -/
theorem whir_queries_loop_spec (row : Array Std.Usize 6#usize) :
    ∀ (n : ℕ) (k : Std.Usize), 6 - k.val = n → k.val ≤ 6 →
      ∃ r, whir.whir_queries_loop row k = ok r ∧
        r.val = k.val + ((row.val.drop k.val).takeWhile (fun x ↦ x.val ≠ 0)).length := by
  have hlen : row.val.length = 6 := row.property
  intro n
  induction n with
  | zero =>
    intro k hn hk
    have hb : whir.whir_queries_loop.body row k = ok (.done k) := by
      unfold whir.whir_queries_loop.body
      simp [whir.MAX_LEVELS]
      omega
    refine ⟨k, Keccak256Proofs.Permutation.loop_done _ _ _ hb, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro k hn hk
    have hlt : k.val < row.val.length := by omega
    have hi : Array.index_usize row k = ok (row.val[k.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlt]
    have hdrop : row.val.drop k.val = row.val[k.val] :: row.val.drop (k.val + 1) :=
      List.drop_eq_getElem_cons hlt
    by_cases hz : (row.val[k.val]).val = 0
    · have hb : whir.whir_queries_loop.body row k = ok (.done k) := by
        unfold whir.whir_queries_loop.body
        simp [whir.MAX_LEVELS, hi, hz]
      refine ⟨k, Keccak256Proofs.Permutation.loop_done _ _ _ hb, ?_⟩
      rw [hdrop, List.takeWhile_cons]
      simp [hz]
    · obtain ⟨k', hk', hk'v⟩ := Multilinear.usize_add k 1#usize (by scalar_tac)
      have hb : whir.whir_queries_loop.body row k = ok (.cont k') := by
        unfold whir.whir_queries_loop.body
        simp [whir.MAX_LEVELS, hi, hz, hk']
        omega
      obtain ⟨r, hr, hrv⟩ := ih k' (by simp [hk'v]; omega) (by simp [hk'v]; omega)
      refine ⟨r, ?_, ?_⟩
      · unfold whir.whir_queries_loop at hr ⊢
        rw [Keccak256Proofs.Permutation.loop_cont _ _ _ hb]
        exact hr
      · rw [hrv, hdrop, List.takeWhile_cons, hk'v]
        simp [hz]
        omega


/-- `?` on `Some`. -/
theorem option_branch_some {T : Type} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) = ok (.Continue v) := rfl

/-- `?` on `None`. -/
theorem option_branch_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := rfl

/-- `?` on `None`: the function returns `None`. -/
theorem option_residual_none (T : Type) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T none =
      ok none := rfl

/-- `&row[..n]` within the row: its first `n` entries. -/
theorem array_index_range_to {T : Type} {N : Std.Usize} (row : Array T N) (n : Std.Usize)
    (h : n.val ≤ N.val) :
    ∃ s : Slice T, core.Array.Insts.CoreOpsIndexIndex.index
        (core.Slice.Insts.CoreOpsIndexIndex
          (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
        row { «end» := n } = ok s ∧ s.val = row.val.take n.val := by
  have hl : (row.val.take n.val).length ≤ Usize.max := by
    have := row.property
    simp only [List.length_take]
    scalar_tac
  have hN : n.val ≤ row.val.length := by rw [row.property]; exact h
  refine ⟨Slice.from (row.val.take n.val) hl, ?_, Keccak256Proofs.slice_from_val _ _⟩
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, h, Slice.subslice,
    List.slice]

end VerifierProofs.Whir.Config

namespace VerifierProofs.Whir

open Config

/-- **`whir_queries`**: the statement's row of `queryTable` in the admitted window, `None`
outside. -/
theorem whir_queries_spec (log_n log_inv_rate : Std.Usize) :
    ∃ o, whir.whir_queries log_n log_inv_rate = ok o ∧
      Option.map (fun s : Slice Std.Usize ↦ s.val.map (·.val)) o =
        if Whir.Admissible log_n.val log_inv_rate.val then
          some ((Whir.queryTable.getD (log_inv_rate.val - 1) []).getD
            (log_n.val - Whir.minLogStack) [])
        else none := by
  have hmin : whir.MIN_LOG_INV_RATE.val = 1 := by simp [whir.MIN_LOG_INV_RATE]
  have hstack : layout.MIN_STACKED_LOG.val = 16 := by simp [layout.MIN_STACKED_LOG]
  have hadm : Whir.Admissible log_n.val log_inv_rate.val ↔
      16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧ log_inv_rate.val ≤ 4 := Iff.rfl
  unfold whir.whir_queries
  by_cases hr : 1 ≤ log_inv_rate.val
  swap
  · refine ⟨none, ?_, ?_⟩
    · simp only [checked_sub_none _ _ (show log_inv_rate.val < whir.MIN_LOG_INV_RATE.val by omega),
        Aeneas.Std.bind_ok, option_branch_none, option_residual_none]
    · simp only [hadm, show ¬(16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧
        log_inv_rate.val ≤ 4) by omega, ↓reduceIte, Option.map_none]
  obtain ⟨val, ho, hval⟩ := checked_sub_some log_inv_rate whir.MIN_LOG_INV_RATE (by omega)
  rw [hmin] at hval
  simp only [ho, Aeneas.Std.bind_ok, option_branch_some]
  by_cases hn : 16 ≤ log_n.val
  swap
  · refine ⟨none, ?_, ?_⟩
    · simp only [checked_sub_none _ _ (show log_n.val < layout.MIN_STACKED_LOG.val by omega),
        Aeneas.Std.bind_ok, option_branch_none, option_residual_none]
    · simp only [hadm, show ¬(16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧
        log_inv_rate.val ≤ 4) by omega, ↓reduceIte, Option.map_none]
  obtain ⟨val1, ho1, hval1⟩ := checked_sub_some log_n layout.MIN_STACKED_LOG (by omega)
  rw [hstack] at hval1
  simp only [ho1, Aeneas.Std.bind_ok, option_branch_some, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.slice.Slice.len, rust_primitives.slice.slice_length]
  have hlen : whir.WHIR_QUERIES.to_slice.len.val = 4 := by simp
  by_cases hv : 4 ≤ val.val
  · refine ⟨none, ?_, ?_⟩
    · simp only [show val ≥ whir.WHIR_QUERIES.to_slice.len by scalar_tac, ↓reduceIte]
    · simp only [hadm, show ¬(16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧
        log_inv_rate.val ≤ 4) by omega, ↓reduceIte, Option.map_none]
  simp only [show ¬ val ≥ whir.WHIR_QUERIES.to_slice.len by scalar_tac, ↓reduceIte]
  have hlt : val.val < whir.WHIR_QUERIES.val.length := by simp; omega
  have hi : Array.index_usize whir.WHIR_QUERIES val = ok (whir.WHIR_QUERIES.val[val.val]) := by
    simp [Array.index_usize, List.getElem?_eq_getElem hlt]
  simp only [hi, Aeneas.Std.bind_ok]
  generalize ha : whir.WHIR_QUERIES.val[val.val] = a
  have hlen1 : a.to_slice.len.val = 15 := by simp
  by_cases hv1 : 15 ≤ val1.val
  · refine ⟨none, ?_, ?_⟩
    · simp only [show val1 ≥ a.to_slice.len by scalar_tac, ↓reduceIte]
    · simp only [hadm, show ¬(16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧
        log_inv_rate.val ≤ 4) by omega, ↓reduceIte, Option.map_none]
  simp only [show ¬ val1 ≥ a.to_slice.len by scalar_tac, ↓reduceIte]
  have hlt1 : val1.val < a.val.length := by simp; omega
  have hi1 : Array.index_usize a val1 = ok (a.val[val1.val]) := by
    simp [Array.index_usize, List.getElem?_eq_getElem hlt1]
  simp only [hi1, Aeneas.Std.bind_ok]
  generalize hrow : a.val[val1.val] = row
  obtain ⟨n, hn, hnv⟩ := whir_queries_loop_spec row 6 0#usize (by simp) (by simp)
  have hnv' : n.val = (row.val.takeWhile (fun x ↦ decide (x.val ≠ 0))).length := by
    simpa using hnv
  have hnle : n.val ≤ 6 := by
    have := (List.takeWhile_sublist (fun x : Std.Usize ↦ decide (x.val ≠ 0))
      (l := row.val)).length_le
    have hl : row.val.length = 6 := row.property
    omega
  obtain ⟨s, hs, hsv⟩ := array_index_range_to row n (by simpa using hnle)
  refine ⟨some s, ?_, ?_⟩
  · simp only [hn, hs, Aeneas.Std.bind_ok]
  · have htab : (rustTable.getD val.val []).getD val1.val [] =
        (row.val.takeWhile (fun x ↦ decide (x.val ≠ 0))).map (·.val) := by
      have h1 : rustTable[val.val]? = some (a.val.map fun r ↦
          (r.val.map (·.val)).takeWhile (· ≠ 0)) := by
        unfold rustTable
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt, ha]
        rfl
      have h2 : (a.val.map fun r ↦ (r.val.map (·.val)).takeWhile (· ≠ 0))[val1.val]? =
          some ((row.val.map (·.val)).takeWhile (· ≠ 0)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt1, hrow]
        rfl
      simp only [List.getD_eq_getElem?_getD, h1, Option.getD_some, h2]
      rw [List.takeWhile_map]
      rfl
    have hin : Whir.Admissible log_n.val log_inv_rate.val := hadm.mpr (by omega)
    simp only [hin, ↓reduceIte, Option.map_some, Whir.minLogStack]
    rw [← rustTable_eq, hsv, hnv', take_takeWhile_length, ← hval, ← hval1, htab]

namespace Config

/-- The domain reduction the Rust's loop applies: the initial one after level 0 alone. -/
def reductionOf (levels : ℕ) : ℕ := if levels = 1 then 3 else 1

/-- The loop's body at the residual: it leaves. -/
theorem derive_config_body_done (folds rates : alloc.vec.Vec Std.Usize) (remaining : Std.Usize)
    (h : remaining.val ≤ 5) :
    whir.derive_config_loop.body folds rates remaining = ok (.done (folds, rates)) := by
  unfold whir.derive_config_loop.body
  have hc : ¬ remaining > whir.RESIDUAL_MAX_LOG := by simp [whir.RESIDUAL_MAX_LOG]; scalar_tac
  simp only [hc, ↓reduceIte]

/-- The loop's body above the residual: one more level, its fold and its rate exponent those of
`levelsFrom`. Its arithmetic stays in range where the previous rate exponent and fold sum within
`usize` and cover the reduction. -/
theorem derive_config_body_cont (folds rates : alloc.vec.Vec Std.Usize)
    (remaining pf pr : Std.Usize)
    (h : 5 < remaining.val)
    (hpf : folds.val[folds.val.length - 1]? = some pf)
    (hpr : rates.val[rates.val.length - 1]? = some pr)
    (hred : reductionOf folds.val.length ≤ pr.val + pf.val)
    (hsum : pr.val + pf.val ≤ Usize.max)
    (hfl : folds.val.length < Usize.max) (hrl : rates.val.length < Usize.max) :
    ∃ r, whir.derive_config_loop.body folds rates remaining = ok r ∧
      ∃ (folds1 rates1 : alloc.vec.Vec Std.Usize) (remaining1 fold rate : Std.Usize),
        r = .cont (folds1, rates1, remaining1) ∧
        folds1.val = folds.val ++ [fold] ∧ rates1.val = rates.val ++ [rate] ∧
        fold.val = min 4 remaining.val ∧
        rate.val = pr.val + pf.val - reductionOf folds.val.length ∧
        remaining1.val = remaining.val - fold.val := by
  unfold whir.derive_config_loop.body
  have hc : remaining > whir.RESIDUAL_MAX_LOG := by simp [whir.RESIDUAL_MAX_LOG]; scalar_tac
  simp only [hc, ↓reduceIte]
  have hfne : folds.val.length - 1 < folds.val.length := (List.getElem?_eq_some_iff.mp hpf).1
  have hrne : rates.val.length - 1 < rates.val.length := (List.getElem?_eq_some_iff.mp hpr).1
  have hfv : (Slice.len folds).val = folds.val.length := by simp
  have hrv : (Slice.len rates).val = rates.val.length := by simp
  obtain ⟨red, hredok, hredv⟩ : ∃ red : Std.Usize,
      (if Slice.len folds = 1#usize then ok whir.RS_DOMAIN_INITIAL_REDUCTION_FACTOR
        else ok whir.RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR : RustM Std.Usize) = ok red ∧
      red.val = reductionOf folds.val.length := by
    by_cases h1 : Slice.len folds = 1#usize
    · refine ⟨whir.RS_DOMAIN_INITIAL_REDUCTION_FACTOR, by simp only [h1, ↓reduceIte], ?_⟩
      have : folds.val.length = 1 := by rw [← hfv, h1]; rfl
      simp [whir.RS_DOMAIN_INITIAL_REDUCTION_FACTOR, reductionOf, this]
    · refine ⟨whir.RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, by simp only [h1, ↓reduceIte], ?_⟩
      have : folds.val.length ≠ 1 := by
        intro hcon
        exact h1 (by scalar_tac)
      simp [whir.RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, reductionOf, this]
  obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_sub (Slice.len rates) 1#usize (by
    rw [hrv]; simp; omega)
  obtain ⟨i3, hi3, hi3v⟩ := vec_index rates i2 (by
    show i2.val < rates.val.length
    rw [hi2v, hrv]; simpa using hrne)
  obtain rfl : i3 = pr := by
    rw [hi2v, hrv] at hi3v
    simpa [hpr] using hi3v.symm
  obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_sub (Slice.len folds) 1#usize (by
    rw [hfv]; simp; omega)
  obtain ⟨i5, hi5, hi5v⟩ := vec_index folds i4 (by
    show i4.val < folds.val.length
    rw [hi4v, hfv]; simpa using hfne)
  obtain rfl : i5 = pf := by
    rw [hi4v, hfv] at hi5v
    simpa [hpf] using hi5v.symm
  obtain ⟨i6, hi6, hi6v⟩ := Multilinear.usize_add i3 i5 hsum
  obtain ⟨i7, hi7, hi7v⟩ := Multilinear.usize_sub i6 red (by rw [hi6v, hredv]; exact hred)
  obtain ⟨rates1, hr1, hr1v⟩ := Loops.vec_push rates i7 hrl
  have hmin := Keccak256Proofs.Hasher.usize_min whir.SUBSEQUENT_FOLDING_FACTOR remaining
  have h4 : whir.SUBSEQUENT_FOLDING_FACTOR.val = 4 := by simp [whir.SUBSEQUENT_FOLDING_FACTOR]
  simp only [show whir.SUBSEQUENT_FOLDING_FACTOR.val ≤ remaining.val by omega, ↓reduceIte] at hmin
  generalize whir.SUBSEQUENT_FOLDING_FACTOR = fold at hmin h4
  have hfoldv : fold.val = min 4 remaining.val := by omega
  obtain ⟨rem1, hrem1, hrem1v⟩ := Multilinear.usize_sub remaining fold (by omega)
  obtain ⟨folds1, hf1, hf1v⟩ := Loops.vec_push folds fold hfl
  rust_steps [vec_len folds, hredok, vec_len rates, hi2, hi3, hi4, hi5, hi6, hi7, hr1, hmin,
    hrem1, hf1]
  exact ⟨_, rfl, folds1, rates1, rem1, fold, i7, rfl, hf1v, hr1v, hfoldv,
    by rw [hi7v, hi6v, hredv], hrem1v⟩

/-- **`derive_config`'s loop** is the statement's `levelsFrom`: the folds and the rate exponents
it appends are those of the levels after the ones it holds. -/
theorem derive_config_loop_spec : ∀ (fuel : ℕ) (folds rates : alloc.vec.Vec Std.Usize)
    (remaining pf pr : Std.Usize), remaining.val ≤ fuel →
    folds.val[folds.val.length - 1]? = some pf → rates.val[rates.val.length - 1]? = some pr →
    reductionOf folds.val.length ≤ pf.val → 1 ≤ pf.val →
    pr.val + pf.val + remaining.val ≤ Usize.max →
    folds.val.length + remaining.val < Usize.max →
    rates.val.length + remaining.val < Usize.max →
    ∃ folds' rates' : alloc.vec.Vec Std.Usize,
      whir.derive_config_loop folds rates remaining = ok (folds', rates') ∧
      folds'.val.map (·.val) = folds.val.map (·.val) ++
        (Whir.levelsFrom fuel remaining.val pf.val pr.val (reductionOf folds.val.length)).map
          Prod.fst ∧
      rates'.val.map (·.val) = rates.val.map (·.val) ++
        (Whir.levelsFrom fuel remaining.val pf.val pr.val (reductionOf folds.val.length)).map
          Prod.snd := by
  intro fuel
  induction fuel with
  | zero =>
    intro folds rates remaining pf pr hfuel _ _ _ _ _ _ _
    refine ⟨folds, rates, ?_, by simp [Whir.levelsFrom], by simp [Whir.levelsFrom]⟩
    unfold whir.derive_config_loop
    exact Keccak256Proofs.Permutation.loop_done _ _ _
      (derive_config_body_done folds rates remaining (by omega))
  | succ fuel ih =>
    intro folds rates remaining pf pr hfuel hpf hpr hred hpf1 hsum hfl hrl
    by_cases h : remaining.val ≤ 5
    · refine ⟨folds, rates, ?_, by simp [Whir.levelsFrom, Whir.residualMaxLog, h],
        by simp [Whir.levelsFrom, Whir.residualMaxLog, h]⟩
      unfold whir.derive_config_loop
      exact Keccak256Proofs.Permutation.loop_done _ _ _
        (derive_config_body_done folds rates remaining h)
    · obtain ⟨r, hr, folds1, rates1, rem1, fold, rate, rfl, hf1, hr1, hfold, hrate, hrem1⟩ :=
        derive_config_body_cont folds rates remaining pf pr (by omega) hpf hpr (by omega)
          (by omega) (by omega) (by omega)
      have hlen1 : folds1.val.length = folds.val.length + 1 := by simp [hf1]
      have hfne : folds.val.length - 1 < folds.val.length := (List.getElem?_eq_some_iff.mp hpf).1
      have hred1 : reductionOf folds1.val.length = 1 := by
        rw [hlen1]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      obtain ⟨folds', rates', hloop, hfolds', hrates'⟩ := ih folds1 rates1 rem1 fold rate
        (by omega) (by simp [hf1]) (by simp [hr1]) (by omega) (by omega) (by omega)
        (by omega) (by simp [hr1]; omega)
      have hlev : Whir.levelsFrom (fuel + 1) remaining.val pf.val pr.val
          (reductionOf folds.val.length) =
          (fold.val, rate.val) :: Whir.levelsFrom fuel rem1.val fold.val rate.val 1 := by
        simp only [Whir.levelsFrom, Whir.residualMaxLog, h, ↓reduceIte, Whir.subsequentFold,
          Whir.subsequentReduction]
        rw [← hfold, ← hrate, ← hrem1]
      refine ⟨folds', rates', ?_, ?_, ?_⟩
      · unfold whir.derive_config_loop at hloop ⊢
        rw [Keccak256Proofs.Permutation.loop_cont _ _ _ hr]
        exact hloop
      · rw [hfolds', hred1, hf1, hlev]
        simp
      · rw [hrates', hred1, hr1, hlev]
        simp

/-- A list of pairs is its components zipped. -/
theorem zip_map_fst_snd {α β : Type} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

end Config

/-- **`derive_config`** is the statement's `Whir.ladder`: `Ok` with its levels, an error exactly
where it is `none`. -/
theorem derive_config_spec (log_n log_inv_rate : Std.Usize) :
    ∃ r, whir.derive_config log_n log_inv_rate = ok r ∧
      match r with
      | .Ok c => c.folds.length = c.log_inv_rates.length ∧ c.queries.length = c.folds.length ∧
          Whir.ladder log_n.val log_inv_rate.val =
            some (toLevels c.folds.val c.log_inv_rates.val c.queries.val)
      | .Err _ => Whir.ladder log_n.val log_inv_rate.val = none := by
  obtain ⟨o, ho, hov⟩ := whir_queries_spec log_n log_inv_rate
  unfold whir.derive_config
  rw [ho]
  by_cases hadm : Whir.Admissible log_n.val log_inv_rate.val
  swap
  · obtain rfl : o = none := by
      simpa [hadm] using hov
    refine ⟨.Err VerifierError.WhirShape, ?_, ?_⟩
    · simp only [Aeneas.Std.bind_ok, core.option.Option.ok_or, Multilinear.branch_err,
        Multilinear.from_residual_err]
    · simp [Whir.ladder, hadm]
  obtain ⟨queries, rfl, hq⟩ : ∃ q : Slice Std.Usize, o = some q ∧ q.val.map (·.val) =
      (Whir.queryTable.getD (log_inv_rate.val - 1) []).getD (log_n.val - Whir.minLogStack) [] := by
    simp only [hadm, ↓reduceIte] at hov
    cases o with
    | none => simp at hov
    | some q => exact ⟨q, rfl, by simpa using hov⟩
  obtain ⟨h16, h30, hr1, hr4⟩ : 16 ≤ log_n.val ∧ log_n.val ≤ 30 ∧ 1 ≤ log_inv_rate.val ∧
    log_inv_rate.val ≤ 4 := hadm
  have h6 : whir.INITIAL_FOLDING_FACTOR.val = 6 := by simp [whir.INITIAL_FOLDING_FACTOR]
  obtain ⟨remaining, hrem, hremv⟩ :=
    Multilinear.usize_sub log_n whir.INITIAL_FOLDING_FACTOR (by omega)
  simp only [Aeneas.Std.bind_ok, core.option.Option.ok_or, Multilinear.branch_ok]
  have hlift : ∀ s : Slice Std.Usize, (lift s : RustM (Slice Std.Usize)) = ok s := fun _ ↦ rfl
  have hinto : ∀ s : Slice Std.Usize, alloc.slice.Slice.into_vec s = ok s :=
    fun s ↦ Keccak256Proofs.bind_of_eq (v := s) rfl _
  let folds0 : Slice Std.Usize :=
    (Array.make 1#usize [whir.INITIAL_FOLDING_FACTOR] (by rfl)).to_slice
  let rates0 : Slice Std.Usize := (Array.make 1#usize [log_inv_rate] (by rfl)).to_slice
  have hf0v : folds0.val = [whir.INITIAL_FOLDING_FACTOR] := rfl
  have hr0v : rates0.val = [log_inv_rate] := rfl
  obtain ⟨folds, rates, hloop, hfolds, hrates⟩ := derive_config_loop_spec log_n.val folds0 rates0
    remaining whir.INITIAL_FOLDING_FACTOR log_inv_rate (by omega) (by simp [hf0v])
    (by simp [hr0v]) (by simp [hf0v, reductionOf]; omega) (by omega) (by scalar_tac)
    (by simp [hf0v]; scalar_tac) (by simp [hr0v]; scalar_tac)
  rust_steps [hlift _, hinto _, hlift _, hinto _, hrem, hloop, slice_len queries, vec_len folds]
  rw [hf0v] at hfolds hrates
  rw [hr0v] at hrates
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, h6, hremv,
    reductionOf, Nat.zero_add, ↓reduceIte] at hfolds hrates
  generalize hL : Whir.levelsFrom log_n.val (log_n.val - 6) 6 log_inv_rate.val 3 = L
    at hfolds hrates
  have hshape : Whir.ladderShape log_n.val log_inv_rate.val = (6, log_inv_rate.val) :: L := by
    rw [← hL]
    rfl
  have hfl : folds.val.length = L.length + 1 := by
    have := congrArg List.length hfolds
    simpa [Nat.add_comm] using this
  have hrl : rates.val.length = L.length + 1 := by
    have := congrArg List.length hrates
    simpa [Nat.add_comm] using this
  have hql : queries.val.length = ((Whir.queryTable.getD (log_inv_rate.val - 1) []).getD
      (log_n.val - Whir.minLogStack) []).length := by
    rw [← hq, List.length_map]
  have hlevels : toLevels folds.val rates.val queries.val =
      List.zipWith (fun (g : Nat × Nat) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level))
        (Whir.ladderShape log_n.val log_inv_rate.val)
        ((Whir.queryTable.getD (log_inv_rate.val - 1) []).getD
          (log_n.val - Whir.minLogStack) []) := by
    rw [toLevels, hfolds, hrates, hq, hshape]
    simp [zip_map_fst_snd]
  have hadm : Whir.Admissible log_n.val log_inv_rate.val := ⟨h16, h30, hr1, hr4⟩
  by_cases hlen : queries.len = Slice.len folds
  · have hlenv : queries.val.length = folds.val.length := by
      have := congrArg (·.val) hlen
      simpa using this
    refine ⟨.Ok ⟨rates, folds, queries⟩, ?_, ?_, hlenv, ?_⟩
    · simp only [Multilinear.require_true _ _ (decide_eq_true hlen), Aeneas.Std.bind_ok,
        Multilinear.branch_ok]
    · show folds.val.length = rates.val.length
      rw [hfl, hrl]
    · rw [hlevels]
      have hgeo : (Whir.ladderShape log_n.val log_inv_rate.val).length =
          ((Whir.queryTable.getD (log_inv_rate.val - 1) []).getD
            (log_n.val - Whir.minLogStack) []).length := by
        rw [hshape, ← hql, hlenv, hfl]
        rfl
      simp only [Whir.ladder, hadm, hgeo, ↓reduceIte]
  · have hlenv : queries.val.length ≠ folds.val.length := by
      intro hcon
      exact hlen (by scalar_tac)
    refine ⟨.Err VerifierError.QueryCountLadder, ?_, ?_⟩
    · simp only [Multilinear.require_false _ _ (decide_eq_false hlen), Aeneas.Std.bind_ok,
        Multilinear.branch_err, Multilinear.from_residual_err]
    · have hgeo : (Whir.ladderShape log_n.val log_inv_rate.val).length ≠
          ((Whir.queryTable.getD (log_inv_rate.val - 1) []).getD
            (log_n.val - Whir.minLogStack) []).length := by
        rw [hshape, ← hql, List.length_cons, ← hfl]
        exact fun h ↦ hlenv h.symm
      simp only [Whir.ladder, hadm, hgeo, ↓reduceIte]

/-- **`level_shapes`** is the statement's `Whir.ladder`, its parts owned. -/
theorem level_shapes_spec (log_n log_inv_rate : Std.Usize) :
    ∃ r, whir.level_shapes log_n log_inv_rate = ok r ∧
      match r with
      | .Ok (folds, rates, queries) => folds.length = rates.length ∧
          queries.length = folds.length ∧
          Whir.ladder log_n.val log_inv_rate.val = some (toLevels folds.val rates.val queries.val)
      | .Err _ => Whir.ladder log_n.val log_inv_rate.val = none := by
  obtain ⟨r, hr, hpost⟩ := derive_config_spec log_n log_inv_rate
  unfold whir.level_shapes
  cases r with
  | Ok c =>
    obtain ⟨hlen, hqlen, hladder⟩ := hpost
    obtain ⟨v, hv, hvv⟩ := to_vec core.Usize.Insts.CoreCloneClone (fun _ ↦ rfl) c.queries
    rust_steps [hr, Multilinear.branch_ok c, hv]
    refine ⟨_, rfl, hlen, ?_, ?_⟩
    · show v.val.length = c.folds.val.length
      rw [hvv]
      exact hqlen
    · show _ = some (toLevels c.folds.val c.log_inv_rates.val v.val)
      rw [hvv]
      exact hladder
  | Err e =>
    rust_steps [hr, Multilinear.branch_err e]
    exact ⟨.Err e, Multilinear.from_residual_err _ e, hpost⟩

/-- What every ladder the statement admits satisfies: the window, level 0's fold and rate, and
the bounds the Rust's arithmetic stays within. -/
structure LadderFacts (logN rate : Nat) (config : List Whir.Level) : Prop where
  window : 16 ≤ logN ∧ logN ≤ 30 ∧ 1 ≤ rate ∧ rate ≤ 4
  head : ∃ queries rest, config = ⟨6, rate, queries⟩ :: rest
  length_le : config.length ≤ 6
  level : ∀ lv ∈ config, 1 ≤ lv.fold ∧ lv.fold ≤ 6 ∧ 1 ≤ lv.logInvRate ∧ lv.logInvRate ≤ 19 ∧
    1 ≤ lv.queries ∧ lv.queries ≤ 226
  folds_le : (config.map (·.fold)).sum ≤ logN
  residual : logN - (config.map (·.fold)).sum ≤ 5

namespace Config

/-- The facts of `LadderFacts` past the window, as a check. -/
def factsOk (logN rate : Nat) (config : List Whir.Level) : Bool :=
  (match config with
    | lv :: _ => lv.fold == 6 && lv.logInvRate == rate
    | [] => false) &&
  decide (config.length ≤ 6) &&
  config.all (fun lv ↦ decide (1 ≤ lv.fold ∧ lv.fold ≤ 6 ∧ 1 ≤ lv.logInvRate ∧
    lv.logInvRate ≤ 19 ∧ 1 ≤ lv.queries ∧ lv.queries ≤ 226)) &&
  decide ((config.map (·.fold)).sum ≤ logN) && decide (logN - (config.map (·.fold)).sum ≤ 5)

/-- The check holds of each of the 60 ladders of the admitted window. -/
theorem factsOk_ladder : ∀ μ ∈ List.range 15, ∀ r ∈ List.range 4,
    Option.map (factsOk (μ + 16) (r + 1)) (Whir.ladder (μ + 16) (r + 1)) = some true := by
  decide +kernel

end Config

theorem ladder_facts {logN rate : Nat} {config : List Whir.Level}
    (h : Whir.ladder logN rate = some config) : LadderFacts logN rate config := by
  have hadm : Whir.Admissible logN rate := by
    by_contra hcon
    simp [Whir.ladder, hcon] at h
  obtain ⟨h16, h30, hr1, hr4⟩ : 16 ≤ logN ∧ logN ≤ 30 ∧ 1 ≤ rate ∧ rate ≤ 4 := hadm
  have hok : factsOk logN rate config = true := by
    have := factsOk_ladder (logN - 16) (List.mem_range.mpr (by omega)) (rate - 1)
      (List.mem_range.mpr (by omega))
    rw [show logN - 16 + 16 = logN by omega, show rate - 1 + 1 = rate by omega, h] at this
    simpa using this
  simp only [factsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hhead, hlen⟩, hlevel⟩, hle⟩, hres⟩ := hok
  refine ⟨⟨h16, h30, hr1, hr4⟩, ?_, hlen, hlevel, hle, hres⟩
  cases config with
  | nil => simp at hhead
  | cons lv rest =>
    obtain ⟨fold, logInvRate, queries⟩ := lv
    simp only [Bool.and_eq_true, beq_iff_eq] at hhead
    obtain ⟨rfl, rfl⟩ := hhead
    exact ⟨queries, rest, rfl⟩

end VerifierProofs.Whir
