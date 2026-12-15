import VerifierProofs.Layout.Tables
import VerifierProofs.Layout.Flush
import VerifierProofs.Layout.Fits
import VerifierProofs.Layout.Kappas

/-!
# `build_layout`: the pieces of the layout, put together

`build_layout`'s checks and its pieces, each against the statement's (`Fits.lean` holds what is
said of the statement's layout alone).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Library

/-- `(lo..=hi).contains(&x)` on `u64`s. -/
theorem u64_contains (lo hi x : Std.U64) :
    ∃ ri, core.ops.range.RangeInclusive.new lo hi = ok ri ∧
      core.ops.range.RangeInclusive.contains core.U64.Insts.CoreCmpPartialOrdU64
        core.U64.Insts.CoreCmpPartialOrdU64 core.U64.Insts.CoreCmpPartialOrdU64 ri x =
          ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  refine ⟨_, rfl, ?_⟩
  simp [core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd, Nat.compare_eq_ite_lt]
  split_ifs <;> simp_all <;> omega

/-- `(lo..=hi).contains(&x)` on `usize`s. -/
theorem usize_contains (lo hi x : Std.Usize) :
    ∃ ri, core.ops.range.RangeInclusive.new lo hi = ok ri ∧
      core.ops.range.RangeInclusive.contains core.Usize.Insts.CoreCmpPartialOrdUsize
        core.Usize.Insts.CoreCmpPartialOrdUsize core.Usize.Insts.CoreCmpPartialOrdUsize ri x =
          ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  refine ⟨_, rfl, ?_⟩
  simp [core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Nat.compare_eq_ite_lt]
  split_ifs <;> simp_all <;> omega

/-- A small `u64` as a `usize`: the same value. -/
theorem u64_as_usize (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y : Std.Usize, lift (UScalar.cast .Usize x) = ok y ∧ y.val = x.val := by
  refine ⟨UScalar.cast .Usize x, rfl, ?_⟩
  have hle : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> omega)
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

theorem MAX_LOG_BYTECODE_eq : layout.MAX_LOG_BYTECODE = 30#usize := by
  unfold layout.MAX_LOG_BYTECODE; rfl

theorem BUS_BITS_four : layout.BUS_BITS = 4#usize := by unfold layout.BUS_BITS; rfl

theorem MIN_LOG_MEMORY_eq : layout.MIN_LOG_MEMORY = 1#usize := by
  unfold layout.MIN_LOG_MEMORY; rfl

theorem MAX_LOG_MEMORY_eq : layout.MAX_LOG_MEMORY = 30#usize := by
  unfold layout.MAX_LOG_MEMORY; rfl

/-- **`build_layout`'s checks past the memory window**: the rows within `2^30`, the bytecode's
log-length within `BUS_BITS ..= MAX_LOG_BYTECODE + BUS_BITS`. -/
theorem sizes_check (b : Bool) (table_rows : Slice Std.U64) (val : Std.Usize) :
    (if b then do
        let b2 ← layout.rows_fit table_rows
        if b2 then do
          let _ ← layout.MAX_LOG_BYTECODE + layout.BUS_BITS
          let i4 ← lift (Std.Usize.wrapping_add layout.MAX_LOG_BYTECODE layout.BUS_BITS)
          let ri1 ← core.ops.range.RangeInclusive.new layout.BUS_BITS i4
          core.ops.range.RangeInclusive.contains core.Usize.Insts.CoreCmpPartialOrdUsize
            core.Usize.Insts.CoreCmpPartialOrdUsize core.Usize.Insts.CoreCmpPartialOrdUsize ri1 val
        else ok false
      else ok false) =
      ok (b && ((table_rows.val.map (·.val)).all (· ≤ 2 ^ 30) &&
        decide (4 ≤ val.val ∧ val.val ≤ 34))) := by
  cases b
  · rfl
  refine (bind_of_eq (rows_fit_spec table_rows) _).trans ?_
  cases (table_rows.val.map (·.val)).all (· ≤ 2 ^ 30)
  · rfl
  rw [MAX_LOG_BYTECODE_eq, BUS_BITS_four]
  simp only [↓reduceIte]
  have hs : 30#usize + 4#usize = ok 34#usize := KeccakGkr.usize_ok_of_val _ (by step*)
  have hw : (Std.Usize.wrapping_add 30#usize 4#usize).val = 34 := by
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (34#usize : Std.Usize).hSize
  obtain ⟨ri, hri, hc⟩ := usize_contains 4#usize (Std.Usize.wrapping_add 30#usize 4#usize) val
  rw [hw] at hc
  exact (bind_of_eq hs _).trans ((bind_of_eq (lift_eq _) _).trans ((bind_of_eq hri _).trans hc))

/-- Each table of a list standing for the statement's stands for it as the bus reads it. -/
theorem tables_rep {ts : List layout.Table} {Ts : List Table} (h : List.Forall₂ TableFull ts Ts)
    (hT : ∀ T ∈ Ts, T ∈ tables) : List.Forall₂ Bus.TableRep ts Ts := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    exact .cons (hd.rep (hT _ List.mem_cons_self)) (ih fun T hm ↦ hT T (List.mem_cons_of_mem _ hm))

/-- **`build_layout`** returns the statement's `buildLayout`: `Layout.lean`'s
`build_layout_spec`. -/
theorem build_layout_full (bytecode1 : bytecode.Bytecode) (words : List K)
    (log_memory : Std.U64) (table_rows : Slice Std.U64)
    (hwords : bytecode1.len.val = words.length) (hrows : table_rows.length = tables.length) :
    ∃ r, layout.build_layout bytecode1 log_memory table_rows = ok r ∧
      match buildLayout words log_memory.val (table_rows.val.map (·.val)) with
      | some L => ∃ l, r = .Ok l ∧ l.bytecode = bytecode1 ∧ LayoutFull l L ∧ Bus.LayoutFits L
      | none => ∃ e, r = .Err e := by
  have hrows6 : table_rows.length = 6 := hrows
  obtain ⟨i1, hi1, hi1v⟩ := usize_as_u64 bytecode1.len
  obtain ⟨r0, hr0, hr0v⟩ := Multilinear.log2_strict_spec i1
  rw [hi1v, hwords] at hr0v
  obtain ⟨i2, hi2, hi2v⟩ := usize_as_u64 layout.MIN_LOG_MEMORY
  obtain ⟨i3, hi3, hi3v⟩ := usize_as_u64 layout.MAX_LOG_MEMORY
  obtain ⟨ri, hri, hb⟩ := u64_contains i2 i3 log_memory
  rw [hi2v, hi3v, MIN_LOG_MEMORY_eq, MAX_LOG_MEMORY_eq] at hb
  unfold layout.build_layout
  rust_steps [(rfl : bytecode.Bytecode.impl.len bytecode1 = ok bytecode1.len), hi1, hr0]
  cases hlog : log2Strict words.length with
  | none =>
    rw [hlog] at hr0v
    subst hr0v
    refine ⟨.Err .NotPowerOfTwo, (bind_of_eq (Multilinear.branch_err _) _).trans
      (Multilinear.from_residual_err _ _), ?_⟩
    rw [buildLayout_none _ _ hlog]
    exact ⟨_, rfl⟩
  | some k =>
    rw [hlog] at hr0v
    obtain ⟨val, rfl, hval⟩ := hr0v
    rust_steps [Multilinear.branch_ok val, hi2, hi3, hri, hb, sizes_check _ table_rows val]
    have hlenN : (table_rows.val.map (·.val)).length = tables.length := by
      rw [List.length_map]
      exact hrows
    have hcond : (busBits ≤ k ∧ minLogMem ≤ log_memory.val ∧ log_memory.val ≤ maxLogMem ∧
        (table_rows.val.map (·.val)).all (· ≤ 2 ^ 30) = true ∧ k - busBits ≤ 30 ∧
        (table_rows.val.map (·.val)).length = tables.length) ↔
        (decide ((1#usize : Std.Usize).val ≤ log_memory.val ∧
            log_memory.val ≤ (30#usize : Std.Usize).val) &&
          ((table_rows.val.map (·.val)).all (· ≤ 2 ^ 30) &&
            decide (4 ≤ val.val ∧ val.val ≤ 34))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, busBits, minLogMem, maxLogMem, hval,
        UScalar.ofNatCore_val_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, -⟩
        exact ⟨⟨h2, h3⟩, h4, by omega, by omega⟩
      · rintro ⟨⟨h2, h3⟩, h4, h5, h6⟩
        exact ⟨by omega, h2, h3, h4, by omega, hlenN⟩
    by_cases hB : (decide ((1#usize : Std.Usize).val ≤ log_memory.val ∧
        log_memory.val ≤ (30#usize : Std.Usize).val) &&
      ((table_rows.val.map (·.val)).all (· ≤ 2 ^ 30) &&
        decide (4 ≤ val.val ∧ val.val ≤ 34))) = true
    swap
    · refine ⟨.Err _, (bind_of_eq (Multilinear.require_false _ _ (by simpa using hB)) _).trans
        ((bind_of_eq (Multilinear.branch_err _) _).trans (Multilinear.from_residual_err _ _)), ?_⟩
      rw [buildLayout_err hlog (mt hcond.mp hB)]
      exact ⟨_, rfl⟩
    obtain ⟨hbus, hmin, hmax, hall, hlb30, -⟩ := hcond.mpr hB
    simp only [busBits, minLogMem, maxLogMem] at hbus hmin hmax hlb30
    have hNle : ∀ n ∈ table_rows.val.map (·.val), n ≤ 2 ^ 30 := by simpa using hall
    obtain ⟨lb, hlb, hlbv⟩ := Multilinear.usize_sub val layout.BUS_BITS (by
      rw [BUS_BITS_four]
      show 4 ≤ val.val
      omega)
    replace hlbv : lb.val = k - 4 := by
      rw [hlbv, BUS_BITS_four, hval]
      rfl
    obtain ⟨lm, hlm, hlmv⟩ := u64_as_usize log_memory (by omega)
    obtain ⟨tlh, htlh, htlhv⟩ := table_log_heights_spec table_rows hrows6
    obtain ⟨ts, hts, htsr⟩ := tables_spec
    have htlhLen : (tlh : Slice Std.Usize).length = 6 := by
      have := congrArg List.length htlhv
      rw [List.length_map] at this
      rw [show (tlh : Slice Std.Usize).length = tlh.val.length from rfl, this]
      simp [tableLogFloors, hrows6]
    have hHle : ∀ h ∈ tlh.val.map (·.val), h ≤ 30 := by
      rw [htlhv]
      intro h hh
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
      have hil := hi
      rw [List.length_zipWith] at hil
      simp only [List.getElem_zipWith]
      have hr := log2Ceil_le (hNle _ (List.getElem_mem (l := table_rows.val.map (·.val)) (n := i) (by omega)))
      have hf : tableLogFloors[i]'(by omega) ≤ 9 :=
        (by decide : ∀ f ∈ tableLogFloors, f ≤ 9) _ (List.getElem_mem _)
      exact max_le hr (by omega)
    obtain ⟨push, pull, count, hside, hpush, hpull, hcount⟩ :=
      table_side_blocks_spec ts tlh table_rows htsr htlhLen hrows6
    rw [htlhv] at hpush hpull hcount
    obtain ⟨ks, hks, hksteps, hkdepth⟩ := keccak_shape_spec tlh (by omega)
    obtain ⟨kappas, hkappas, hkappasv⟩ := column_kappas_spec ts lm lb tlh htsr htlhLen (by
      intro h hh
      have := hHle h.val (List.mem_map_of_mem hh)
      omega)
    rw [hlmv, hlbv] at hkappasv
    have hKle := kappas_le (lm := log_memory.val) (lb := k - 4) hmax hlb30 hHle
    have hKlen := columnKappas_length log_memory.val (k - 4) (tlh.val.map (·.val))
    have hk64 : ∀ x ∈ kappas.val, x.val < 64 := by
      intro x hx
      have := hKle x.val (by rw [← hkappasv]; exact List.mem_map_of_mem hx)
      omega
    have hlenK : (kappas : Slice Std.Usize).length =
        (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val))).length := by
      rw [← hkappasv, List.length_map]
    have hplaced := placedWords_le hKle
    rw [hKlen] at hplaced
    obtain ⟨offsets, stack_log, lanes, hstack, hoff, hstacklog, hlanes⟩ :=
      stack_spec kappas hk64 (by rw [hkappasv]; omega)
    rw [hkappasv, hlenK] at hoff hstacklog
    rw [hkappasv] at hlanes
    have hq : offsetAt (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val))) 5 ≤ _ :=
      offsetAt_le _ (by rw [hKlen]; omega) (by decide)
    obtain ⟨pl, hpl, hplv⟩ := placements_spec kappas offsets (Slice.new _) (by simp)
      (fun c ↦ if isBlock c then
        some (offsetAt (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val))) c) else none)
      (by rw [hlenK]; exact hoff)
      (offsetAt (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val))) 5)
      (by rw [hlenK, hKlen]; omega) (by simp [isBlock, slotOf]) hk64 (by
        intro c slot hc hslot
        rw [hkappasv]
        have hs := slotOf_lt hslot
        have hpow : 2 ^ (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val))).getD c 0 ≤
            2 ^ 36 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          rw [List.getD_eq_getElem?_getD]
          cases hi : (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val)))[c]? with
          | none => simp
          | some x => exact hKle x (List.mem_of_getElem? hi)
        have := Nat.mul_le_mul (show slot ≤ 63 by omega) hpow
        omega)
    rw [hkappasv] at hplv
    rust_steps [Multilinear.require_true _ _ hB, Multilinear.branch_ok (), hlb, hlm, htlh, hts,
      Library.vec_deref ts, Library.vec_deref tlh, hside, hks, hkappas,
      Library.vec_deref kappas, hstack, Library.vec_len kappas, Whir.with_capacity_ok _ _, hpl]
    refine ⟨_, rfl, ?_⟩
    rw [buildLayout_ok hlog (hcond.mpr hB)]
    have hpo := placementsOf_eq (columnKappas log_memory.val (k - 4) (tlh.val.map (·.val)))
    refine ⟨_, rfl, rfl, ?_, layoutFits (by rw [List.length_map]; exact hrows6) hNle hmax hlb30
      rfl rfl rfl rfl⟩
    exact {
      logMemory := hlmv.symm
      logBytecode := hlbv.symm
      push := hpush
      pull := hpull
      count := hcount
      stackLog := by
        show (placementsOf (columnKappas log_memory.val (k - busBits) _)).2.1 = stack_log.val
        rw [← htlhv, show k - busBits = k - 4 from rfl, hpo, hstacklog]
      tables := tables_rep htsr fun _ h ↦ h
      placements := by
        show (placementsOf (columnKappas log_memory.val (k - busBits) _)).1 = _
        rw [← htlhv, show k - busBits = k - 4 from rfl, hpo, hplv]
      stackLanes := by
        show (placementsOf (columnKappas log_memory.val (k - busBits) _)).2.2 = lanes.val
        rw [← htlhv, show k - busBits = k - 4 from rfl, hpo, hlanes, hstacklog]
      tableLogHeights := htlhv.symm
      keccakLogSteps := by
        rw [hksteps]
        show _ = (List.zipWith _ _ _).getD opKeccak 0
        rw [htlhv]
      keccakDepth := by rw [hkdepth]; rfl }

end VerifierProofs.Layout
