import VerifierProofs.Layout.Blocks
import VerifierProofs.Bus.Table
import VerifierProofs.Bus.Layout

/-!
# `stack`: the stacked columns' offsets, the stack's log-size and its committed lanes

`committed_lanes` and `stack` (after `patches/pre/19-layout-stack-by-index.patch`, which keeps the
offsets in a vector indexed by the column in place of a `BTreeMap`) against the statement's
`committedLanes` and the stack `placementsOf` builds.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

/-! ## `committed_lanes` -/

/-- Rounding a quotient up: one more when there is a remainder. -/
theorem div_ceil_eq (x y : ℕ) (hy : 0 < y) :
    (x + y - 1) / y = x / y + if 0 < x % y then 1 else 0 := by
  have hx := Nat.div_add_mod x y
  have hlt := Nat.mod_lt x hy
  split_ifs with h
  · refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.add_mul, Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (x / y)]
      omega
  · refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.add_zero, Nat.mul_comm]
      omega
    · rw [Nat.add_zero, Nat.add_mul, Nat.mul_comm (x / y)]
      omega

theorem INITIAL_FOLDING_FACTOR_val : whir.INITIAL_FOLDING_FACTOR.val = Whir.initialFold := by
  unfold whir.INITIAL_FOLDING_FACTOR
  rfl

/-- **`committed_lanes`**: the statement's `committedLanes`, for a stack that is at least a
level-0 leaf, whose lane size the Rust shifts `1u64` by, and whose lanes a `usize` counts. -/
theorem committed_lanes_spec (placed : Std.U64) (stack_log : Std.Usize)
    (hmin : Whir.initialFold ≤ stack_log.val) (hmax : stack_log.val - Whir.initialFold < 64)
    (hlanes : committedLanes placed.val stack_log.val ≤ 64) :
    ∃ lanes, layout.committed_lanes placed stack_log = ok lanes ∧
      lanes.val = committedLanes placed.val stack_log.val := by
  obtain ⟨i, hi, hiv⟩ := Multilinear.usize_sub stack_log whir.INITIAL_FOLDING_FACTOR
    (by rw [INITIAL_FOLDING_FACTOR_val]; exact hmin)
  have hiv' : i.val = stack_log.val - Whir.initialFold := by
    rw [← INITIAL_FOLDING_FACTOR_val]
    exact hiv
  obtain ⟨lane, hlane, hlanev⟩ := Multilinear.u64_shl_one i (by omega)
  have hpos : 0 < lane.val := by rw [hlanev]; positivity
  have hceil := div_ceil_eq placed.val lane.val hpos
  have hdef : committedLanes placed.val stack_log.val = (placed.val + lane.val - 1) / lane.val := by
    rw [committedLanes, hlanev, hiv']
  rw [hdef] at hlanes ⊢
  have hdiv : core.num.U64.div_ceil placed lane ⦃ r =>
      r.val = (placed.val + lane.val - 1) / lane.val ⦄ := by
    unfold core.num.U64.div_ceil
    step*
    have hrem : ¬ 0 < placed.val % lane.val := by scalar_tac
    rw [hceil, d_post, ite_eq_right_of_eq_false _ _ (eq_false hrem), Nat.add_zero]
  obtain ⟨r, hr, hrv⟩ := WP.spec_imp_exists hdiv
  refine ⟨UScalar.cast .Usize r, ?_, ?_⟩
  · unfold layout.committed_lanes
    exact (bind_of_eq hi _).trans ((bind_of_eq hlane _).trans ((bind_of_eq hr _).trans rfl))
  · rw [← hrv]
    have h64 : r.val ≤ 64 := by omega
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .Usize r (by scalar_tac)

/-! ## `stack`'s loops -/

/-- The first `i + 1` items: the first `i`, then item `i`. -/
theorem take_succ_of_getElem? {α : Type} (l : List α) (i : ℕ) (x : α) (h : l[i]? = some x) :
    l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-- **`stack`'s first loop**: the log-size of each stacked column. -/
theorem stack_kappas (kappas : Slice Std.Usize) (blocks init : alloc.vec.Vec Std.Usize)
    (hinit : init.val = []) (hb : ∀ b ∈ blocks.val, b.val < kappas.length) :
    ∃ r, layout.stack_loop0 { start := 0#usize, «end» := Slice.len blocks } kappas blocks init =
        ok r ∧
      r.val.map (·.val) = blocks.val.map fun b ↦ (kappas.val.map (·.val)).getD b.val 0 := by
  unfold layout.stack_loop0
  refine Loops.range_loop _ (Slice.len blocks)
    (fun i (acc : alloc.vec.Vec Std.Usize) ↦ acc.val.map (·.val) =
      (blocks.val.take i).map fun b ↦ (kappas.val.map (·.val)).getD b.val 0) _ ?_ ?_
    0#usize init (by scalar_tac) (by simp [hinit])
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simpa using hi.ge)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len blocks) hi
    obtain ⟨b, hbi, hbv⟩ := Library.vec_index blocks i (by simpa using hi)
    obtain ⟨k, hk, hkv⟩ := Library.slice_index kappas b (hb b (List.mem_of_getElem? hbv))
    have hlen : acc.val.length = i.val := by
      have := congrArg List.length hinv
      rw [List.length_map, List.length_map, List.length_take] at this
      rw [this]
      exact min_eq_left (by simpa using hi.le)
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc k (by
      show acc.val.length < _
      scalar_tac)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · unfold layout.stack_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hbi _).trans ((bind_of_eq hk _).trans
        ((bind_of_eq hpush _).trans rfl)))
    · rw [hacc', hi', take_succ_of_getElem? _ _ _ hbv, List.map_append, List.map_append, hinv]
      simp [hkv]

/-- **`stack`'s second loop**: the words the stacked columns hold together. The Rust shifts
`1u64` by each log-size and adds in a `u64`. -/
theorem stack_placed (sizes : alloc.vec.Vec Std.Usize) (hs : ∀ k ∈ sizes.val, k.val < 64)
    (hsum : (sizes.val.map fun k ↦ 2 ^ k.val).sum < 2 ^ 64) :
    ∃ r, layout.stack_loop1 { start := 0#usize, «end» := Slice.len sizes } sizes 0#u64 = ok r ∧
      r.val = (sizes.val.map fun k ↦ 2 ^ k.val).sum := by
  unfold layout.stack_loop1
  refine Loops.range_loop _ (Slice.len sizes)
    (fun i (acc : Std.U64) ↦ acc.val = ((sizes.val.map fun k ↦ 2 ^ k.val).take i).sum) _ ?_ ?_
    0#usize 0#u64 (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simpa using hi.ge)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len sizes) hi
    obtain ⟨k, hk, hkv⟩ := Library.vec_index sizes i (by simpa using hi)
    obtain ⟨p, hp, hpv⟩ := Multilinear.u64_shl_one k (hs k (List.mem_of_getElem? hkv))
    have hstep := Bus.sum_take_succ (sizes.val.map fun k ↦ 2 ^ k.val) i.val (2 ^ k.val)
      (by simp [hkv])
    have hle := Bus.sum_take_le (sizes.val.map fun k ↦ 2 ^ k.val) (i.val + 1)
    obtain ⟨acc', hadd, hacc'⟩ := Multilinear.u64_add acc p (by omega)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · unfold layout.stack_loop1.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans ((bind_of_eq hp _).trans
        ((bind_of_eq hadd _).trans rfl)))
    · rw [hacc', hi', hstep, hinv, hpv]

/-- **`stack`'s third loop**: each stacked column's offset at the column, `None` at the others. -/
theorem stack_place (blocks : alloc.vec.Vec Std.Usize) (block_offsets : alloc.vec.Vec Std.U64)
    (offsets : alloc.vec.Vec (Option Std.U64)) (n : ℕ) (hinit : offsets.val = List.replicate n none)
    (hlen : block_offsets.length = blocks.length) (hb : ∀ b ∈ blocks.val, b.val < n)
    (hnodup : (blocks.val.map (·.val)).Nodup) :
    ∃ r, layout.stack_loop2 { start := 0#usize, «end» := Slice.len blocks } blocks block_offsets
        offsets = ok r ∧
      r.val.map (Option.map (·.val)) = (List.range n).map fun c ↦
        if c ∈ blocks.val.map (·.val) then
          some ((block_offsets.val.map (·.val)).getD ((blocks.val.map (·.val)).idxOf c) 0)
        else none := by
  unfold layout.stack_loop2
  refine Loops.range_loop _ (Slice.len blocks)
    (fun i (acc : alloc.vec.Vec (Option Std.U64)) ↦
      acc.val.map (Option.map (·.val)) = (List.range n).map fun c ↦
        if c ∈ (blocks.val.map (·.val)).take i then
          some ((block_offsets.val.map (·.val)).getD ((blocks.val.map (·.val)).idxOf c) 0)
        else none) _ ?_ ?_ 0#usize offsets (by scalar_tac) (by simp [hinit])
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simpa using hi.ge)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len blocks) hi
    have hilen : i.val < blocks.val.length := by simpa using hi
    obtain ⟨x, hx, hxv⟩ := Library.vec_index block_offsets i (by rw [hlen]; exact hilen)
    obtain ⟨b, hbi, hbv⟩ := Library.vec_index blocks i hilen
    have hbn : b.val < n := hb b (List.mem_of_getElem? hbv)
    have hacclen : acc.val.length = n := by
      have := congrArg List.length hinv
      simpa using this
    obtain ⟨old, back, hmut, -, hback⟩ := Library.vec_index_mut acc b (by
      show b.val < acc.val.length
      omega)
    refine ⟨i', back (some x), hi', ?_, ?_⟩
    · unfold layout.stack_loop2.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq hbi _).trans
        ((bind_of_eq hmut _).trans rfl)))
    · have hBi : (blocks.val.map (·.val))[i.val]? = some b.val := by simp [hbv]
      have hidx : (blocks.val.map (·.val)).idxOf b.val = i.val := by
        have hlt : i.val < (blocks.val.map (·.val)).length := by simpa using hilen
        have hget : (blocks.val.map (·.val))[i.val] = b.val := by
          rw [List.getElem?_eq_getElem hlt] at hBi
          exact Option.some.inj hBi
        rw [← hget]
        exact hnodup.idxOf_getElem _ _
      show (back (some x)).val.map _ = _
      rw [hback, List.map_set, hinv, hi', take_succ_of_getElem? _ _ _ hBi]
      refine List.ext_getElem (by simp) fun c h1 h2 ↦ ?_
      have hc : c < n := by simpa using h2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range, List.mem_append,
        List.mem_singleton]
      by_cases hcb : b.val = c
      · subst hcb
        simp [hidx, hxv]
      · have hcb' : ¬ c = b.val := fun h ↦ hcb h.symm
        simp [hcb, hcb']

/-! ## `stack` -/

/-- The columns with a block of their own in the stack, among the first `n`. -/
def blockCols (n : ℕ) : List ℕ := (List.range n).filter isBlock

theorem mem_blockCols {n c : ℕ} : c ∈ blockCols n ↔ c < n ∧ isBlock c = true := by
  simp [blockCols]

theorem blockCols_nodup (n : ℕ) : (blockCols n).Nodup := List.nodup_range.filter _

/-- The stacked columns' words together: the sum of `2^κ` over the stacked columns. -/
def placedWords (K : List ℕ) : ℕ := ((blockCols K.length).map fun c ↦ 2 ^ K.getD c 0).sum

/-- `Option<u64>::clone`: the same option. -/
theorem option_u64_clone (x : Option Std.U64) :
    (core.option.Option.Insts.CoreCloneClone core.U64.Insts.CoreCloneClone).clone x = ok x := by
  cases x with
  | none => rfl
  | some v =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone]
    exact Aeneas.Std.bind_ok _ _

/-- **`stack`**: at each stacked column its offset in the statement's `stackOffsets` of the
stacked columns' log-sizes and `None` at the others, the stack's log-size and its committed
lanes. The Rust shifts `1u64` by each log-size and adds the stacked columns up in a `u64`. -/
theorem stack_spec (kappas : Slice Std.Usize) (hk : ∀ k ∈ kappas.val, k.val < 64)
    (hsum : placedWords (kappas.val.map (·.val)) < 2 ^ 64) :
    ∃ offsets stack_log lanes, layout.stack kappas = ok (offsets, stack_log, lanes) ∧
      offsets.val.map (Option.map (·.val)) = (List.range kappas.length).map (fun c ↦
        if isBlock c then
          some ((stackOffsets ((blockCols kappas.length).map
            ((kappas.val.map (·.val)).getD · 0))).1.getD ((blockCols kappas.length).idxOf c) 0)
        else none) ∧
      stack_log.val = max Whir.minLogStack (stackOffsets ((blockCols kappas.length).map
        ((kappas.val.map (·.val)).getD · 0))).2 ∧
      lanes.val = committedLanes (placedWords (kappas.val.map (·.val))) stack_log.val := by
  have hKlen : (kappas.val.map (·.val)).length = kappas.length := by simp [Slice.length]
  obtain ⟨blocks, hblocks, hblocksv⟩ := stacked_blocks_spec (Slice.len kappas)
  have hblocksv' : blocks.val.map (·.val) = blockCols kappas.length := hblocksv
  have hmem : ∀ b ∈ blocks.val, b.val < kappas.length := fun b hb ↦
    (mem_blockCols.mp (hblocksv' ▸ List.mem_map_of_mem hb)).1
  obtain ⟨sizes, hsizes, hsizesv⟩ := stack_kappas kappas blocks (Slice.new Std.Usize) rfl hmem
  have hsizesv' : sizes.val.map (·.val) =
      (blockCols kappas.length).map ((kappas.val.map (·.val)).getD · 0) := by
    rw [hsizesv, ← hblocksv', List.map_map]
    rfl
  have hsizes64 : ∀ s ∈ sizes.val, s.val < 64 := by
    intro s hs
    have : s.val ∈ sizes.val.map (·.val) := List.mem_map_of_mem hs
    rw [hsizesv] at this
    obtain ⟨b, hb, hbs⟩ := List.mem_map.mp this
    have hlt := hmem b hb
    rw [← hbs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by exact hlt)]
    exact hk _ (List.getElem_mem _)
  have hsum' : (sizes.val.map fun s ↦ 2 ^ s.val).sum = placedWords (kappas.val.map (·.val)) := by
    have : (sizes.val.map fun s ↦ 2 ^ s.val) = (sizes.val.map (·.val)).map (2 ^ ·) := by
      rw [List.map_map]
      rfl
    rw [this, hsizesv', placedWords, hKlen, List.map_map]
    rfl
  obtain ⟨block_offsets, total_log, hoff, hoffv⟩ := Multilinear.stack_offsets_spec sizes hsizes64
    (by rw [hsum']; exact hsum)
  rw [hsizesv'] at hoffv
  have hoff1 := congrArg Prod.fst hoffv
  have hoff2 := congrArg Prod.snd hoffv
  simp only at hoff1 hoff2
  obtain ⟨stack_log, hlog, hlogv⟩ := usize_max layout.MIN_STACKED_LOG total_log
  have hlogv' : stack_log.val = max Whir.minLogStack total_log.val := by
    rw [hlogv, MIN_STACKED_LOG_eq]
    rfl
  obtain ⟨placed, hplaced, hplacedv⟩ := stack_placed sizes hsizes64 (by rw [hsum']; exact hsum)
  rw [hsum'] at hplacedv
  obtain ⟨offsets0, hoffsets0, hoffsets0v⟩ := Library.from_elem
    (core.option.Option.Insts.CoreCloneClone core.U64.Insts.CoreCloneClone) option_u64_clone
    none (Slice.len kappas)
  have hbolen : block_offsets.length = blocks.length := by
    have h1 := congrArg List.length hoff1
    have h2 := congrArg List.length hblocksv'
    rw [Bus.stackOffsets_length] at h1
    simp only [List.length_map] at h1 h2
    show block_offsets.val.length = blocks.val.length
    omega
  obtain ⟨offsets, hoffsets, hoffsetsv⟩ := stack_place blocks block_offsets offsets0
    kappas.length hoffsets0v hbolen hmem (hblocksv' ▸ blockCols_nodup _)
  have hdepth : total_log.val = log2Ceil (placedWords (kappas.val.map (·.val))) := by
    rw [hoff2, Bus.stackOffsets_depth, placedWords, hKlen, List.map_map]
    rfl
  have hfit : placed.val ≤ 2 ^ stack_log.val := by
    rw [hplacedv]
    refine (Bus.le_two_pow_log2Ceil _).trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [hlogv', hdepth]
    exact le_max_right _ _
  have hmin : Whir.initialFold ≤ stack_log.val := by
    rw [hlogv']
    exact le_trans (by decide) (le_max_left _ _)
  have hlog64 : stack_log.val ≤ 64 := by
    rw [hlogv', hdepth]
    exact max_le (by decide) (Multilinear.bitLength_le _ (by omega))
  have hif : Whir.initialFold = 6 := rfl
  obtain ⟨lanes, hlanes, hlanesv⟩ := committed_lanes_spec placed stack_log hmin (by omega) (by
    have hpow : 2 ^ stack_log.val = 64 * 2 ^ (stack_log.val - Whir.initialFold) := by
      rw [show (64 : ℕ) = 2 ^ Whir.initialFold from rfl, ← Nat.pow_add]
      congr 1
      omega
    rw [committedLanes]
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    have := Nat.two_pow_pos (stack_log.val - Whir.initialFold)
    omega)
  refine ⟨offsets, stack_log, lanes, ?_, ?_, ?_, ?_⟩
  · unfold layout.stack
    exact (bind_of_eq (Library.slice_len kappas) _).trans ((bind_of_eq hblocks _).trans
      ((bind_of_eq (Library.vec_len blocks) _).trans
      ((bind_of_eq (Whir.with_capacity_ok Std.Usize _) _).trans ((bind_of_eq hsizes _).trans
      ((bind_of_eq (Library.vec_deref sizes) _).trans ((bind_of_eq hoff _).trans
      ((bind_of_eq hlog _).trans ((bind_of_eq (Library.vec_len sizes) _).trans
      ((bind_of_eq hplaced _).trans ((bind_of_eq (Library.slice_len kappas) _).trans
      ((bind_of_eq hoffsets0 _).trans ((bind_of_eq (Library.vec_len blocks) _).trans
      ((bind_of_eq hoffsets _).trans ((bind_of_eq hlanes _).trans rfl))))))))))))))
  · rw [hoffsetsv, hblocksv', hoff1]
    refine List.map_congr_left fun c hc ↦ ?_
    have hc' : c < kappas.length := List.mem_range.mp hc
    simp [mem_blockCols, hc']
  · rw [hlogv', hoff2]
  · rw [hlanesv, hplacedv]

end VerifierProofs.Layout
