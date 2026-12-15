import VerifierProofs.Layout.Table
import VerifierProofs.Layout.Consts
import VerifierProofs.Layout.Library
import VerifierProofs.Layout.Stack
import VerifierProofs.KeccakGkr.Consts

/-!
# The tables' heights and the columns' sizes

`rows_fit`, `table_log_heights`, `keccak_shape`, `KeccakShape::slot_bits` and `column_kappas`
against the statement's row bound, `tableLogFloors`, `qkeccakSlotBits` and `columnKappas`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

/-! ## `rows_fit` -/

theorem MAX_TABLE_LOG_eq : layout.MAX_TABLE_LOG = 30#usize := by unfold layout.MAX_TABLE_LOG; rfl

/-- **`rows_fit`**: whether every table's rows are at most `2^30`. -/
theorem rows_fit_spec (table_rows : Slice Std.U64) :
    layout.rows_fit table_rows = ok ((table_rows.val.map (·.val)).all (· ≤ 2 ^ 30)) := by
  suffices main : ∃ r, layout.rows_fit table_rows = ok r ∧
      r = (table_rows.val.map (·.val)).all (· ≤ 2 ^ 30) by
    obtain ⟨r, hr, rfl⟩ := main
    exact hr
  obtain ⟨p, hp, hpv⟩ := Multilinear.u64_shl_one 30#usize (by scalar_tac)
  have hpv' : p.val = 2 ^ 30 := hpv
  unfold layout.rows_fit layout.rows_fit_loop
  refine Library.bind_exists (Library.slice_len table_rows) ?_
  refine Loops.range_loop _ (Slice.len table_rows)
    (fun i (acc : Bool) ↦ acc = ((table_rows.val.take i).map (·.val)).all (· ≤ 2 ^ 30)) _ ?_ ?_
    0#usize true (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simpa using hi.ge)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len table_rows) hi
    obtain ⟨x, hx, hxv⟩ := Library.slice_index table_rows i (by simpa using hi)
    have htake : ((table_rows.val.take i'.val).map (·.val)).all (· ≤ 2 ^ 30) =
        (((table_rows.val.take i.val).map (·.val)).all (· ≤ 2 ^ 30) && decide (x.val ≤ 2 ^ 30)) := by
      rw [hi', take_succ_of_getElem? _ _ _ hxv]
      simp
    by_cases hgt : x > p
    · have hgt' : ¬ x.val ≤ 2 ^ 30 := by
        have : p.val < x.val := hgt
        omega
      refine ⟨i', false, hi', ?_, ?_⟩
      · unfold layout.rows_fit_loop.body
        refine (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ?_)
        rw [MAX_TABLE_LOG_eq]
        refine (bind_of_eq hp _).trans ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
      · rw [htake, decide_eq_false hgt', Bool.and_false]
    · have hgt' : x.val ≤ 2 ^ 30 := by
        have : ¬ p.val < x.val := hgt
        omega
      refine ⟨i', acc, hi', ?_, ?_⟩
      · unfold layout.rows_fit_loop.body
        refine (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ?_)
        rw [MAX_TABLE_LOG_eq]
        refine (bind_of_eq hp _).trans ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)]
      · rw [htake, ← hinv, decide_eq_true hgt', Bool.and_true]

/-! ## `table_log_heights` -/

theorem TABLE_LOG_FLOORS_eq : layout.TABLE_LOG_FLOORS =
    Array.make 6#usize [0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 9#usize] := by
  unfold layout.TABLE_LOG_FLOORS layout.KECCAK_MIN_STEPS_LOG
  rfl

/-- An array's iterator gives its next item. -/
theorem array_next_cons {T : Type} {N : Std.Usize} (s : Slice T) (x : T) (xs : List T)
    (hs : s.val = x :: xs) :
    ∃ s' : Slice T, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        (s : core.array.iter.IntoIter T N) =
          ok ((some x, s') : Option T × core.array.iter.IntoIter T N) ∧ s'.val = xs :=
  Library.iter_next_cons s x xs hs

/-- What a slice's iterator zipped with an array's holds: the pairs of `l`. -/
def zipArrayRep {T U : Type} {N : Std.Usize}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.array.iter.IntoIter U N))
    (l : List (T × U)) : Prop :=
  (it.it1 : Slice T).val = l.map Prod.fst ∧ (it.it2 : Slice U).val = l.map Prod.snd

theorem zipArrayRep_nil {T U : Type} {N : Std.Usize}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.array.iter.IntoIter U N))
    (h : zipArrayRep it []) :
    ∃ it', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U N) it = ok (none, it') :=
  ⟨_, (bind_of_eq (Library.iter_next_nil it.it1 h.1) _).trans rfl⟩

theorem zipArrayRep_cons {T U : Type} {N : Std.Usize}
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter T) (core.array.iter.IntoIter U N))
    (x : T × U) (xs : List (T × U)) (h : zipArrayRep it (x :: xs)) :
    ∃ it', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U N) it =
          ok (some x, it') ∧ zipArrayRep it' xs := by
  obtain ⟨a', ha', ha'v⟩ := Library.iter_next_cons it.it1 x.1 (xs.map Prod.fst) h.1
  obtain ⟨b', hb', hb'v⟩ := array_next_cons (N := N) it.it2 x.2 (xs.map Prod.snd) h.2
  exact ⟨{ it1 := a', it2 := b' }, (bind_of_eq ha' _).trans ((bind_of_eq hb' _).trans rfl),
    ha'v, hb'v⟩

/-- **`table_log_heights`**: each table's log-height, the least `h` with `rows ≤ 2^h` and at
least the table's floor. -/
theorem table_log_heights_spec (table_rows : Slice Std.U64) (hrows : table_rows.length = 6) :
    ∃ r, layout.table_log_heights table_rows = ok r ∧
      r.val.map (·.val) = List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor)
        (table_rows.val.map (·.val)) tableLogFloors := by
  have hrows' : table_rows.val.length = 6 := hrows
  have hfloors : (Array.to_slice layout.TABLE_LOG_FLOORS).val =
      [0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 9#usize] := by
    rw [TABLE_LOG_FLOORS_eq]
    rfl
  obtain ⟨r, hr, hall⟩ := Library.collect_map
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64)
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 6#usize))
    layout.table_log_heights.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0U64UsizeUsize ()
    zipArrayRep Eq zipArrayRep_nil
    (fun it x xs h ↦ by
      obtain ⟨it', hnext, hrep'⟩ := zipArrayRep_cons it x xs h
      exact ⟨x, it', hnext, rfl, hrep'⟩)
    (fun (a : Std.U64 × Std.Usize) (y : Std.Usize) ↦ y.val = max (log2Ceil a.1.val) a.2.val)
    (table_rows.val.zip (Array.to_slice layout.TABLE_LOG_FLOORS).val)
    { it1 := table_rows, it2 := Array.to_slice layout.TABLE_LOG_FLOORS }
    ⟨by rw [List.map_fst_zip (by rw [hfloors, hrows']; rfl)],
      by rw [List.map_snd_zip (by rw [hfloors, hrows']; rfl)]⟩
    (fun a _ x hx ↦ by
      subst hx
      obtain ⟨i, hi, hiv⟩ := Multilinear.log2_ceil_spec a.1
      obtain ⟨m, hm, hmv⟩ := usize_max i a.2
      exact ⟨m, (bind_of_eq hi _).trans ((bind_of_eq hm _).trans rfl), by rw [hmv, hiv]⟩)
    (by
      rw [List.length_zip, hrows']
      scalar_tac)
  have hzipd : core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64)
      (core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.Usize 6#usize)
      (table_rows : core.slice.iter.Iter Std.U64) layout.TABLE_LOG_FLOORS =
        ok { it1 := table_rows, it2 := Array.to_slice layout.TABLE_LOG_FLOORS } :=
    (bind_of_eq (v := (Array.to_slice layout.TABLE_LOG_FLOORS :
      core.array.iter.IntoIter Std.Usize 6#usize)) (Aeneas.Std.bind_ok _ _) _).trans rfl
  have hmapd : core.iter.traits.iterator.Iterator.map.default
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 6#usize))
      layout.table_log_heights.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0U64UsizeUsize
      ({ it1 := table_rows, it2 := Array.to_slice layout.TABLE_LOG_FLOORS } :
        core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
          (core.array.iter.IntoIter Std.Usize 6#usize)) () =
        ok {
          iter := { it1 := table_rows, it2 := Array.to_slice layout.TABLE_LOG_FLOORS }
          f := () } := rfl
  refine ⟨r, ?_, ?_⟩
  · unfold layout.table_log_heights
    exact (bind_of_eq (Library.slice_iter table_rows) _).trans ((bind_of_eq hzipd _).trans
      ((bind_of_eq hmapd _).trans hr))
  · have := Library.forall₂_map (fun a : Std.U64 × Std.Usize ↦ max (log2Ceil a.1.val) a.2.val)
      (fun y : Std.Usize ↦ y.val) _ _ hall
    have hf : tableLogFloors =
        ([0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 9#usize] : List Std.Usize).map (·.val) := rfl
    rw [this, hfloors, List.zip_eq_zipWith, List.map_zipWith, List.zipWith_map_left, hf,
      List.zipWith_map_right]

/-! ## `keccak_shape` and `slot_bits` -/

/-- **`keccak_shape`**: the `KECCAK` table's log-height and the depth. -/
theorem keccak_shape_spec (heights : Slice Std.Usize) (h : 5 < heights.length) :
    ∃ k, layout.keccak_shape heights = ok k ∧
      k.log_steps.val = (heights.val.map (·.val)).getD opKeccak 0 ∧ k.depth = 12#usize := by
  obtain ⟨x, hx, hxv⟩ := Library.slice_index heights 5#usize h
  refine ⟨{ log_steps := x, depth := layout.KECCAK_DEPTH }, ?_, ?_, KECCAK_DEPTH_eq⟩
  · unfold layout.keccak_shape
    rw [OP_KECCAK_eq]
    exact (bind_of_eq hx _).trans rfl
  · have h5 : (5#usize : Std.Usize).val = 5 := rfl
    rw [h5] at hxv
    show _ = (heights.val.map (·.val)).getD 5 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hxv]
    rfl

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide +kernel

/-- **`KeccakShape::slot_bits`**: the statement's `qkeccakSlotBits`, at the layout's depth. -/
theorem slot_bits_spec (k : keccak.KeccakShape) (hd : k.depth = 12#usize) :
    ∃ r, keccak.KeccakShape.slot_bits k = ok r ∧ r.val = qkeccakSlotBits := by
  obtain ⟨r, hr, hrv⟩ := Multilinear.log2_ceil_spec 50#u64
  refine ⟨r, ?_, by rw [hrv, qkeccakSlotBits_eq]; decide +kernel⟩
  unfold keccak.KeccakShape.slot_bits keccak.KeccakShape.segments
  rw [hd, KeccakGkr.ROUNDS_eq, KeccakGkr.STATE_LANES_eq]
  have h1 : (24#usize / 12#usize : RustM Std.Usize) = ok 2#usize :=
    KeccakGkr.usize_ok_of_val _ (by step*)
  have h2 : (25#usize * 2#usize : RustM Std.Usize) = ok 50#usize :=
    KeccakGkr.usize_ok_of_val _ (by step*)
  have h3 : (UScalar.cast .U64 (50#usize : Std.Usize)) = 50#u64 := by
    rw [UScalar.eq_equiv]
    scalar_tac
  refine (bind_of_eq h1 _).trans ((bind_of_eq h2 _).trans ?_)
  refine (bind_of_eq (v := 50#u64) ?_ _).trans hr
  rw [← h3]
  rfl

/-! ## `column_kappas` -/

/-- The statement's tables have `195` columns together, so their first few have at most as many. -/
theorem flatMap_take_length (g : Table → ℕ) (i : ℕ) :
    ((tables.take i).flatMap fun T ↦ List.replicate T.width (g T)).length ≤ 195 := by
  have h : ((tables.take i).flatMap fun T ↦ List.replicate T.width (g T)).length =
      ((tables.map Table.width).take i).sum := by
    rw [List.length_flatMap, ← List.map_take]
    congr 1
    refine List.map_congr_left fun T _ ↦ ?_
    rw [List.length_replicate]
  rw [h]
  refine (Bus.sum_take_le _ _).trans ?_
  rw [tableWidths_eq]
  decide

/-- **`column_kappas`'s inner loop**: `height`, once per column of the table. -/
theorem column_kappas_inner (height w : Std.Usize) (acc : alloc.vec.Vec Std.Usize)
    (hroom : acc.length + w.val < Usize.max) :
    ∃ r, layout.column_kappas_loop0_loop0 { start := 0#usize, «end» := w } acc height = ok r ∧
      r.val = acc.val ++ List.replicate w.val height := by
  unfold layout.column_kappas_loop0_loop0
  refine Loops.range_loop _ w
    (fun i (a : alloc.vec.Vec Std.Usize) ↦ a.val = acc.val ++ List.replicate i height) _ ?_ ?_
    0#usize acc (by scalar_tac) (by simp)
  · intro i a hi hinv
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, hi]
  · intro i a hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i w hi
    have hlen : a.val.length = acc.val.length + i.val := by
      rw [hinv, List.length_append, List.length_replicate]
    have hroom' : acc.val.length + w.val < Usize.max := hroom
    obtain ⟨a', hpush, ha'⟩ := Loops.vec_push a height (by
      show a.val.length < _
      omega)
    refine ⟨i', a', hi', ?_, ?_⟩
    · unfold layout.column_kappas_loop0_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hpush _).trans rfl)
    · rw [ha', hinv, hi', List.replicate_succ', List.append_assoc]

/-- **`column_kappas`**: the statement's `columnKappas`, the framework's six columns and then
each table's, at its height. -/
theorem column_kappas_spec (ts : Slice layout.Table) (log_memory log_bytecode : Std.Usize)
    (heights : Slice Std.Usize) (hts : List.Forall₂ TableFull ts.val tables)
    (hlen : heights.length = 6) (hh : ∀ h ∈ heights.val, h.val ≤ 64) :
    ∃ r, layout.column_kappas ts log_memory log_bytecode heights = ok r ∧
      r.val.map (·.val) =
        columnKappas log_memory.val log_bytecode.val (heights.val.map (·.val)) := by
  have hlen' : heights.val.length = 6 := hlen
  have htslen : ts.val.length = 6 := hts.length_eq
  obtain ⟨k, hk, hkv, hkd⟩ := keccak_shape_spec heights (by omega)
  obtain ⟨sb, hsb, hsbv⟩ := slot_bits_spec k hkd
  have hk64 : k.log_steps.val ≤ 64 := by
    rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hx : heights.val[opKeccak]? with
    | none => simp
    | some x => exact hh x (List.mem_of_getElem? hx)
  obtain ⟨q, hq, hqv⟩ := Multilinear.usize_add k.log_steps sb (by
    rw [hsbv, qkeccakSlotBits_eq]
    scalar_tac)
  let g : Table → ℕ := fun T ↦ (heights.val.map (·.val)).getD T.opcode 0
  suffices main : ∃ r, layout.column_kappas_loop0 { start := 0#usize, «end» := Slice.len ts } ts
      heights ((Array.make 6#usize [log_memory, log_memory, log_memory, log_memory,
        log_bytecode, q] : Array Std.Usize 6#usize).to_slice) = ok r ∧
      r.val.map (·.val) = [log_memory.val, log_memory.val, log_memory.val, log_memory.val,
        log_bytecode.val, q.val] ++ tables.flatMap fun T ↦ List.replicate T.width (g T) by
    obtain ⟨r, hr, hrv⟩ := main
    refine ⟨r, ?_, ?_⟩
    · unfold layout.column_kappas
      refine (bind_of_eq hk _).trans ((bind_of_eq hsb _).trans ((bind_of_eq hq _).trans ?_))
      refine (bind_of_eq (v := (Array.make 6#usize [log_memory, log_memory, log_memory,
        log_memory, log_bytecode, q] : Array Std.Usize 6#usize).to_slice) rfl _).trans ?_
      exact (bind_of_eq (Whir.into_vec_ok _) _).trans
        ((bind_of_eq (Library.slice_len ts) _).trans hr)
    · rw [hrv, hqv, hkv, hsbv]
      rfl
  unfold layout.column_kappas_loop0
  refine Loops.range_loop _ (Slice.len ts)
    (fun i (acc : alloc.vec.Vec Std.Usize) ↦ acc.val.map (·.val) =
      [log_memory.val, log_memory.val, log_memory.val, log_memory.val, log_bytecode.val, q.val] ++
        (tables.take i).flatMap fun T ↦ List.replicate T.width (g T)) _ ?_ ?_
    0#usize _ (by scalar_tac) (by simp)
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by
      have : tables.length = 6 := rfl
      have : (Slice.len ts).val = ts.val.length := by simp
      omega)]
  · intro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len ts) hi
    obtain ⟨t, ht, htv⟩ := Library.slice_index ts i (by simpa using hi)
    obtain ⟨T, hT, hfull⟩ := Bus.forall₂_at hts htv
    have hmem : T ∈ tables := List.mem_of_getElem? hT
    obtain ⟨h, hh', hhv⟩ := Library.slice_index heights t.opcode (by
      show t.opcode.val < heights.val.length
      rw [hfull.opcode, hlen']
      exact opcode_lt hmem)
    obtain ⟨w, hw, hwidth⟩ := Table.width_spec t T hmem hfull.opcode
    have hstep : ((tables.take (i.val + 1)).flatMap fun T ↦ List.replicate T.width (g T)) =
        ((tables.take i.val).flatMap fun T ↦ List.replicate T.width (g T)) ++
          List.replicate T.width (g T) := by
      rw [take_succ_of_getElem? _ _ _ hT, List.flatMap_append]
      simp
    have hbound := flatMap_take_length g (i.val + 1)
    have hacclen : acc.val.length =
        6 + ((tables.take i.val).flatMap fun T ↦ List.replicate T.width (g T)).length := by
      have := congrArg List.length hinv
      rw [List.length_map, List.length_append] at this
      rw [this]
      rfl
    obtain ⟨acc', hinner, hacc'⟩ := column_kappas_inner h w acc (by
      show acc.val.length + _ < _
      rw [hstep, List.length_append, List.length_replicate] at hbound
      rw [hacclen, hwidth]
      scalar_tac)
    refine ⟨i', acc', hi', ?_, ?_⟩
    · unfold layout.column_kappas_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq ht _).trans ((bind_of_eq hh' _).trans
        ((bind_of_eq hw _).trans ((bind_of_eq hinner _).trans rfl))))
    · rw [hacc', hi', hstep, List.map_append, hinv, List.map_replicate, hwidth, List.append_assoc]
      congr 3
      show h.val = (heights.val.map (·.val)).getD T.opcode 0
      rw [← hfull.opcode, List.getD_eq_getElem?_getD, List.getElem?_map, hhv]
      rfl

end VerifierProofs.Layout
