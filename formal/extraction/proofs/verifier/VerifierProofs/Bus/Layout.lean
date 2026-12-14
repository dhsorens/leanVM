import VerifierProofs.Bus.Defs

/-!
# The bus's layout: `bus_layout`, `column_claim`, `framework_fingerprints`, `selectors_at`

The pure helpers of `verify_bus_balance` in `crates/verifier/src/bus.rs`, as extracted (after
`patches/pre/16-bus-loops-by-index.patch`), against the statement's `busLayout`, `fingerprints` and
`Placement.eqAbove` (`formal/Statement/Verifier/Layout.lean`, `Bus.lean`). None reaches an opaque
function. And what the statement's `stackOffsets` gives of a side's depth: every block fits it.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bus

/-! ## The statement's `stackOffsets` -/

/-- The fold of `stackOffsets`: the offsets keep their number, and the total grows by the blocks
placed. -/
theorem stackOffsets_fold (size : ℕ → ℕ) (order : List ℕ) (offsets : List ℕ) (total : ℕ) :
    (order.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i))
        (offsets, total)).1.length = offsets.length ∧
      (order.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i))
        (offsets, total)).2 = total + (order.map fun i ↦ 2 ^ size i).sum := by
  induction order generalizing offsets total with
  | nil => simp
  | cons i order ih =>
    obtain ⟨h1, h2⟩ := ih (offsets.set i total) (total + 2 ^ size i)
    rw [List.foldl_cons]
    refine ⟨by rw [h1, List.length_set], ?_⟩
    rw [h2, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- `stackOffsets` gives an offset per block. -/
theorem stackOffsets_length (sizes : List ℕ) : (stackOffsets sizes).1.length = sizes.length := by
  simp only [stackOffsets]
  rw [(stackOffsets_fold _ _ _ _).1, List.length_replicate]

/-- The depth `stackOffsets` gives: the log-size of the blocks' total. -/
theorem stackOffsets_depth (sizes : List ℕ) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  simp only [stackOffsets]
  rw [(stackOffsets_fold _ _ _ _).2, Nat.zero_add]
  congr 1
  rw [((List.mergeSort_perm (List.range sizes.length) _).map _).sum_eq]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < sizes.length := by simpa using h2
  simp [hi]

theorem le_two_pow_log2Ceil (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil bitLength
  split_ifs with h0
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- **Every block fits the depth `stackOffsets` gives.** -/
theorem le_stackOffsets_depth (sizes : List ℕ) (s : ℕ) (hs : s ∈ sizes) :
    s ≤ (stackOffsets sizes).2 := by
  rw [stackOffsets_depth]
  have h1 : 2 ^ s ≤ (sizes.map (2 ^ ·)).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hs)
  exact (Nat.pow_le_pow_iff_right (by omega)).mp (h1.trans (le_two_pow_log2Ceil _))

/-- A stacked cube that fits a `u64` is at most 64 deep. -/
theorem stackOffsets_depth_le (sizes : List ℕ) (h : (sizes.map (2 ^ ·)).sum < 2 ^ 64) :
    (stackOffsets sizes).2 ≤ 64 := by
  rw [stackOffsets_depth]
  exact Multilinear.bitLength_le _ (by omega)

/-! ## `bus_layout` -/

/-- `framework_log_rows`: the state's, the memory's and the bytecode's log-sizes. -/
theorem framework_log_rows_spec (log_memory log_bytecode : Std.Usize) :
    ∃ a, bus.framework_log_rows log_memory log_bytecode = ok a ∧
      a.val = [0#usize, log_memory, log_bytecode] :=
  ⟨_, rfl, rfl⟩

/-- `bus_block_sizes`: the framework's log-sizes, then each block's. -/
theorem bus_block_sizes_spec (framework_log_rows : Slice Std.Usize)
    (blocks : Slice layout.BusBlock)
    (hlen : framework_log_rows.length + blocks.length ≤ Usize.max) :
    ∃ v, bus.bus_block_sizes framework_log_rows blocks = ok v ∧
      v.val = framework_log_rows.val ++ blocks.val.map (·.log_rows) := by
  obtain ⟨sizes, hsizes, hsizesv⟩ :=
    Library.to_vec core.Usize.Insts.CoreCloneClone (fun _ ↦ rfl) framework_log_rows
  unfold bus.bus_block_sizes bus.bus_block_sizes_loop
  rust_steps [hsizes, Library.slice_into_iter blocks]
  refine Loops.list_loop (β := alloc.vec.Vec Std.Usize) _ Library.sliceRep
    (fun l acc ↦ acc.val ++ l.map (·.log_rows) =
      framework_log_rows.val ++ blocks.val.map (·.log_rows))
    (fun r : alloc.vec.Vec Std.Usize ↦
      r.val = framework_log_rows.val ++ blocks.val.map (·.log_rows)) ?_ ?_
    blocks.val blocks sizes rfl (by rw [hsizesv])
  · intro it acc hrep hinv
    exact ⟨acc, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, by simpa using hinv⟩
  · intro it x xs acc hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs hrep
    have hacc : acc.length < Usize.max := by
      have h1 := congrArg List.length hinv
      simp only [List.length_append, List.length_map, List.length_cons] at h1
      simp only [Slice.length] at hlen ⊢
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc x.log_rows hacc
    refine ⟨it', acc', ?_, hrep', ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hpush _).trans rfl)
    · rw [hacc', ← hinv]; simp

/-- `v.split_off(at)` within the vector: the entries from `at`, and the vector cut to `at`. -/
theorem vec_split_off {T : Type} (v : Slice T) (i : Std.Usize) (h : i.val ≤ v.length) :
    ∃ tail head : Slice T, alloc.vec.Vec.split_off (v : alloc.vec.Vec T) i =
        ok ((tail : alloc.vec.Vec T), (head : alloc.vec.Vec T)) ∧
      tail.val = v.val.drop i.val ∧ head.val = v.val.take i.val := by
  have h' : i.val ≤ (Slice.len v).val ∧ (Slice.len v).val ≤ v.length := ⟨by simpa using h, by simp⟩
  simp only [alloc.vec.Vec.split_off, rust_primitives.sequence.seq_len, Aeneas.Std.bind_ok,
    rust_primitives.sequence.seq_drain, h', and_self, ↓reduceDIte]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [Keccak256Proofs.slice_from_val]
    simp
  · rw [Keccak256Proofs.slice_from_val]
    simp

/-- **`bus_layout`**: the statement's `busLayout`, of blocks with the Rust blocks' log-sizes. The
Rust stacks the blocks by `stack_offsets`: sizes that are shift amounts, and a cube that fits a
`u64`. -/
theorem bus_layout_spec (framework_log_rows : Slice Std.Usize) (blocks : Slice layout.BusBlock)
    (hlen : framework_log_rows.length + blocks.length ≤ Usize.max)
    (hs : ∀ s ∈ framework_log_rows.val ++ blocks.val.map (·.log_rows), s.val < 64)
    (hsum : ((framework_log_rows.val ++ blocks.val.map (·.log_rows)).map fun s ↦
      2 ^ s.val).sum < 2 ^ 64) :
    ∃ l, bus.bus_layout framework_log_rows blocks = ok l ∧
      ∀ Bs : List BusBlock, Bs.map (·.logRows) = blocks.val.map (·.log_rows.val) →
        toBusLayout l = busLayout (framework_log_rows.val.map (·.val)) Bs := by
  obtain ⟨sizes, hsizes, hsizesv⟩ := bus_block_sizes_spec framework_log_rows blocks hlen
  obtain ⟨offsets, depth, hoff, hoffv⟩ := Multilinear.stack_offsets_spec sizes
    (by rw [hsizesv]; exact hs) (by rw [hsizesv]; exact hsum)
  have hofflen : offsets.val.length = sizes.val.length := by
    have := congrArg (fun p : List ℕ × ℕ ↦ p.1.length) hoffv
    simpa [stackOffsets_length] using this
  obtain ⟨placed, hplaced, hall⟩ := Library.collect_map
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.Usize)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64))
    bus.bus_layout.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0UsizeShared1U64Placement ()
    Library.zipRep Eq (fun it h ↦ ⟨it, Library.zipRep_nil it h⟩)
    (fun it x xs h ↦ by
      obtain ⟨it', hnext, hrep'⟩ := Library.zipRep_cons it x xs h
      exact ⟨x, it', hnext, rfl, hrep'⟩)
    (fun (a : Std.Usize × Std.U64) (y : multilinear.Placement) ↦
      y = { «variables» := a.1, index := a.2 })
    (sizes.val.zip offsets.val) { it1 := sizes, it2 := offsets }
    (Library.zipRep_init sizes offsets hofflen.symm)
    (fun a _ x hx ↦ by subst hx; exact ⟨_, rfl, rfl⟩)
    (by
      have := sizes.property
      simp only [List.length_zip]
      omega)
  have hplacedv : placed.val = (sizes.val.zip offsets.val).map fun a ↦
      ({ «variables» := a.1, index := a.2 } : multilinear.Placement) := by
    have := Library.forall₂_map (fun a : Std.Usize × Std.U64 ↦
      ({ «variables» := a.1, index := a.2 } : multilinear.Placement)) id _ _ hall
    simpa using this
  have hplen : placed.val.length = sizes.val.length := by
    rw [hplacedv, List.length_map, List.length_zip, hofflen, Nat.min_self]
  obtain ⟨tail, head, hsplit, htail, hhead⟩ := vec_split_off placed (Slice.len framework_log_rows)
    (by
      show _ ≤ placed.val.length
      rw [hplen, hsizesv]
      simp)
  have hzipd : core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.Usize)
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64))
      (sizes : core.slice.iter.Iter Std.Usize) (offsets : core.slice.iter.Iter Std.U64) =
        ok { it1 := sizes, it2 := offsets } :=
    (bind_of_eq (v := (offsets : core.slice.iter.Iter Std.U64)) rfl _).trans rfl
  have hmapd : core.iter.traits.iterator.Iterator.map.default
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.Usize)
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64))
      bus.bus_layout.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0UsizeShared1U64Placement
      ({ it1 := sizes, it2 := offsets } : core.iter.adapters.zip.Zip
        (core.slice.iter.Iter Std.Usize) (core.slice.iter.Iter Std.U64)) () =
        ok { iter := { it1 := sizes, it2 := offsets }, f := () } := rfl
  refine ⟨{ depth := depth, framework := head, tables := tail }, ?_, ?_⟩
  · unfold bus.bus_layout
    exact (bind_of_eq hsizes _).trans ((bind_of_eq (Library.vec_deref sizes) _).trans
      ((bind_of_eq hoff _).trans ((bind_of_eq (Library.slice_iter sizes) _).trans
      ((bind_of_eq (Library.vec_deref offsets) _).trans
      ((bind_of_eq (Library.slice_iter offsets) _).trans
      ((bind_of_eq hzipd _).trans ((bind_of_eq hmapd _).trans
      ((bind_of_eq hplaced _).trans ((bind_of_eq (Library.slice_len framework_log_rows) _).trans
      ((bind_of_eq hsplit _).trans rfl))))))))))
  · intro Bs hBs
    have hsz : sizes.val.map (·.val) = framework_log_rows.val.map (·.val) ++ Bs.map (·.logRows) := by
      rw [hsizesv, List.map_append, List.map_map, hBs]
      rfl
    have h1 := congrArg Prod.fst hoffv
    have h2 := congrArg Prod.snd hoffv
    simp only at h1 h2
    have hzip : placed.val.map Multilinear.toPlacement =
        List.zipWith (fun size offset ↦ ({ variableCount := size, index := offset } : Placement))
          (sizes.val.map (·.val)) (offsets.val.map (·.val)) := by
      rw [hplacedv, List.map_map, List.zipWith_map_left, List.zipWith_map_right,
        List.zip_eq_zipWith, List.map_zipWith]
      rfl
    simp only [toBusLayout, busLayout, htail, hhead, List.map_take, List.map_drop, hzip, ← hsz,
      h1, h2, List.length_map]
    rfl

/-! ## The constants, the claims, the selectors and the fingerprints -/

/-- `gpow`: the statement's `gpow`. -/
theorem gpow_spec (index : Std.U64) :
    ∃ e, layout.gpow index = ok e ∧ toE e = gpow index.val := by
  obtain ⟨gn, hgn, hgnv⟩ := E.GEN_spec
  obtain ⟨e, he, hev⟩ := E.pow_spec gn index
  exact ⟨e, (bind_of_eq hgn _).trans he, by rw [hev, hgnv]; rfl⟩

theorem SEP_STATE_spec : ∃ e, layout.SEP_STATE = ok e ∧ toE e = sepState := by
  unfold layout.SEP_STATE
  exact E.ONE_spec

theorem SEP_MEM_spec : ∃ e, layout.SEP_MEM = ok e ∧ toE e = sepMem := by
  unfold layout.SEP_MEM
  exact E.GEN_spec

theorem SEP_BYTECODE_spec : ∃ e, layout.SEP_BYTECODE = ok e ∧ toE e = sepBytecode := by
  unfold layout.SEP_BYTECODE
  obtain ⟨e, he, hev⟩ := E.new_spec 4#u64 0#u64 0#u64
  refine ⟨e, he, ?_⟩
  rw [hev, sepBytecode]
  show _ = E.pow gen 2
  rw [Multilinear.E.pow_two]
  have hg : gen = ofK (Field.gpow 1) := by
    rw [Field.gpow_eq 1 (by omega)]; rfl
  rw [hg, ← Field.ofK_mul]
  have : Field.gpow 1 * Field.gpow 1 = Field.gpow 2 := by
    let _ : CommRing K := Field.K.commRing
    simp only [Field.gpow]
    ring
  rw [this, Field.gpow_eq 2 (by omega)]
  rfl

/-- `column_claim`: the claim of a column at a point. -/
theorem column_claim_spec (column : Std.Usize) (point : Slice field.E) (value : field.E) :
    ∃ c, bus.column_claim column point value = ok c ∧
      toColumnClaim c = ⟨column.val, point.val.map toE, toE value⟩ ∧ c.point.val = point.val := by
  obtain ⟨v, hv, hvv⟩ := Library.to_vec field.E.Insts.CoreCloneClone E.clone_spec point
  refine ⟨{ column := column, point := v, value := value }, (bind_of_eq hv _).trans rfl, ?_, hvv⟩
  simp [toColumnClaim, toEs, hvv]

/-- `selectors_at`: each placement's `eqAbove` at the point. The Rust shifts by each placement's
variables and subtracts them from the point's length. -/
theorem selectors_at_spec (placements : Slice multilinear.Placement) (point : Slice field.E)
    (h : ∀ p ∈ placements.val, p.variables.val < 64 ∧ p.variables.val ≤ point.length ∧
      point.length - p.variables.val ≤ 64) :
    ∃ v, bus.selectors_at placements point = ok v ∧
      toEs v = placements.val.map fun p ↦ (Multilinear.toPlacement p).eqAbove (point.val.map toE) := by
  unfold bus.selectors_at bus.selectors_at_loop
  rust_steps [Library.slice_len placements, Whir.with_capacity_ok field.E (Slice.len placements)]
  refine Loops.range_loop _ (Slice.len placements)
    (fun i (acc : alloc.vec.Vec field.E) ↦ toEs acc = (placements.val.take i).map fun p ↦
      (Multilinear.toPlacement p).eqAbove (point.val.map toE))
    (fun r : alloc.vec.Vec field.E ↦ toEs r = placements.val.map fun p ↦
      (Multilinear.toPlacement p).eqAbove (point.val.map toE)) ?_ ?_ 0#usize (Slice.new field.E)
    (by scalar_tac) (by simp [toEs])
  · intro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [hinv, List.take_of_length_le (by simp at hi; simp [hi])]
  · intro i acc hi hinv
    have hi' : i.val < placements.val.length := by simpa using hi
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len placements) hi
    obtain ⟨p, hp, hpv⟩ := Library.slice_index placements i hi'
    obtain ⟨hv, hle, hw⟩ := h p (List.mem_of_getElem? hpv)
    obtain ⟨e, he, hev⟩ := Multilinear.Placement.eq_above_spec p point hv hle hw
    have hacc : acc.length < Usize.max := by
      have h1 := congrArg List.length hinv
      simp only [toEs, List.length_map, List.length_take] at h1
      have := placements.property
      simp only [Slice.length]
      omega
    obtain ⟨acc', hpush, hacc'⟩ := Loops.vec_push acc e hacc
    refine ⟨i', acc', hi'v, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hp _).trans ((bind_of_eq he _).trans
        ((bind_of_eq hpush _).trans rfl)))
    · rw [hi'v, List.take_add_one, hpv]
      simp only [toEs, hacc', List.map_append, List.map_cons, List.map_nil, Option.toList_some, hev]
      rw [← hinv]; rfl

/-- `[a, b, c].as_slice()` and the like: the array's entries. -/
theorem array_lit_slice {N : Std.Usize} (l : List field.E) (h : l.length = N.val) :
    ∃ s : Slice field.E, core.array.Array.as_slice (Array.make N l h) = ok s ∧ s.val = l := by
  obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.array_as_slice (Array.make N l h)
  exact ⟨s, hs, hsv.trans (by simp [Array.make])⟩

/-- **`framework_fingerprints`**: the statement's `fingerprints`, for the indices of the memory's
and the bytecode's low points. The Rust takes the first three and six weights and the memory's
three limbs. -/
theorem framework_fingerprints_spec (weights : Slice field.E) (pc memory_index memory_count :
    field.E) (memory : Slice field.E) (bytecode_index bytecode_count bytecode_share : field.E)
    (memoryLow bytecodeLow : List E) (hw : 6 ≤ weights.length) (hm : memory.length = 3)
    (hmi : toE memory_index = indexMle memoryLow)
    (hbi : toE bytecode_index = indexMle bytecodeLow) :
    ∃ v, bus.framework_fingerprints weights pc memory_index memory_count memory bytecode_index
        bytecode_count bytecode_share = ok v ∧
      toEs v = fingerprints (weights.val.map toE) (memory.val.map toE) memoryLow bytecodeLow
        (toE bytecode_share) (toE pc) (toE memory_count) (toE bytecode_count) := by
  have hm' : memory.val.length = 3 := hm
  obtain ⟨w3, hw3, hw3v⟩ := Whir.slice_index_to weights 3#usize (by scalar_tac)
  obtain ⟨g0, hg0, hg0v⟩ := gpow_spec 0#u64
  obtain ⟨sep0, hsep0, hsep0v⟩ := SEP_STATE_spec
  obtain ⟨s1, hs1, hs1v⟩ := array_lit_slice (N := 3#usize) [sep0, pc, g0] rfl
  have hw3l : w3.val.length = 3 := by
    rw [hw3v, List.length_take]; simp only [Slice.length] at hw; scalar_tac
  obtain ⟨e2, he2, he2v⟩ := Multilinear.dot_spec w3 s1 (by simp [Slice.length, hw3l, hs1v])
  obtain ⟨w6, hw6, hw6v⟩ := Whir.slice_index_to weights 6#usize (by scalar_tac)
  have hw6l : w6.val.length = 6 := by
    rw [hw6v, List.length_take]; simp only [Slice.length] at hw; scalar_tac
  obtain ⟨m0, hm0, hm0v⟩ := Library.slice_index memory 0#usize (by scalar_tac)
  obtain ⟨m1, hm1, hm1v⟩ := Library.slice_index memory 1#usize (by scalar_tac)
  obtain ⟨m2, hm2, hm2v⟩ := Library.slice_index memory 2#usize (by scalar_tac)
  obtain ⟨sep1, hsep1, hsep1v⟩ := SEP_MEM_spec
  obtain ⟨s3, hs3, hs3v⟩ := array_lit_slice (N := 6#usize)
    [sep1, memory_index, memory_count, m0, m1, m2] rfl
  obtain ⟨e7, he7, he7v⟩ := Multilinear.dot_spec w6 s3 (by simp [Slice.length, hw6l, hs3v])
  obtain ⟨sep2, hsep2, hsep2v⟩ := SEP_BYTECODE_spec
  obtain ⟨s4, hs4, hs4v⟩ := array_lit_slice (N := 3#usize) [sep2, bytecode_index, bytecode_count] rfl
  obtain ⟨e9, he9, he9v⟩ := Multilinear.dot_spec w3 s4 (by simp [Slice.length, hw3l, hs4v])
  obtain ⟨e10, he10, he10v⟩ := E.add_spec e9 bytecode_share
  have hmem : memory.val = [m0, m1, m2] := by
    refine List.ext_getElem? fun i ↦ ?_
    match i with
    | 0 => simpa using hm0v
    | 1 => simpa using hm1v
    | 2 => simpa using hm2v
    | i + 3 => simp [hm']
  refine ⟨Array.to_slice (Array.make 3#usize [e2, e7, e10]), ?_, ?_⟩
  · unfold bus.framework_fingerprints
    exact (bind_of_eq hw3 _).trans ((bind_of_eq hg0 _).trans ((bind_of_eq hsep0 _).trans
      ((bind_of_eq hs1 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq hw6 _).trans
      ((bind_of_eq hm0 _).trans ((bind_of_eq hm1 _).trans ((bind_of_eq hm2 _).trans
      ((bind_of_eq hsep1 _).trans ((bind_of_eq hs3 _).trans ((bind_of_eq he7 _).trans
      ((bind_of_eq hsep2 _).trans ((bind_of_eq hs4 _).trans ((bind_of_eq he9 _).trans
      ((bind_of_eq he10 _).trans ((bind_of_eq (v := Array.to_slice
        (Array.make 3#usize [e2, e7, e10])) rfl _).trans (Whir.into_vec_ok _)))))))))))))))))
  · show [toE e2, toE e7, toE e10] = _
    rw [he2v, he7v, he10v, he9v, hw3v, hw6v, hs1v, hs3v, hs4v, fingerprints, hmem]
    simp [hsep0v, hsep1v, hsep2v, hg0v, hmi, hbi, List.map_take]
end VerifierProofs.Bus
