import VerifierProofs.KeccakGkr.Transpose
import VerifierProofs.KeccakGkr.SumsKernel
import VerifierProofs.Bus.Balance
import VerifierProofs.Layout.Consts

/-!
# A layer's sums

The helpers of `verify_layer`, each against the expression the statement's `verifyKeccakLayer`
has in its place: `total`, `projected_product`, `iota_weight`, `instance_weights`,
`layer_point`, `weights_at_local` and `round_input_weights`.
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

/-! ## Sums over a range -/

/-- A selected sum over `0..n + 1`: the sum over `0..n`, then entry `n` if it is selected. -/
theorem sumE_filterMap_range_succ (g : ℕ → Option E) (n : ℕ) :
    sumE ((List.range (n + 1)).filterMap g) = sumE ((List.range n).filterMap g) + (g n).getD 0 := by
  let := Multilinear.E.commRing
  rw [List.range_succ, List.filterMap_append, Bus.sumE_append]
  cases h : g n with
  | none => simp [h, Bus.sumE_nil]
  | some x => simp [h, Bus.sumE_nil, Bus.sumE_cons]

/-- A sum over `0..n + 1`: the sum over `0..n`, then entry `n`. -/
theorem sumE_map_range_succ (g : ℕ → E) (n : ℕ) :
    sumE ((List.range (n + 1)).map g) = sumE ((List.range n).map g) + g n := by
  rw [List.range_succ, List.map_append, List.map_singleton, Whir.sumE_append_singleton]

/-- Bit `c` of a `u64`, as the Rust tests it: `x >> c & 1 == 1`. -/
theorem u64_test (x : Std.U64) (c : Std.Usize) (hc : c.val < 64) :
    ∃ i : Std.U64, x >>> c = ok i ∧ ((i &&& 1#u64) = 1#u64 ↔ x.val.testBit c.val = true) := by
  obtain ⟨i, hi, hiv⟩ := Multilinear.u64_shr x c hc
  refine ⟨i, hi, ?_⟩
  have hv : (i &&& 1#u64).val = i.val % 2 := by
    show (i &&& 1#u64).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and, show (1#u64).bv.toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  rw [UScalar.eq_equiv, hv, hiv, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

/-- Bit `c` of a `u32`, as the Rust tests it: `x >> c & 1 == 1`. -/
theorem u32_test (x : Std.U32) (c : Std.Usize) (hc : c.val < 32) :
    ∃ i : Std.U32, x >>> c = ok i ∧ ((i &&& 1#u32) = 1#u32 ↔ x.val.testBit c.val = true) := by
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.U32, x >>> c = ok i ∧ i.val = x.val >>> c.val := by
    have : x >>> c ⦃ i => i.val = x.val >>> c.val ⦄ := by step*
    exact WP.spec_imp_exists this
  refine ⟨i, hi, ?_⟩
  have hv : (i &&& 1#u32).val = i.val % 2 := by
    show (i &&& 1#u32).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and, show (1#u32).bv.toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  rw [UScalar.eq_equiv, hv, hiv, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

/-! ## `total` -/

/-- **`total`**: the statement's `sumE`. -/
theorem total_spec (values : Slice field.E) :
    ∃ e, keccak.total values = ok e ∧ toE e = sumE (values.val.map toE) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold keccak.total
  rust_steps [hzero, Library.slice_len values]
  unfold keccak.total_loop
  refine Loops.range_loop (β := field.E) _ values.len
    (fun i acc ↦ toE acc = sumE ((values.val.take i).map toE)) _ ?_ ?_ 0#usize zero (by simp)
    (by simpa [sumE] using hzerov)
  · rintro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [hinv, hi, List.take_of_length_le (by simp)]
  · rintro i acc hi hinv
    have hi0 : i.val < values.val.length := by simpa using hi
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨x, hx, hxv⟩ := Library.slice_index values i hi0
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc x
    refine ⟨i', acc', hi', (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans
      ((bind_of_eq hacc' _).trans rfl)), ?_⟩
    rw [hacc'v, hinv, hi', List.take_add_one, hxv, Option.toList_some, List.map_append,
      List.map_singleton, Whir.sumE_append_singleton]

/-! ## `projected_product` -/

/-- `RMFE_PROJECT`: the statement's `rmfeProject`, mask by mask. -/
theorem rmfe_project_at : ∀ i : Fin 16,
    rmfeProject[i.val]? = some (keccak.RMFE_PROJECT.val[i.val]!).val := by
  unfold keccak.RMFE_PROJECT
  decide

/-- The inner loop of `projected_product`: the sum of the instance weights whose mask has
bit `c`. -/
theorem projected_functional (mu : Slice field.E) (c : Std.Usize) (zero : field.E)
    (hzero : toE zero = 0) (hmu : mu.length = 16) (hc : c.val < 64) :
    ∃ e, keccak.projected_product_loop0_loop0 { start := 0#usize, «end» := 16#usize } mu c zero =
        ok e ∧
      toE e = sumE ((List.zip (mu.val.map toE) rmfeProject).filterMap fun (m, mask) ↦
        if mask.testBit c.val then some m else none) := by
  let := Multilinear.E.commRing
  have hmu' : mu.val.length = 16 := hmu
  generalize hZ : List.zip (mu.val.map toE) rmfeProject = Z
  have hZl : Z.length = 16 := by rw [← hZ]; simp [hmu', rmfeProject]
  unfold keccak.projected_product_loop0_loop0
  refine Loops.range_loop (β := field.E) _ 16#usize
    (fun i acc ↦ toE acc = sumE ((Z.take i).filterMap fun (m, mask) ↦
      if mask.testBit c.val then some m else none)) _ ?_ ?_ 0#usize zero (by simp)
    (by simpa [sumE] using hzero)
  · rintro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [hinv, hi, List.take_of_length_le (by rw [hZl]; rfl)]
  · rintro i acc hi hinv
    have hi16 : i.val < 16 := by simpa using hi
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hidx := Keccak256Proofs.array_index_eq keccak.RMFE_PROJECT i hi16
    have htab := rmfe_project_at ⟨i.val, hi16⟩
    generalize keccak.RMFE_PROJECT.val[i.val]! = mask at hidx htab
    obtain ⟨sh, hsh, hbit⟩ := u64_test mask c hc
    obtain ⟨m, hm, hmv⟩ := Library.slice_index mu i (by omega)
    have hget : Z[i.val]? = some (toE m, mask.val) := by
      rw [← hZ, List.getElem?_zip_eq_some]
      exact ⟨by simp [hmv], htab⟩
    by_cases hb : mask.val.testBit c.val = true
    · obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc m
      refine ⟨i', acc', hi', (bind_of_eq hnext _).trans ((bind_of_eq hidx _).trans
        ((bind_of_eq hsh _).trans ((bind_of_eq (v := sh &&& 1#u64) rfl _).trans
        ((ite_eq_left (hbit.2 hb)).trans ((bind_of_eq hm _).trans ((bind_of_eq hacc' _).trans rfl)))))),
        ?_⟩
      rw [hacc'v, hinv, hi', List.take_add_one, hget, Option.toList_some, List.filterMap_append,
        Bus.sumE_append]
      simp [hb, Bus.sumE_cons, Bus.sumE_nil]
    · refine ⟨i', acc, hi', (bind_of_eq hnext _).trans ((bind_of_eq hidx _).trans
        ((bind_of_eq hsh _).trans ((bind_of_eq (v := sh &&& 1#u64) rfl _).trans
        ((ite_eq_right (mt hbit.1 hb)).trans rfl)))), ?_⟩
      rw [hinv, hi', List.take_add_one, hget, Option.toList_some, List.filterMap_append,
        Bus.sumE_append]
      simp [hb, Bus.sumE_nil]

/-- **`projected_product`**: the projection of the product polynomial, as `verifyKeccakLayer`
writes it. The Rust indexes the `PRODUCT_BITS` coefficients and the `PACK` instance weights. -/
theorem projected_product_spec (product mu : Slice field.E) (hproduct : product.length = productBits)
    (hmu : mu.length = 16) :
    ∃ e, keccak.projected_product product mu = ok e ∧
      toE e = sumE ((List.range productBits).map fun c ↦
        sumE ((List.zip (mu.val.map toE) rmfeProject).filterMap fun (m, mask) ↦
          if mask.testBit c then some m else none) * (product.val.map toE).getD c 0) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  have hproduct' : product.val.length = 47 := hproduct
  unfold keccak.projected_product
  rust_steps [hzero, PRODUCT_BITS_eq]
  unfold keccak.projected_product_loop0
  refine Loops.range_loop (β := field.E) _ 47#usize
    (fun c acc ↦ toE acc = sumE ((List.range c).map fun c ↦
      sumE ((List.zip (mu.val.map toE) rmfeProject).filterMap fun (m, mask) ↦
        if mask.testBit c then some m else none) * (product.val.map toE).getD c 0))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [sumE] using hzerov)
  · rintro c acc hc hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge c _ hc.ge) _).trans rfl, ?_⟩
    rw [hinv, hc]
    rfl
  · rintro c acc hc hinv
    have hc47 : c.val < 47 := by simpa using hc
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    obtain ⟨f, hf, hfv⟩ := projected_functional mu c zero hzerov hmu (by omega)
    obtain ⟨x, hx, hxv⟩ := Library.slice_index product c (by
      show c.val < product.val.length
      omega)
    obtain ⟨e, he, hev⟩ := E.mul_spec f x
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e
    refine ⟨c', acc', hc', (bind_of_eq hnext _).trans ((bind_of_eq PACK_eq _).trans
      ((bind_of_eq hf _).trans ((bind_of_eq hx _).trans ((bind_of_eq he _).trans
      ((bind_of_eq hacc' _).trans rfl))))), ?_⟩
    have hget : (product.val.map toE).getD c.val 0 = toE x := by
      simp [List.getD_eq_getElem?_getD, hxv]
    rw [hacc'v, hinv, hev, hfv, hc', sumE_map_range_succ, hget]

/-! ## `iota_weight` -/

/-- The inner loop of `iota_weight`: the sum of the weights of lane `0` at the bits of a round
constant. -/
theorem iota_flipped (weights : Slice field.E) (constant : Std.U64) (zero : field.E)
    (hzero : toE zero = 0) (hweights : 64 ≤ weights.length) :
    ∃ e, keccak.iota_weight_loop0_loop0 { start := 0#usize, «end» := 64#usize } weights constant
        zero = ok e ∧
      toE e = sumE ((List.range 64).filterMap fun z ↦
        if constant.val.testBit z then some ((weights.val.map toE).getD z 0) else none) := by
  let := Multilinear.E.commRing
  have hweights' : 64 ≤ weights.val.length := hweights
  unfold keccak.iota_weight_loop0_loop0
  refine Loops.range_loop (β := field.E) _ 64#usize
    (fun z acc ↦ toE acc = sumE ((List.range z).filterMap fun z ↦
      if constant.val.testBit z then some ((weights.val.map toE).getD z 0) else none))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [sumE] using hzero)
  · rintro z acc hz hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge z _ hz.ge) _).trans rfl, ?_⟩
    rw [hinv, hz]
    rfl
  · rintro z acc hz hinv
    have hz64 : z.val < 64 := by simpa using hz
    obtain ⟨z', hz', hnext⟩ := Keccak256Proofs.range_next_lt z _ hz
    obtain ⟨sh, hsh, hbit⟩ := u64_test constant z hz64
    obtain ⟨w, hw, hwv⟩ := Library.slice_index weights z (by omega)
    have hget : (weights.val.map toE).getD z.val 0 = toE w := by
      simp [List.getD_eq_getElem?_getD, hwv]
    by_cases hb : constant.val.testBit z.val = true
    · obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc w
      refine ⟨z', acc', hz', (bind_of_eq hnext _).trans ((bind_of_eq hsh _).trans
        ((bind_of_eq (v := sh &&& 1#u64) rfl _).trans ((ite_eq_left (hbit.2 hb)).trans
        ((bind_of_eq hw _).trans ((bind_of_eq hacc' _).trans rfl))))), ?_⟩
      rw [hacc'v, hinv, hz', sumE_filterMap_range_succ, hget]
      simp [hb]
    · refine ⟨z', acc, hz', (bind_of_eq hnext _).trans ((bind_of_eq hsh _).trans
        ((bind_of_eq (v := sh &&& 1#u64) rfl _).trans ((ite_eq_right (mt hbit.1 hb)).trans rfl))), ?_⟩
      rw [hinv, hz', sumE_filterMap_range_succ]
      simp [hb]

/-- A round constant, as the statement's. -/
theorem rc_at (i : ℕ) (hi : i < 24) :
    (keccakRC.getD i 0).toNat = (hash.KECCAK_RC.val[i]!).val := by
  rw [← Hash.Permutation.rc_lanes]
  have hl : i < hash.KECCAK_RC.val.length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    getElem!_pos hash.KECCAK_RC.val i hl]
  rfl

/-- **`iota_weight`**: the weight iota's flips carry, as `verifyKeccakLayer` writes it. The
point is a pack then a segment, the layer is one of the `keccakDepth`, and lane `0` has its
`64` weights. -/
theorem iota_weight_spec (shape : keccak.KeccakShape) (logSteps : ℕ) (step : Std.Usize)
    (point weights : Slice field.E) (hshape : ShapeRep shape logSteps) (hpack : 4 ≤ logSteps)
    (hstep : step.val < keccakDepth)
    (hpoint : point.length = logSteps - 4 + keccakSegmentBits) (hweights : 64 ≤ weights.length) :
    ∃ e, keccak.iota_weight shape step point weights = ok e ∧
      toE e = sumE ((List.range keccakSegments).map fun segment ↦
        (eqKernel ((point.val.map toE).drop (logSteps - 4))).getD segment 0 *
          sumE ((List.range 64).filterMap fun z ↦
            if (keccakRC.getD (keccakDepth * (segment + 1) - step.val - 1) 0).toNat.testBit z
            then some ((weights.val.map toE).getD z 0) else none)) := by
  let := Multilinear.E.commRing
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  have hls := hshape.logSteps
  have hdepth : shape.depth.val = 12 := hshape.depth
  have hpoint' : point.val.length = logSteps - 4 + 1 := hpoint
  have hweights' : 64 ≤ weights.val.length := hweights
  obtain ⟨pb, hpb, hpbv⟩ := Multilinear.usize_sub shape.log_steps 4#usize (by scalar_tac)
  have hpbv' : pb.val = logSteps - 4 := by rw [hpbv, hls]; rfl
  obtain ⟨tail, htail, htailv⟩ := Library.slice_index_from point pb (by
    show pb.val ≤ point.val.length
    omega)
  have htl : tail.val.length = 1 := by rw [htailv, List.length_drop]; omega
  obtain ⟨segments, hsegments, hsegmentsv⟩ := Multilinear.eq_kernel_spec tail (by
    show 2 ^ tail.val.length ≤ Usize.max
    rw [htl]
    scalar_tac)
  have hsegl : segments.val.length = 2 := by
    have := congrArg List.length hsegmentsv
    rw [List.length_map, Bus.eqKernel_length, List.length_map, htl] at this
    exact this
  have hsegs : keccak.KeccakShape.segments shape = ok 2#usize := by
    refine usize_ok_of_val _ ?_
    unfold keccak.KeccakShape.segments hash.ROUNDS
    step*
  obtain ⟨n, hn, hnv⟩ := Whir.Queries.usize_min (Slice.len segments) 2#usize
  have hnv' : n.val = 2 := by rw [hnv]; simp [hsegl]
  have hkernel : eqKernel ((point.val.map toE).drop (logSteps - 4)) = segments.val.map toE := by
    rw [hsegmentsv, htailv, List.map_drop, hpbv']
  rw [hkernel]
  unfold keccak.iota_weight
  have hpack_bits : keccak.KeccakShape.pack_bits shape = ok pb := by
    unfold keccak.KeccakShape.pack_bits
    rw [PACK_BITS_eq]
    exact hpb
  rust_steps [hpack_bits, htail, hsegments, hzero, Library.vec_len segments, hsegs, hn]
  unfold keccak.iota_weight_loop0
  refine Loops.range_loop (β := field.E) _ n
    (fun i acc ↦ toE acc = sumE ((List.range i).map fun segment ↦
      (segments.val.map toE).getD segment 0 *
        sumE ((List.range 64).filterMap fun z ↦
          if (keccakRC.getD (keccakDepth * (segment + 1) - step.val - 1) 0).toNat.testBit z
          then some ((weights.val.map toE).getD z 0) else none)))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [sumE] using hzerov)
  · rintro i acc hi hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [hinv, hi, hnv']
    rfl
  · rintro i acc hi hinv
    have hi2 : i.val < 2 := by omega
    have hstep' : step.val < 12 := hstep
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add i 1#usize (by scalar_tac)
    obtain ⟨i2, hi2', hi2v⟩ := Multilinear.usize_mul shape.depth i1 (by scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := Multilinear.usize_sub i2 step (by scalar_tac)
    obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_sub i3 1#usize (by scalar_tac)
    have hi4v' : i4.val = keccakDepth * (i.val + 1) - step.val - 1 := by
      rw [hi4v, hi3v, hi2v, hi1v, hdepth]
      rfl
    have hi424 : i4.val < 24 := by
      rw [hi4v, hi3v, hi2v, hi1v, hdepth]
      scalar_tac
    have hrc := Keccak256Proofs.array_index_eq hash.KECCAK_RC i4 hi424
    obtain ⟨f, hf, hfv⟩ := iota_flipped weights (hash.KECCAK_RC.val[i4.val]!) zero hzerov hweights
    obtain ⟨x, hx, hxv⟩ := Library.vec_index segments i (by
      show i.val < segments.val.length
      omega)
    obtain ⟨e, he, hev⟩ := E.mul_spec x f
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e
    refine ⟨i', acc', hi', (bind_of_eq hnext _).trans ((bind_of_eq hi1 _).trans
      ((bind_of_eq hi2' _).trans ((bind_of_eq hi3 _).trans ((bind_of_eq hi4 _).trans
      ((bind_of_eq hrc _).trans ((bind_of_eq hf _).trans ((bind_of_eq hx _).trans
      ((bind_of_eq he _).trans ((bind_of_eq hacc' _).trans rfl))))))))), ?_⟩
    have hget : (segments.val.map toE).getD i.val 0 = toE x := by
      simp [List.getD_eq_getElem?_getD, hxv]
    rw [hacc'v, hinv, hev, hfv, hi', sumE_map_range_succ, hget, ← hi4v', rc_at _ hi424]

/-! ## `instance_weights` -/

/-- `RMFE_EMBED`: the statement's `rmfeEmbed`, embedding by embedding. -/
theorem rmfe_embed_at : ∀ i : Fin 16,
    rmfeEmbed[i.val]? = some (keccak.RMFE_EMBED.val[i.val]!).val := by
  unfold keccak.RMFE_EMBED
  decide

/-- The statement's powers, entry by entry. -/
theorem powersFrom_getElem? (base : E) :
    ∀ (n : ℕ) (acc : E) (k : ℕ), k < n →
      (powersFrom acc base n)[k]? = some (acc * Multilinear.E.npow base k) := by
  let := Multilinear.E.commRing
  intro n
  induction n with
  | zero => intro acc k hk; omega
  | succ n ih =>
    intro acc k hk
    cases k with
    | zero => simp [powersFrom, Multilinear.E.npow]
    | succ k =>
      rw [powersFrom, List.getElem?_cons_succ, ih _ k (by omega), Multilinear.E.npow]
      exact congrArg some (by ring)

/-- The first loop of `instance_weights`: the powers of `s`. -/
theorem instance_powers (s : field.E) (ones : Array field.E 24#usize)
    (hones : ∀ x ∈ ones.val, toE x = 1) :
    ∃ a, keccak.instance_weights_loop0 { start := 1#usize, «end» := keccak.EMBED_BITS } s ones =
        ok a ∧
      ∀ k < 24, a.val[k]?.map toE = some ((powers (toE s) embedBits).getD k 0) := by
  let := Multilinear.E.commRing
  have hpow : ∀ k < 24, (powers (toE s) embedBits).getD k 0 = Multilinear.E.npow (toE s) k := by
    intro k hk
    rw [powers, List.getD_eq_getElem?_getD, powersFrom_getElem? _ embedBits _ _ hk,
      Option.getD_some, one_mul]
  rw [EMBED_BITS_eq]
  unfold keccak.instance_weights_loop0
  refine Loops.range_loop (β := Array field.E 24#usize) _ 24#usize
    (fun b a ↦ 1 ≤ b ∧ ∀ k < b, a.val[k]?.map toE = some (Multilinear.E.npow (toE s) k))
    _ ?_ ?_ 1#usize ones (by simp) ⟨by simp, ?_⟩
  · rintro b a hb ⟨-, hinv⟩
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge b _ hb.ge) _).trans rfl, ?_⟩
    intro k hk
    rw [hinv k (by rw [hb]; exact hk), hpow k hk]
  · rintro b a hb ⟨hb1, hinv⟩
    have hb24 : b.val < 24 := by simpa using hb
    have hal : a.val.length = 24 := by simp
    obtain ⟨b', hb', hnext⟩ := Keccak256Proofs.range_next_lt b _ hb
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_sub b 1#usize (by scalar_tac)
    have hiv' : i.val = b.val - 1 := hiv
    obtain ⟨x, hx, hxv⟩ := Layout.array_index a i (by omega)
    obtain ⟨e, he, hev⟩ := E.mul_spec x s
    obtain ⟨a', ha', ha'v⟩ := Layout.array_update a b e (by omega)
    refine ⟨b', a', hb', (bind_of_eq hnext _).trans ((bind_of_eq hi _).trans
      ((bind_of_eq hx _).trans ((bind_of_eq he _).trans ((bind_of_eq ha' _).trans rfl)))),
      by omega, ?_⟩
    intro k hk
    rw [ha'v, List.getElem?_set]
    split_ifs with hkb hlt
    · have hprev := hinv i.val (by omega)
      rw [hxv, Option.map_some, Option.some.injEq] at hprev
      rw [Option.map_some, hev, hprev, ← hkb, hiv',
        show b.val = (b.val - 1) + 1 by omega, Multilinear.E.npow]
      simp
    · omega
    · exact hinv k (by omega)
  · intro k hk
    have hk0 : k = 0 := by
      have : k < 1 := hk
      omega
    subst hk0
    have h0 : 0 < ones.val.length := by simp
    rw [List.getElem?_eq_getElem h0, Option.map_some, hones _ (List.getElem_mem h0)]
    rfl

/-- The inner loop of `instance_weights`: an embedding at `s`, from the powers of `s`. -/
theorem instance_weight (pw : Array field.E 24#usize) (P : ℕ → E)
    (hpw : ∀ k < 24, pw.val[k]?.map toE = some (P k)) (i : Std.Usize) (hi : i.val < 16)
    (zero : field.E) (hzero : toE zero = 0) :
    ∃ e, keccak.instance_weights_loop1_loop0 { start := 0#usize, «end» := keccak.EMBED_BITS } pw i
        zero = ok e ∧
      toE e = sumE ((List.range embedBits).filterMap fun b ↦
        if (keccak.RMFE_EMBED.val[i.val]!).val.testBit b then some (P b) else none) := by
  let := Multilinear.E.commRing
  rw [EMBED_BITS_eq]
  unfold keccak.instance_weights_loop1_loop0
  refine Loops.range_loop (β := field.E) _ 24#usize
    (fun b acc ↦ toE acc = sumE ((List.range b).filterMap fun b ↦
      if (keccak.RMFE_EMBED.val[i.val]!).val.testBit b then some (P b) else none))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [sumE] using hzero)
  · rintro b acc hb hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge b _ hb.ge) _).trans rfl, ?_⟩
    rw [hinv, hb]
    rfl
  · rintro b acc hb hinv
    have hb24 : b.val < 24 := by simpa using hb
    obtain ⟨b', hb', hnext⟩ := Keccak256Proofs.range_next_lt b _ hb
    have hidx := Keccak256Proofs.array_index_eq keccak.RMFE_EMBED i hi
    obtain ⟨sh, hsh, hbit⟩ := u32_test (keccak.RMFE_EMBED.val[i.val]!) b (by omega)
    obtain ⟨x, hx, hxv⟩ := Layout.array_index pw b (by simpa using hb24)
    have hget : toE x = P b.val := by
      have := hpw b.val hb24
      rw [hxv, Option.map_some, Option.some.injEq] at this
      exact this
    by_cases hbt : (keccak.RMFE_EMBED.val[i.val]!).val.testBit b.val = true
    · obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc x
      refine ⟨b', acc', hb', (bind_of_eq hnext _).trans ((bind_of_eq hidx _).trans
        ((bind_of_eq hsh _).trans ((bind_of_eq (v := sh &&& 1#u32) rfl _).trans
        ((ite_eq_left (hbit.2 hbt)).trans ((bind_of_eq hx _).trans ((bind_of_eq hacc' _).trans rfl)))))),
        ?_⟩
      rw [hacc'v, hinv, hb', sumE_filterMap_range_succ, hget, ite_eq_left hbt, Option.getD_some]
    · refine ⟨b', acc, hb', (bind_of_eq hnext _).trans ((bind_of_eq hidx _).trans
        ((bind_of_eq hsh _).trans ((bind_of_eq (v := sh &&& 1#u32) rfl _).trans
        ((ite_eq_right (mt hbit.1 hbt)).trans rfl)))), ?_⟩
      rw [hinv, hb', sumE_filterMap_range_succ, ite_eq_right hbt, Option.getD_none, add_zero]

/-- **`instance_weights`**: the statement's `keccakInstanceWeights`, one weight per instance of
a pack. -/
theorem instance_weights_spec (s : field.E) :
    ∃ v : alloc.vec.Vec field.E, keccak.instance_weights s = ok v ∧ v.length = 16 ∧
      toEs v = keccakInstanceWeights (toE s) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  obtain ⟨ones, hones, honesv⟩ := Keccak256Proofs.array_repeat 24#usize field.E.Insts.CoreCloneClone
    (fun _ ↦ rfl) one
  obtain ⟨pw, hpw, hpwv⟩ := instance_powers s ones (by
    intro x hx
    rw [honesv] at hx
    rw [List.eq_of_mem_replicate hx, honev])
  unfold keccak.instance_weights
  rust_steps [hone, hones, hpw, PACK_eq, Whir.with_capacity_ok field.E 16#usize]
  unfold keccak.instance_weights_loop1
  generalize hF : (fun e : ℕ ↦ sumE ((List.range embedBits).filterMap fun b ↦
    if e.testBit b then some ((powers (toE s) embedBits).getD b 0) else none)) = F
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ 16#usize
    (fun i (w : alloc.vec.Vec field.E) ↦ w.val.length = i ∧
      w.val.map toE = (rmfeEmbed.take i).map F)
    (fun v ↦ v.length = 16 ∧ toEs v = keccakInstanceWeights (toE s)) ?_ ?_ 0#usize
    (Slice.new field.E) (by simp) ⟨by simp, by simp⟩
  · rintro i w hi ⟨hl, hinv⟩
    refine ⟨w, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_, ?_⟩
    · show w.val.length = 16
      rw [hl, hi]
      rfl
    · rw [toEs, hinv, hi, keccakInstanceWeights, ← hF]
      rfl
  · rintro i w hi ⟨hl, hinv⟩
    have hi16 : i.val < 16 := by simpa using hi
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨e, he, hev⟩ := instance_weight pw _ hpwv i hi16 zero hzerov
    obtain ⟨w', hw', hw'v⟩ := Loops.vec_push w e (by
      show w.val.length < Usize.max
      scalar_tac)
    refine ⟨i', w', hi', (bind_of_eq hnext _).trans ((bind_of_eq hzero _).trans
      ((bind_of_eq he _).trans ((bind_of_eq hw' _).trans rfl))), ?_, ?_⟩
    · rw [hw'v, List.length_append, hl, hi']
      rfl
    · rw [hw'v, List.map_append, hinv, hi', List.take_add_one, rmfe_embed_at ⟨i.val, hi16⟩,
        Option.toList_some, List.map_append, List.map_singleton, List.map_singleton, hev, ← hF]

/-! ## `layer_point` -/

/-- `POINT_OFFSET`: the statement's `keccakPointOffset`. -/
theorem POINT_OFFSET_spec : ∃ c, keccak.POINT_OFFSET = ok c ∧ toE c = keccakPointOffset := by
  have hsh : (1#u64 <<< 61#i32 : RustM Std.U64) = ok 2305843009213693952#u64 := by rfl
  obtain ⟨c, hc, hcv⟩ := E.new_spec 2305843009213693952#u64 0#u64 0#u64
  refine ⟨c, ?_, ?_⟩
  · unfold keccak.POINT_OFFSET
    exact (bind_of_eq hsh _).trans hc
  · rw [hcv]
    rfl

/-- `Y_INV`: the statement's `yInv`. -/
theorem Y_INV_spec : ∃ c, keccak.Y_INV = ok c ∧ toE c = yInv := by
  obtain ⟨c, hc, hcv⟩ := E.new_spec 1#u64 0#u64 1#u64
  refine ⟨c, ?_, ?_⟩
  · unfold keccak.Y_INV
    exact hc
  · rw [hcv]
    rfl

/-- **`layer_point`**: the statement's `keccakLayerPoint`. -/
theorem layer_point_spec (t : field.E) :
    ∃ s, keccak.layer_point t = ok s ∧ toE s = keccakLayerPoint (toE t) := by
  obtain ⟨e, he, hev⟩ := E.square_spec t
  obtain ⟨e1, he1, he1v⟩ := E.add_spec e t
  obtain ⟨e2, he2, he2v⟩ := POINT_OFFSET_spec
  obtain ⟨e3, he3, he3v⟩ := E.add_spec e1 e2
  obtain ⟨e4, he4, he4v⟩ := Y_INV_spec
  obtain ⟨e5, he5, he5v⟩ := E.mul_spec e3 e4
  refine ⟨e5, ?_, by rw [he5v, he3v, he1v, hev, he2v, he4v, keccakLayerPoint]⟩
  unfold keccak.layer_point
  exact (bind_of_eq he _).trans ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans
    ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans he5))))

/-! ## The local point's two tables -/

/-- `a / b` on `usize`. -/
theorem usize_div (a b : Std.Usize) (hb : 0 < b.val) :
    ∃ c : Std.Usize, a / b = ok c ∧ c.val = a.val / b.val := by
  have : a / b ⦃ c => c.val = a.val / b.val ⦄ := by step*
  exact WP.spec_imp_exists this

/-- `a % b` on `usize`. -/
theorem usize_mod (a b : Std.Usize) (hb : 0 < b.val) :
    ∃ c : Std.Usize, a % b = ok c ∧ c.val = a.val % b.val := by
  have : a % b ⦃ c => c.val = a.val % b.val ⦄ := by step*
  exact WP.spec_imp_exists this

/-- An entry of a slice of scalars, as the statement reads it. -/
theorem getD_map_toE (l : List field.E) (i : ℕ) (x : field.E) (h : l[i]? = some x) :
    (l.map toE).getD i 0 = toE x := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The local point is a bit `z` of six coordinates, then a lane of five: the tables have `64`
and `32` entries. -/
theorem local_parts («local» : List E) (hlocal : «local».length = keccakLocalBits) :
    («local».take 6).length = 6 ∧ («local».drop 6).length = 5 := by
  have h11 : «local».length = 11 := hlocal
  rw [List.length_take, List.length_drop, h11]
  exact ⟨rfl, rfl⟩

/-- The tables of the local point's two parts, as slices: their sizes. -/
theorem local_lengths (eq_z eq_lane : Slice field.E) («local» : List E)
    (hlocal : «local».length = keccakLocalBits)
    (hz : eq_z.val.map toE = eqKernel («local».take 6))
    (hlane : eq_lane.val.map toE = eqKernel («local».drop 6)) :
    eq_z.val.length = 64 ∧ eq_lane.val.length = 32 := by
  obtain ⟨hp, hq⟩ := local_parts «local» hlocal
  have h1 := congrArg List.length hz
  have h2 := congrArg List.length hlane
  rw [List.length_map, Bus.eqKernel_length, hp] at h1
  rw [List.length_map, Bus.eqKernel_length, hq] at h2
  exact ⟨h1, h2⟩

/-! ## `weights_at_local` -/

/-- **`weights_at_local`**: the weights at the local point, as `verifyKeccakLayer` writes them,
given the equality tables of the point's two parts, the bit `z` (six coordinates) and the lane. -/
theorem weights_at_local_spec (weights eq_z eq_lane : Slice field.E) («local» : List E)
    (hweights : weights.length = keccakBits) (hlocal : «local».length = keccakLocalBits)
    (hz : eq_z.val.map toE = eqKernel («local».take 6))
    (hlane : eq_lane.val.map toE = eqKernel («local».drop 6)) :
    ∃ e, keccak.weights_at_local weights eq_z eq_lane = ok e ∧
      toE e = dot ((eqKernel «local»).take keccakBits) (weights.val.map toE) := by
  let := Multilinear.E.commRing
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  have hweights' : weights.val.length = 1600 := hweights
  obtain ⟨hp, hq⟩ := local_parts «local» hlocal
  obtain ⟨hzl, hll⟩ := local_lengths eq_z eq_lane «local» hlocal hz hlane
  have hEKl : (eqKernel «local»).length = 2048 := by
    rw [Bus.eqKernel_length, hlocal]
    rfl
  have hchunk : ∀ l c, (eqKernel («local».drop 6))[l]? = some c →
      ((eqKernel «local»).drop (64 * l)).take 64 = (eqKernel («local».take 6)).map (· * c) := by
    intro l c h
    have := eqKernel_chunk («local».take 6) («local».drop 6) l c h
    rw [List.take_append_drop, hp] at this
    exact this
  have hdc : core.num.Usize.div_ceil (Slice.len weights) 64#usize = ok 25#usize := by
    refine usize_ok_of_val _ ?_
    have hlen : (Slice.len weights).val = 1600 := by simpa using hweights'
    unfold core.num.Usize.div_ceil
    step*
  obtain ⟨n, hn, hnv⟩ := Whir.Queries.usize_min 25#usize (Slice.len eq_lane)
  have hnv' : n.val = 25 := by
    rw [hnv]
    simp [hll]
  unfold keccak.weights_at_local
  rust_steps [hzero, Library.slice_len weights, hdc, Library.slice_len eq_lane, hn]
  unfold keccak.weights_at_local_loop
  refine Loops.range_loop (β := field.E) _ n
    (fun l acc ↦ toE acc =
      dot ((eqKernel «local»).take (64 * l)) ((weights.val.map toE).take (64 * l)))
    _ ?_ ?_ 0#usize zero (by simp) (by simpa [dot] using hzerov)
  · rintro l acc hl hinv
    refine ⟨acc, (bind_of_eq (Keccak256Proofs.range_next_ge l _ hl.ge) _).trans rfl, ?_⟩
    rw [hinv, hl, hnv', List.take_of_length_le (l := weights.val.map toE) (by simp [hweights'])]
    rfl
  · rintro l acc hl hinv
    have hl25 : l.val < 25 := by omega
    obtain ⟨l', hl', hnext⟩ := Keccak256Proofs.range_next_lt l _ hl
    obtain ⟨c, hc, hcv⟩ := Library.slice_index eq_lane l (by
      show l.val < eq_lane.val.length
      omega)
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_mul 64#usize l (by scalar_tac)
    have hiv' : i.val = 64 * l.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add i 64#usize (by scalar_tac)
    obtain ⟨i3, hi3, hi3v⟩ := Whir.Queries.usize_min i1 (Slice.len weights)
    have hi3v' : i3.val = 64 * l.val + 64 := by
      rw [hi3v, hi1v, hiv', Slice.len_val]
      show min (64 * l.val + 64) weights.val.length = _
      omega
    obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.slice_index_range weights i i3 (by omega) (by
      show i3.val ≤ weights.val.length
      omega)
    have hsl : s.val.map toE = ((weights.val.map toE).drop (64 * l.val)).take 64 := by
      rw [hsv, List.slice, List.map_take, List.map_drop, hiv', hi3v', Nat.add_sub_cancel_left]
    obtain ⟨e1, he1, he1v⟩ := Multilinear.dot_spec eq_z s (by
      show eq_z.val.length = s.val.length
      have := congrArg List.length hsl
      rw [List.length_map, List.length_take, List.length_drop, List.length_map, hweights'] at this
      omega)
    obtain ⟨e2, he2, he2v⟩ := E.mul_spec c e1
    obtain ⟨acc', hacc', hacc'v⟩ := E.add_assign_spec acc e2
    refine ⟨l', acc', hl', (bind_of_eq hnext _).trans ((bind_of_eq hc _).trans
      ((bind_of_eq hi _).trans ((bind_of_eq hi1 _).trans
      ((bind_of_eq (Library.slice_len weights) _).trans ((bind_of_eq hi3 _).trans
      ((bind_of_eq hs _).trans ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans
      ((bind_of_eq hacc' _).trans rfl))))))))), ?_⟩
    have hcq : (eqKernel («local».drop 6))[l.val]? = some (toE c) := by
      rw [← hlane, List.getElem?_map, hcv]
      rfl
    rw [hacc'v, hinv, he2v, he1v, hl', Nat.mul_add, Nat.mul_one, List.take_add, List.take_add,
      dot_append _ _ _ _ (by
        rw [List.length_take, List.length_take, hEKl, List.length_map, hweights']
        omega),
      hchunk _ _ hcq, dot_map_mul, hz, hsl]

/-! ## `round_input_weights` -/

/-- The first loop of `round_input_weights`: each lane's weight, from the lanes `4` and `3`
columns along. -/
theorem round_lane_weights (eq_lane : Slice field.E) (beta : field.E)
    (zeros : Array field.E 25#usize) (hll : eq_lane.val.length = 32) :
    ∃ a, keccak.round_input_weights_loop0 { start := 0#usize, «end» := hash.STATE_LANES } eq_lane
        beta zeros = ok a ∧
      ∀ l < 25, a.val[l]?.map toE = some ((eq_lane.val.map toE).getD l 0 +
        toE beta * ((eq_lane.val.map toE).getD (alongLane l 4) 0 +
          toE beta * (eq_lane.val.map toE).getD (alongLane l 3) 0)) := by
  rw [STATE_LANES_eq]
  unfold keccak.round_input_weights_loop0
  refine Loops.range_loop (β := Array field.E 25#usize) _ 25#usize
    (fun n a ↦ ∀ l < n, a.val[l]?.map toE = some ((eq_lane.val.map toE).getD l 0 +
      toE beta * ((eq_lane.val.map toE).getD (alongLane l 4) 0 +
        toE beta * (eq_lane.val.map toE).getD (alongLane l 3) 0)))
    _ ?_ ?_ 0#usize zeros (by simp) (by
      intro l hl
      simp at hl)
  · rintro n a hn hinv
    exact ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge n _ hn.ge) _).trans rfl,
      fun l hl ↦ hinv l (by rw [hn]; exact hl)⟩
  · rintro n a hn hinv
    have hn25 : n.val < 25 := by simpa using hn
    have h4 := alongLane_lt n.val 4 hn25
    have h3 := alongLane_lt n.val 3 hn25
    obtain ⟨n', hn', hnext⟩ := Keccak256Proofs.range_next_lt n _ hn
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_mul 64#usize n (by scalar_tac)
    have hiv' : i.val = 64 * n.val := hiv
    obtain ⟨j4, hj4, hj4v⟩ := along_spec i 4#usize (by rw [hiv']; omega) (by scalar_tac)
    obtain ⟨l4, hl4, hl4v⟩ := usize_div j4 64#usize (by scalar_tac)
    have hl4v' : l4.val = alongLane n.val 4 := by
      rw [hl4v, hj4v, hiv']
      exact keccakAlong_div _ _
    obtain ⟨s4, hs4, hs4v⟩ := Library.slice_index eq_lane l4 (by
      show l4.val < eq_lane.val.length
      omega)
    obtain ⟨j3, hj3, hj3v⟩ := along_spec i 3#usize (by rw [hiv']; omega) (by scalar_tac)
    obtain ⟨l3, hl3, hl3v⟩ := usize_div j3 64#usize (by scalar_tac)
    have hl3v' : l3.val = alongLane n.val 3 := by
      rw [hl3v, hj3v, hiv']
      exact keccakAlong_div _ _
    obtain ⟨s3, hs3, hs3v⟩ := Library.slice_index eq_lane l3 (by
      show l3.val < eq_lane.val.length
      omega)
    obtain ⟨e, he, hev⟩ := Library.slice_index eq_lane n (by
      show n.val < eq_lane.val.length
      omega)
    obtain ⟨e1, he1, he1v⟩ := E.mul_spec beta s3
    obtain ⟨e2, he2, he2v⟩ := E.add_spec s4 e1
    obtain ⟨e3, he3, he3v⟩ := E.mul_spec beta e2
    obtain ⟨e4, he4, he4v⟩ := E.add_spec e e3
    have hal : a.val.length = 25 := by simp
    obtain ⟨a', ha', ha'v⟩ := Layout.array_update a n e4 (by omega)
    refine ⟨n', a', hn', (bind_of_eq hnext _).trans ((bind_of_eq hi _).trans
      ((bind_of_eq hj4 _).trans ((bind_of_eq hl4 _).trans ((bind_of_eq hs4 _).trans
      ((bind_of_eq hj3 _).trans ((bind_of_eq hl3 _).trans ((bind_of_eq hs3 _).trans
      ((bind_of_eq he _).trans ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans
      ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans ((bind_of_eq ha' _).trans
      rfl))))))))))))), ?_⟩
    intro l hl
    rw [ha'v, List.getElem?_set]
    split_ifs with hln hlt
    · rw [Option.map_some, he4v, he3v, he2v, he1v, ← hln, ← hl4v', ← hl3v',
        getD_map_toE _ _ _ hs4v, getD_map_toE _ _ _ hs3v, getD_map_toE _ _ _ hev]
    · omega
    · exact hinv l (by omega)

/-- **`round_input_weights`**: the weights of the claim on the state before chi, as
`verifyKeccakLayer` writes them, given the equality tables of the local point's two parts. -/
theorem round_input_weights_spec (eq_lane eq_z : Slice field.E) (beta : field.E)
    («local» : List E) (hlocal : «local».length = keccakLocalBits)
    (hz : eq_z.val.map toE = eqKernel («local».take 6))
    (hlane : eq_lane.val.map toE = eqKernel («local».drop 6)) :
    ∃ v : alloc.vec.Vec field.E, keccak.round_input_weights eq_lane eq_z beta = ok v ∧
      v.length = keccakBits ∧
      toEs v = (List.range keccakBits).map fun j ↦
        (eqKernel «local»).getD j 0 + toE beta * ((eqKernel «local»).getD (keccakAlong j 4) 0 +
          toE beta * (eqKernel «local»).getD (keccakAlong j 3) 0) := by
  let := Multilinear.E.commRing
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨hp, hq⟩ := local_parts «local» hlocal
  obtain ⟨hzl, hll⟩ := local_lengths eq_z eq_lane «local» hlocal hz hlane
  obtain ⟨zeros, hzeros, -⟩ := Keccak256Proofs.array_repeat 25#usize field.E.Insts.CoreCloneClone
    (fun _ ↦ rfl) zero
  obtain ⟨lw, hlw, hlwv⟩ := round_lane_weights eq_lane beta zeros hll
  have hEK : ∀ z < 64, ∀ l < 32, (eqKernel «local»).getD (z + 64 * l) 0 =
      (eq_z.val.map toE).getD z 0 * (eq_lane.val.map toE).getD l 0 := by
    intro z hz' l hl
    have := eqKernel_append_getD («local».take 6) («local».drop 6) z l (by rw [hp]; exact hz')
      (by rw [hq]; exact hl)
    rw [List.take_append_drop, hp] at this
    rw [hz, hlane]
    exact this
  generalize hG : (fun j ↦ (eqKernel «local»).getD j 0 +
    toE beta * ((eqKernel «local»).getD (keccakAlong j 4) 0 +
      toE beta * (eqKernel «local»).getD (keccakAlong j 3) 0)) = G
  have hGj : ∀ j < 1600, G j = ((eq_lane.val.map toE).getD (j / 64) 0 +
      toE beta * ((eq_lane.val.map toE).getD (alongLane (j / 64) 4) 0 +
        toE beta * (eq_lane.val.map toE).getD (alongLane (j / 64) 3) 0)) *
      (eq_z.val.map toE).getD (j % 64) 0 := by
    intro j hj
    have hm : j % 64 < 64 := Nat.mod_lt _ (by omega)
    have hd : j / 64 < 25 := by omega
    have h4 := alongLane_lt (j / 64) 4 hd
    have h3 := alongLane_lt (j / 64) 3 hd
    have h0 := hEK _ hm (j / 64) (by omega)
    rw [Nat.mod_add_div] at h0
    rw [← hG]
    show (eqKernel «local»).getD j 0 + toE beta * ((eqKernel «local»).getD (keccakAlong j 4) 0 +
      toE beta * (eqKernel «local»).getD (keccakAlong j 3) 0) = _
    rw [h0, keccakAlong_eq j 4, keccakAlong_eq j 3, hEK _ hm _ (by omega), hEK _ hm _ (by omega)]
    ring
  unfold keccak.round_input_weights
  rust_steps [hzero, hzeros, hlw, BITS_eq, Whir.with_capacity_ok field.E 1600#usize]
  unfold keccak.round_input_weights_loop1
  refine Loops.range_loop (β := alloc.vec.Vec field.E) _ 1600#usize
    (fun j (w : alloc.vec.Vec field.E) ↦ w.val.length = j ∧
      w.val.map toE = (List.range j).map G)
    (fun v ↦ v.length = keccakBits ∧ toEs v = (List.range keccakBits).map G) ?_ ?_ 0#usize
    (Slice.new field.E) (by simp) ⟨by simp, by simp⟩
  · rintro j w hj ⟨hl, hinv⟩
    refine ⟨w, (bind_of_eq (Keccak256Proofs.range_next_ge j _ hj.ge) _).trans rfl, ?_, ?_⟩
    · show w.val.length = 1600
      rw [hl, hj]
      rfl
    · rw [toEs, hinv, hj]
      rfl
  · rintro j w hj ⟨hl, hinv⟩
    have hj1600 : j.val < 1600 := by simpa using hj
    obtain ⟨j', hj', hnext⟩ := Keccak256Proofs.range_next_lt j _ hj
    obtain ⟨i, hi, hiv⟩ := usize_div j 64#usize (by scalar_tac)
    have hiv' : i.val = j.val / 64 := hiv
    have hlwl : lw.val.length = 25 := by simp
    obtain ⟨x, hx, hxv⟩ := Layout.array_index lw i (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_mod j 64#usize (by scalar_tac)
    have hi1v' : i1.val = j.val % 64 := hi1v
    obtain ⟨y, hy, hyv⟩ := Library.slice_index eq_z i1 (by
      show i1.val < eq_z.val.length
      omega)
    obtain ⟨e, he, hev⟩ := E.mul_spec x y
    obtain ⟨w', hw', hw'v⟩ := Loops.vec_push w e (by
      show w.val.length < Usize.max
      scalar_tac)
    refine ⟨j', w', hj', (bind_of_eq hnext _).trans ((bind_of_eq hi _).trans
      ((bind_of_eq hx _).trans ((bind_of_eq hi1 _).trans ((bind_of_eq hy _).trans
      ((bind_of_eq he _).trans ((bind_of_eq hw' _).trans rfl)))))), ?_, ?_⟩
    · rw [hw'v, List.length_append, hl, hj']
      rfl
    · have hxl := hlwv i.val (by omega)
      rw [hxv, Option.map_some, Option.some.injEq] at hxl
      rw [hw'v, List.map_append, hinv, hj', List.range_succ, List.map_append, List.map_singleton,
        List.map_singleton, hGj _ hj1600, hev, hxl, hiv', ← hi1v', getD_map_toE _ _ _ hyv]

end VerifierProofs.KeccakGkr
