import VerifierProofs.Bytecode.Defs
import VerifierProofs.Multilinear.Ring

/-!
# The bytecode's multilinear, by blocks

The algebra behind `Bytecode::evaluate`: the statement's `multilinearEval` of a table is the sum
of its entries weighted by `eqKernel` of the point (`multilinearEval_eq_sum`); the kernel of a
point cut in two is the product of the two halves' kernels (`eqKernel_append`), so the sum runs
block by block (`sum_blocks`); and within a block of a well-formed `Bytecode` the sum over the
positions is the sum over the distinct words of the weights of their positions
(`blockValue_eq`). `Bytecode.multilinearEval_wordsOf` puts them together.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters
open LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs.Bytecode

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The kernel -/

/-- One coordinate's step of `eqKernel`. -/
def kernelStep (out : List E) (r : E) : List E := out.map (· * (1 + r)) ++ out.map (· * r)

theorem eqKernel_eq (point : List E) : eqKernel point = point.foldl kernelStep [1] := rfl

theorem eqKernel_snoc (point : List E) (r : E) :
    eqKernel (point ++ [r]) = kernelStep (eqKernel point) r := by
  rw [eqKernel_eq, List.foldl_append]; rfl

/-- The kernel's fold from any start: each weight of the point's kernel scales the start. -/
theorem foldl_kernelStep (init : List E) (point : List E) :
    point.foldl kernelStep init = (eqKernel point).flatMap fun k ↦ init.map (· * k) := by
  induction point using List.reverseRecOn with
  | nil => simp [eqKernel]
  | append_singleton rs r ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, eqKernel_snoc]
    simp only [kernelStep, List.flatMap_append, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def, _root_.mul_assoc]

/-- The kernel of a point cut in two: the high part's weights, each scaling the low part's. -/
theorem eqKernel_append (low high : List E) :
    eqKernel (low ++ high) = (eqKernel high).flatMap fun h ↦ (eqKernel low).map (· * h) := by
  rw [eqKernel_eq, List.foldl_append, ← eqKernel_eq, foldl_kernelStep]

theorem eqKernel_length (point : List E) : (eqKernel point).length = 2 ^ point.length := by
  induction point using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [eqKernel_snoc, kernelStep, List.length_append, List.length_map, List.length_map, ih, List.length_append,
      List.length_singleton, Nat.pow_succ]
    omega

/-! ## The multilinear as a weighted sum -/

/-- Folding a table's pairs at `r`, then weighting by a kernel: weighting the table by the kernel
with `r`'s two weights under each of its own. -/
theorem sum_zipWith_foldPairs (r : E) (kernel : List E) :
    ∀ table : List E, table.length = 2 * kernel.length →
      (List.zipWith (· * ·) (kernel.flatMap fun k ↦ [1 * (1 + r) * k, 1 * r * k]) table).sum =
        (List.zipWith (· * ·) kernel (foldPairs r table)).sum := by
  induction kernel with
  | nil => intro table _; simp
  | cons k ks ih =>
    intro table hlen
    match table, hlen with
    | a :: b :: rest, hlen =>
      have hrest : rest.length = 2 * ks.length := by simp at hlen; omega
      rw [List.flatMap_cons, foldPairs]
      simp only [List.cons_append, List.nil_append, List.zipWith_cons_cons, List.sum_cons]
      rw [ih rest hrest]
      ring

/-- **The statement's `multilinearEval` of a table of `2^|point|` entries is the sum of the
entries weighted by `eqKernel` of the point.** -/
theorem multilinearEval_eq_sum (point : List E) :
    ∀ table : List E, table.length = 2 ^ point.length →
      multilinearEval table point = (List.zipWith (· * ·) (eqKernel point) table).sum := by
  induction point with
  | nil =>
    intro table hlen
    match table, hlen with
    | [v], _ => simp [multilinearEval, eqKernel]
  | cons r rs ih =>
    intro table hlen
    have hfold : (foldPairs r table).length = 2 ^ rs.length := by
      rw [Multilinear.foldPairs_length, hlen, List.length_cons, Nat.pow_succ]; omega
    have hstep : multilinearEval table (r :: rs) = multilinearEval (foldPairs r table) rs := rfl
    have hkernel : eqKernel (r :: rs) =
        (eqKernel rs).flatMap fun k ↦ [1 * (1 + r) * k, 1 * r * k] := by
      rw [eqKernel_eq, List.foldl_cons, foldl_kernelStep]; rfl
    rw [hstep, ih _ hfold, hkernel, sum_zipWith_foldPairs r _ table (by
      rw [eqKernel_length, hlen, List.length_cons, Nat.pow_succ]; omega)]

/-! ## Sums over a range -/

theorem zipWith_range (weights : List E) (f : ℕ → E) :
    List.zipWith (· * ·) weights ((List.range weights.length).map f) =
      (List.range weights.length).map fun i ↦ weights.getD i 0 * f i := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_zipWith, List.length_map, List.length_range, Nat.min_self] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem sum_map_mul_left (c : E) (l : List ℕ) (f : ℕ → E) :
    (l.map fun i ↦ f i * c).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; ring

/-- **The weighted sum of a table, block by block**: for a kernel that is the high weights each
scaling the low weights, the sum over a table of `|low| · |high|` entries is the high-weighted
sum of each block's low-weighted sum. -/
theorem sum_blocks (low : List E) :
    ∀ (high : List E) (f : ℕ → E),
      (List.zipWith (· * ·) (high.flatMap fun h ↦ low.map (· * h))
        ((List.range (low.length * high.length)).map f)).sum =
      ((List.range high.length).map fun j ↦ high.getD j 0 *
        ((List.range low.length).map fun i ↦ low.getD i 0 * f (low.length * j + i)).sum).sum := by
  intro high
  induction high with
  | nil => intro f; simp
  | cons h hs ih =>
    intro f
    have hsplit : List.range (low.length * (hs.length + 1)) =
        List.range low.length ++ (List.range (low.length * hs.length)).map (low.length + ·) := by
      rw [Nat.mul_succ, Nat.add_comm, List.range_add]
    have hfirst : (List.zipWith (· * ·) (low.map (· * h)) ((List.range low.length).map f)).sum =
        h * ((List.range low.length).map fun i ↦ low.getD i 0 * f (low.length * 0 + i)).sum := by
      have hzip := zipWith_range (low.map (· * h)) f
      rw [List.length_map] at hzip
      rw [hzip, ← sum_map_mul_left h (List.range low.length)
        fun i ↦ low.getD i 0 * f (low.length * 0 + i)]
      refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
      have hi' : i < low.length := List.mem_range.mp hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
        Option.map_some, Option.getD_some, Nat.mul_zero, Nat.zero_add]
      ring
    have hshift : ∀ j i, low.length * (j + 1) + i = low.length + (low.length * j + i) := by
      intro j i; rw [Nat.mul_succ]; omega
    have hleft : (List.zipWith (· * ·) ((h :: hs).flatMap fun h ↦ low.map (· * h))
        ((List.range (low.length * (h :: hs).length)).map f)).sum =
        h * ((List.range low.length).map fun i ↦ low.getD i 0 * f (low.length * 0 + i)).sum +
          (List.zipWith (· * ·) (hs.flatMap fun h ↦ low.map (· * h))
            ((List.range (low.length * hs.length)).map fun p ↦ f (low.length + p))).sum := by
      rw [List.flatMap_cons, List.length_cons, hsplit, List.map_append,
        List.zipWith_append (by simp), List.sum_append, hfirst, List.map_map]
      rfl
    rw [hleft, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, List.getD_cons_zero]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun j _ ↦ ?_))
    simp only [Function.comp_apply, List.getD_cons_succ, hshift]

/-- A sum over a range whose terms vanish from `bound` on stops at `bound`. -/
theorem sum_range_min (g : ℕ → E) (bound : ℕ) (hg : ∀ j, bound ≤ j → g j = 0) :
    ∀ n, ((List.range n).map g).sum = ((List.range (min bound n)).map g).sum
  | 0 => by simp
  | n + 1 => by
    rw [List.sum_range_succ, sum_range_min g bound hg n]
    by_cases h : n < bound
    · rw [show min bound (n + 1) = min bound n + 1 by omega, List.sum_range_succ,
        show min bound n = n by omega]
    · rw [hg n (by omega), _root_.add_zero, show min bound (n + 1) = min bound n by omega]

/-! ## A block -/

/-- What `block_value` computes of a block: for each entry, the weights of its positions summed,
times its word. -/
def blockValue (weights : List E) (block : List (field.K × alloc.vec.Vec Std.U16)) : E :=
  (block.map fun entry ↦
    ((entryPositions entry).map fun i ↦ weights.getD i 0).sum * ofK (toK entry.1)).sum

theorem blockWord_cons (entry : field.K × alloc.vec.Vec Std.U16)
    (block : List (field.K × alloc.vec.Vec Std.U16)) (i : ℕ) :
    blockWord (entry :: block) i =
      if i ∈ entryPositions entry then toK entry.1 else blockWord block i := by
  unfold blockWord
  rw [List.find?_cons]
  by_cases h : i ∈ entryPositions entry <;> simp [h]

theorem blockWord_of_not_mem (block : List (field.K × alloc.vec.Vec Std.U16)) (i : ℕ)
    (h : i ∉ block.flatMap entryPositions) : blockWord block i = 0 := by
  unfold blockWord
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro entry hentry
    simp only [decide_eq_true_eq]
    exact fun hi ↦ h (List.mem_flatMap.mpr ⟨entry, hentry, hi⟩)

/-- The weights at the positions a duplicate-free list holds, summed over a range that covers
them. -/
theorem sum_range_mem (f : ℕ → E) (m : ℕ) (positions : List ℕ) (hnodup : positions.Nodup)
    (hlt : ∀ i ∈ positions, i < m) :
    ((List.range m).map fun i ↦ if i ∈ positions then f i else 0).sum = (positions.map f).sum := by
  rw [← List.sum_toFinset _ (List.nodup_range), ← List.sum_toFinset _ hnodup, List.toFinset_range,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt i h, h⟩⟩

/-- **A block's sum over its positions is its sum over its entries**, where no position is
listed twice and every listed position is among the weights. Two listings of a position would
cancel, the field having characteristic two. -/
theorem blockValue_eq (weights : List E) :
    ∀ block : List (field.K × alloc.vec.Vec Std.U16), (block.flatMap entryPositions).Nodup →
      (∀ entry ∈ block, ∀ i ∈ entryPositions entry, i < weights.length) →
      ((List.range weights.length).map fun i ↦ weights.getD i 0 * ofK (blockWord block i)).sum =
        blockValue weights block := by
  intro block
  induction block with
  | nil =>
    intro _ _
    simp [blockValue, blockWord, Field.ofK_zero]
  | cons entry block ih =>
    intro hnodup hlt
    rw [List.flatMap_cons, List.nodup_append] at hnodup
    obtain ⟨hentry, hblock, hdisjoint⟩ := hnodup
    have hterm : ∀ i, weights.getD i 0 * ofK (blockWord (entry :: block) i) =
        (if i ∈ entryPositions entry then weights.getD i 0 else 0) * ofK (toK entry.1) +
          weights.getD i 0 * ofK (blockWord block i) := by
      intro i
      rw [blockWord_cons]
      by_cases h : i ∈ entryPositions entry
      · have hzero := blockWord_of_not_mem block i fun h' ↦ hdisjoint i h i h' rfl
        simp only [h, ↓reduceIte, hzero, Field.ofK_zero]
        ring
      · simp only [h, ↓reduceIte]
        ring
    simp only [hterm]
    rw [List.sum_map_add, sum_map_mul_left,
      sum_range_mem _ _ _ hentry (hlt entry List.mem_cons_self),
      ih hblock fun e he ↦ hlt e (List.mem_cons_of_mem _ he)]
    simp only [blockValue, List.map_cons, List.sum_cons]
    ring

/-! ## The bytecode -/

/-- Position `i` of block `j`, counted in blocks of `2^l` words, is position `i` of block `j`
counted in blocks of `2^14`: the two agree from 14 coordinates on, and below there is one
block. -/
theorem wordsOf_block (n l : ℕ) (hl : l = min n blockLog) (j i : ℕ)
    (hj : j < 2 ^ (n - l)) (hi : i < 2 ^ l) :
    ((2 ^ l * j + i) / 2 ^ blockLog = j) ∧ ((2 ^ l * j + i) % 2 ^ blockLog = i) := by
  by_cases hn : n < blockLog
  · have hl' : l = n := by omega
    subst hl'
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have : 2 ^ l < 2 ^ blockLog := Nat.pow_lt_pow_right (by omega) hn
    rw [Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  · have hl' : l = blockLog := by omega
    subst hl'
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩

/-- **The statement's `multilinearEval` of a well-formed `Bytecode`'s words, by blocks**: with
the point cut at `min |point| 14` coordinates, the sum over the blocks the high weights reach of
each block's `blockValue` at the low weights, times the block's high weight. -/
theorem multilinearEval_wordsOf (b : bytecode.Bytecode) (hb : Bytecode.WF b) (point : List E)
    (hlen : b.len.val = 2 ^ point.length) :
    multilinearEval ((wordsOf b).map ofK) point =
      ((List.range (min b.blocks.val.length
          (2 ^ (point.length - min point.length blockLog)))).map fun j ↦
        (eqKernel (point.drop (min point.length blockLog))).getD j 0 *
          (b.blocks.val[j]?.map fun block ↦
            blockValue (eqKernel (point.take (min point.length blockLog))) block.val).getD 0).sum := by
  set l := min point.length blockLog with hl
  set low := eqKernel (point.take l) with hlow
  set high := eqKernel (point.drop l) with hhigh
  have hlowl : low.length = 2 ^ l := by
    rw [hlow, eqKernel_length, List.length_take]; congr 1; omega
  have hhighl : high.length = 2 ^ (point.length - l) := by
    rw [hhigh, eqKernel_length, List.length_drop]
  have hpow : 2 ^ point.length = low.length * high.length := by
    rw [hlowl, hhighl, ← Nat.pow_add]; congr 1; omega
  -- the words, as a function of the position
  set f : ℕ → E := fun p ↦ ofK ((b.blocks.val[p / 2 ^ blockLog]?.map fun block ↦
    blockWord block.val (p % 2 ^ blockLog)).getD 0) with hf
  have hwords : (wordsOf b).map ofK = (List.range (low.length * high.length)).map f := by
    rw [wordsOf, List.map_map, hlen, hpow]; rfl
  rw [multilinearEval_eq_sum point _ (by rw [List.length_map, wordsOf_length, hlen]), hwords]
  conv_lhs => rw [← List.take_append_drop l point, eqKernel_append, ← hlow, ← hhigh]
  rw [sum_blocks, hhighl]
  -- each block's sum
  have hblock : ∀ j, j < 2 ^ (point.length - l) →
      ((List.range low.length).map fun i ↦ low.getD i 0 * f (low.length * j + i)).sum =
        (b.blocks.val[j]?.map fun block ↦ blockValue low block.val).getD 0 := by
    intro j hj
    have hfi : ∀ i ∈ List.range low.length, low.getD i 0 * f (low.length * j + i) =
        low.getD i 0 * ofK ((b.blocks.val[j]?.map fun block ↦ blockWord block.val i).getD 0) := by
      intro i hi
      have hi' : i < 2 ^ l := by rw [← hlowl]; exact List.mem_range.mp hi
      obtain ⟨hdiv, hmod⟩ := wordsOf_block point.length l hl j i hj hi'
      rw [hf, hlowl]
      simp only [hdiv, hmod]
    rw [List.map_congr_left hfi]
    cases hbj : b.blocks.val[j]? with
    | none => simp [Field.ofK_zero]
    | some block =>
      simp only [Option.map_some, Option.getD_some]
      refine blockValue_eq low block.val (hb.nodup block (List.mem_of_getElem? hbj)) ?_
      intro entry hentry i hi
      obtain ⟨hi14, hilen⟩ := hb.positions j block hbj entry hentry i hi
      rw [hlowl]
      by_cases hn : point.length < blockLog
      · have : l = point.length := by omega
        rw [this]; omega
      · have : l = blockLog := by omega
        rw [this]; exact hi14
  rw [List.map_congr_left fun j hj ↦ by rw [hblock j (List.mem_range.mp hj)]]
  exact sum_range_min _ _ (fun j hj ↦ by
    rw [List.getElem?_eq_none (by exact hj)]; simp) _

end VerifierProofs.Bytecode
