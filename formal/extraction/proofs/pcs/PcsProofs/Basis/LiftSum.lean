import PcsProofs.Basis.LiftRing
import PcsProofs.Basis.Split

/-!
# What `lift` adds to a position is the row against the terms

`lift_block` adds to position `x` of block `h` the patterns' tables scaled by their weights and
the ring claims' terms at the coordinates of their weights. With a `Terms` that holds the terms
(`TermsIs`), that is the row `a` against every term at position `64·h + x` of the lane block:
a claim's weight there is its weight over the block times its weight on the blocks, and every
point claim is in one pattern.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- Ring claim `r`'s terms of the row `a`, after `n` point claims. -/
def ringRow (n : ℕ) (a : List F192) (r : ℕ) : List E := es ((a.drop (n + 192 * r)).take 192)

/-- An entry of a ring claim's terms. -/
theorem ringRow_getD (n : ℕ) (a : List F192) (r w : ℕ) (hw : w < 192) :
    (ringRow n a r).getD w 0 = (tableE a).getD (n + 192 * r + w) 0 := by
  rw [ringRow, es_take_getD _ _ _ hw, es_drop_getD, tableE_es]

/-- A list's sum over a range is the sum over the range. -/
theorem list_sum_range (f : ℕ → E) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

/-- A sum over lists, joined. -/
theorem sum_flatMap {α : Type} (g : ℕ → E) (f : α → List ℕ) :
    ∀ L : List α, ((L.flatMap f).map g).sum = (L.map fun P ↦ ((f P).map g).sum).sum
  | [] => rfl
  | P :: L => by simp [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap g f L]

/-- **A claim's weight at position `x` of block `h`** is its weight over a block at `x` times
its weight on the blocks at `h`. -/
theorem claimTerm_block {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (fs : List (E × E)) (hfs : fs ∈ cl ++ rg) (h x : ℕ)
    (hx : x < 64) :
    claimTerm lv fs (64 * h + x) =
      (tableL (fs.take 6)).getD x 0 * (tableL ((fs.take lv).drop 6)).getD h 0 := by
  have hl := hT.full fs hfs
  have hlow := hT.low
  have := tableL_split (fs.take lv) 6 x h (by rw [List.length_take]; omega) hx
  rw [List.take_take, show min 6 lv = 6 by omega] at this
  exact this

/-- **What the patterns add is the point claims' part of the row against the terms.** -/
theorem patSum_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : List F192) (h x : ℕ) (hx : x < 64) :
    patSum lv cl a h x terms.patterns.val = ∑ c ∈ Finset.range cl.length,
      (tableE a).getD c 0 * claimTerm lv (cl.getD c []) (64 * h + x) := by
  have hP : ∀ P ∈ terms.patterns.val,
      patWeight lv cl a h P.claims.val * (lanesE P.pi).getD x 0 =
        ((nats P.claims.val).map fun c ↦
          (tableE a).getD c 0 * claimTerm lv (cl.getD c []) (64 * h + x)).sum := by
    intro P hPm
    have hPI := hT.patterns P hPm
    rw [patWeight, ← List.sum_map_mul_right, nats, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
    obtain ⟨hcn, hlow⟩ := hPI.low c hc
    have hmem : cl.getD c.val [] ∈ cl ++ rg := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcn]
      exact List.mem_append_left _ (List.getElem_mem hcn)
    show (tableE a).getD c.val 0 * gammaAt lv cl c.val h * (lanesE P.pi).getD x 0 =
      (tableE a).getD c.val 0 * claimTerm lv (cl.getD c.val []) (64 * h + x)
    rw [claimTerm_block hT _ hmem h x hx, hlow, hPI.pi, gammaAt, mul_assoc,
      mul_comm ((tableL _).getD h 0)]
  rw [patSum, List.map_congr_left hP,
    ← sum_flatMap (fun c ↦ (tableE a).getD c 0 * claimTerm lv (cl.getD c []) (64 * h + x))
      (fun P : stack_open.basis.Pattern ↦ nats P.claims.val),
    (hT.cover.map _).sum_eq, list_sum_range]

/-- **What a ring claim adds is its part of the row against the terms.** -/
theorem ringSum_eq {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : List F192) (h x : ℕ) (hx : x < 64) (r : ℕ)
    (hr : r < terms.rings.val.length) :
    coordSum (ringRow cl.length a r) (ringAt terms.rings.val h x r) =
      ∑ w ∈ Finset.range 192, (tableE a).getD (cl.length + (r * 192 + w)) 0 *
        termAt lv cl rg (cl.length + (r * 192 + w)) (64 * h + x) := by
  have hRI := hT.ring r hr
  have hr' : r < rg.length := hT.rings ▸ hr
  have hmem : rg.getD r [] ∈ cl ++ rg := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
    exact List.mem_append_right _ (List.getElem_mem hr')
  have hat : ringAt terms.rings.val h x r = claimTerm lv (rg.getD r []) (64 * h + x) := by
    rw [claimTerm_block hT _ hmem h x hx, ← hRI.e_lo, ← hRI.e_hi]
    simp only [ringAt, List.getElem?_eq_getElem hr]
  rw [coordSum, hat]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := Finset.mem_range.mp hw
  obtain ⟨hd, hm⟩ := Multilinear.row_div_mod r w 192 hw'
  rw [ringRow_getD _ _ _ _ hw', termAt,
    show cl.length + (r * 192 + w) - cl.length = r * 192 + w by omega, hd, hm,
    show cl.length + 192 * r + w = cl.length + (r * 192 + w) by omega]
  simp only [show ¬ cl.length + (r * 192 + w) < cl.length by omega, ↓reduceIte]
  split_ifs <;> simp

/-- **What `lift_block` adds to position `x` of block `h` is the row against the terms** at
position `64·h + x` of the lane block. -/
theorem block_sum {terms : stack_open.basis.Terms} {lv : ℕ} {cl rg : List (List (E × E))}
    (hT : TermsIs terms lv cl rg) (a : List F192) (h x : ℕ) (hx : x < 64) :
    patSum lv cl a h x terms.patterns.val +
        ∑ r ∈ Finset.range terms.rings.val.length,
          coordSum (ringRow cl.length a r) (ringAt terms.rings.val h x r) =
      ∑ t ∈ Finset.range (nTerms cl rg), (tableE a).getD t 0 * termAt lv cl rg t (64 * h + x) := by
  rw [nTerms, Finset.sum_range_add, Nat.mul_comm 192, Multilinear.sum_range_rows,
    patSum_eq hT a h x hx, hT.rings]
  congr 1
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [termAt, Finset.mem_range.mp hc, ↓reduceIte]
  · exact Finset.sum_congr rfl fun r hr ↦
      ringSum_eq hT a h x hx r (hT.rings ▸ Finset.mem_range.mp hr)

end PcsProofs.Basis
