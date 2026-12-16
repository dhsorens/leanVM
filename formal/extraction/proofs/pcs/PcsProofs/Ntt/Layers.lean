import PcsProofs.Ntt.Table
import PcsProofs.Ntt.Butterfly

/-!
# The layers of the transform

`layer` runs the butterflies of one layer over whole blocks, `layers` several layers in turn,
`transform_block` every layer of a block of the split, and `transform` the layers the blocks
share, then each block. A buffer of rows of `num` lanes is read through `Holds`: lane `l` of the
row `q` holds a function `f l` at the position `r0 + q`. A layer over whole blocks maps `Holds` of
`f` to `Holds` of the stage of `f`, whatever part of the buffer it runs on, so the split of the
layers between the two phases, which follows the pool's thread count, does not show in the result.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Prover
open stable_pcs

namespace PcsProofs.Ntt

/-! ## A layer, word by word -/

/-- The first `b` blocks of `2·H` words hold the layer's values of `data0` under the twiddles
`T`, the others the words of `data0`. -/
def BlockInv (data0 : List F64) (H : ℕ) (T : ℕ → K) (b : ℕ) (data : List F64) : Prop :=
  data.length = data0.length ∧ ∀ b' r, r < H → 2 * H * b' + H + r < data0.length →
    kAt data (2 * H * b' + r) =
      (if b' < b then kAt data0 (2 * H * b' + r) + T b' * kAt data0 (2 * H * b' + H + r)
        else kAt data0 (2 * H * b' + r)) ∧
    kAt data (2 * H * b' + H + r) =
      (if b' < b then kAt data0 (2 * H * b' + r) + T b' * kAt data0 (2 * H * b' + H + r) +
          kAt data0 (2 * H * b' + H + r)
        else kAt data0 (2 * H * b' + H + r))

/-- The butterfly of the block `b` keeps `BlockInv`. -/
theorem BlockInv.step {data0 data : List F64} {H b : ℕ} {T : ℕ → K}
    (h : BlockInv data0 H T b data) (hb : 2 * H * b + 2 * H ≤ data0.length) (t : F64)
    (ht : toK t = T b) (top1 bot1 : List F64)
    (hdone : Done (((data.drop (2 * H * b)).take (2 * H)).take H)
      (((data.drop (2 * H * b)).take (2 * H)).drop H) t H top1 bot1) :
    BlockInv data0 H T (b + 1)
      (data.take (2 * H * b) ++ (top1 ++ bot1) ++ data.drop (2 * H * b + 2 * H)) := by
  obtain ⟨hlen, hk⟩ := h
  obtain ⟨htl, hbl, hd⟩ := hdone
  have hul : (((data.drop (2 * H * b)).take (2 * H)).take H).length = H := by simp; omega
  have hvl : (((data.drop (2 * H * b)).take (2 * H)).drop H).length = H := by simp; omega
  rw [hul] at htl hd
  rw [hvl] at hbl
  have hA : (data.take (2 * H * b)).length = 2 * H * b := by simp; omega
  have hAB : (data.take (2 * H * b) ++ (top1 ++ bot1)).length = 2 * H * b + 2 * H := by
    simp; omega
  refine ⟨by simp; omega, fun b' r hr hin ↦ ?_⟩
  rw [kAt_append, kAt_append, hAB, hA, kAt_append _ _ (2 * H * b' + H + r),
    kAt_append _ _ (2 * H * b' + H + r), hAB, hA, kAt_take, kAt_take, kAt_drop, kAt_drop,
    kAt_append, kAt_append, htl]
  obtain ⟨e1, e2⟩ := hk b' r hr hin
  rcases Nat.lt_trichotomy b' b with hlt | rfl | hgt
  · have hle : 2 * H * b' + 2 * H ≤ 2 * H * b := by
      have := Nat.mul_le_mul_left (2 * H) (show b' + 1 ≤ b from hlt)
      rwa [Nat.mul_succ] at this
    simp only [hlt, show b' < b + 1 by omega, ↓reduceIte] at e1 e2 ⊢
    simp only [show 2 * H * b' + r < 2 * H * b + 2 * H by omega,
      show 2 * H * b' + r < 2 * H * b by omega,
      show 2 * H * b' + H + r < 2 * H * b + 2 * H by omega,
      show 2 * H * b' + H + r < 2 * H * b by omega, ↓reduceIte]
    exact ⟨e1, e2⟩
  · obtain ⟨d1, d2⟩ := hd r hr
    simp only [Nat.lt_irrefl, show b' < b' + 1 by omega, ↓reduceIte] at e1 e2 d1 d2 ⊢
    simp only [show 2 * H * b' + r < 2 * H * b' + 2 * H by omega,
      show ¬ 2 * H * b' + r < 2 * H * b' by omega,
      show 2 * H * b' + H + r < 2 * H * b' + 2 * H by omega,
      show ¬ 2 * H * b' + H + r < 2 * H * b' by omega,
      show 2 * H * b' + r - 2 * H * b' = r by omega,
      show 2 * H * b' + H + r - 2 * H * b' = H + r by omega,
      show ¬ H + r < H by omega, show H + r - H = r by omega, hr, ↓reduceIte]
    simp only [hr, ↓reduceIte] at d1 d2
    rw [kAt_take, kAt_take, kAt_drop, ite_eq_left hr, ite_eq_left (show r < 2 * H by omega)] at d1 d2
    rw [kAt_drop, kAt_take, kAt_drop, ite_eq_left (show H + r < 2 * H by omega),
      ← Nat.add_assoc] at d1 d2
    rw [d1, d2, e1, e2, ht]
    exact ⟨rfl, rfl⟩
  · have hle : 2 * H * b + 2 * H ≤ 2 * H * b' := by
      have := Nat.mul_le_mul_left (2 * H) (show b + 1 ≤ b' from hgt)
      rwa [Nat.mul_succ] at this
    simp only [show ¬ b' < b by omega, show ¬ b' < b + 1 by omega, ↓reduceIte] at e1 e2 ⊢
    simp only [show ¬ 2 * H * b' + r < 2 * H * b + 2 * H by omega,
      show ¬ 2 * H * b' + H + r < 2 * H * b + 2 * H by omega, ↓reduceIte,
      show 2 * H * b + 2 * H + (2 * H * b' + r - (2 * H * b + 2 * H)) = 2 * H * b' + r by omega,
      show 2 * H * b + 2 * H + (2 * H * b' + H + r - (2 * H * b + 2 * H)) =
        2 * H * b' + H + r by omega]
    exact ⟨e1, e2⟩

/-! ## `layer` -/

/-- A power of two a `usize` holds has its exponent below the width. -/
theorem pow_fit (k : ℕ) (h : 2 ^ k ≤ Usize.max) : k < System.Platform.numBits := by
  have hmax : Usize.max < 2 ^ System.Platform.numBits := by scalar_tac
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h hmax)

/-- The twiddle of the block `first + b` of a layer. -/
def layerT (n : ntt.AdditiveNttF64) (layer first : ℕ) (b : ℕ) : K :=
  hatAt (n.dim.val - layer - 1) ((first + b) * 2 ^ (n.dim.val - layer))

/-- **`layer`** runs the butterflies of its blocks: `BlockInv` of all of them. -/
theorem layer_words (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64)
    (half layer first : Std.Usize) (blocks : ℕ) (hlen : data.val.length = 2 * half.val * blocks)
    (hblocks : 0 < blocks) (hhalf : 0 < half.val) (hlayer : layer.val < n.dim.val)
    (hfit : 2 ^ layer.val ≤ Usize.max) (hfirst : first.val + blocks ≤ 2 ^ layer.val) :
    ∃ data', ntt.AdditiveNttF64.layer n data half layer first = ok data' ∧
      BlockInv data.val half.val (layerT n layer.val first.val) blocks data'.val := by
  have hdl := data.property
  have h2h : 2 * half.val ≤ data.val.length := by
    rw [hlen]; exact Nat.le_mul_of_pos_right _ hblocks
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_mul 2#usize half (by scalar_tac)
  have hiv' : i.val = 2 * half.val := hiv
  obtain ⟨nb, hnb, hnbv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len data) i (by omega)
  have hnbv' : nb.val = blocks := by
    rw [hnbv, hiv']
    show data.val.length / _ = _
    rw [hlen, Nat.mul_div_cancel_left _ (by omega)]
  suffices hloop : ∃ data', ntt.AdditiveNttF64.layer_loop n data half layer first nb 0#usize =
      ok data' ∧ BlockInv data.val half.val (layerT n layer.val first.val) blocks data'.val by
    obtain ⟨data', hd, hdv⟩ := hloop
    refine ⟨data', ?_, hdv⟩
    unfold ntt.AdditiveNttF64.layer
    rsteps [VerifierProofs.Library.slice_len data, hi, hnb]
    exact hd
  unfold ntt.AdditiveNttF64.layer_loop
  refine loop_measure _
    (fun (st : Slice F64 × Std.Usize) ↦ st.2.val ≤ blocks ∧
      BlockInv data.val half.val (layerT n layer.val first.val) st.2.val st.1.val)
    _ (fun st ↦ blocks - st.2.val) ?_ (data, 0#usize)
    ⟨Nat.zero_le _, rfl, fun b' r _ _ ↦ by simp⟩
  rintro ⟨d, b⟩ ⟨hb, hinv⟩
  dsimp only at hb hinv
  have hdlen : d.val.length = data.val.length := hinv.1
  by_cases hlt : b.val < blocks
  · right
    have hlt' : b < nb := by scalar_tac
    have hend : 2 * half.val * b.val + 2 * half.val ≤ data.val.length := by
      have := Nat.mul_le_mul_left (2 * half.val) (show b.val + 1 ≤ blocks from hlt)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_mul i b (by rw [hiv']; omega)
    have hi1v' : i1.val = 2 * half.val * b.val := by rw [hi1v, hiv']
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_add b 1#usize (by scalar_tac)
    have hi2v' : i2.val = b.val + 1 := hi2v
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_mul i i2 (by
      rw [hiv', hi2v', Nat.mul_succ]; omega)
    have hi3v' : i3.val = 2 * half.val * b.val + 2 * half.val := by
      rw [hi3v, hiv', hi2v', Nat.mul_succ]
    obtain ⟨s, back, hmut, hsv, -, hback⟩ := slice_range_mut d i1 i3 (by omega) (by
      show i3.val ≤ d.val.length; omega)
    have hsv' : s.val = (d.val.drop (2 * half.val * b.val)).take (2 * half.val) := by
      rw [hsv, hi1v', hi3v']; congr 1; omega
    have hsl : s.val.length = 2 * half.val := by rw [hsv']; simp; omega
    obtain ⟨top, bot, sback, hsplit, htop, hbot, hsback⟩ := split_at_mut s half (by
      show half.val ≤ s.val.length; omega)
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_add first b (by omega)
    obtain ⟨f, hf, hfv⟩ := twiddle_eq n hn layer i4 hlayer (by rw [hi4v]; omega)
      (pow_fit _ hfit).le
    have htl : top.val.length = half.val := by rw [htop]; simp; omega
    have hbl : bot.val.length = half.val := by rw [hbot]; simp; omega
    obtain ⟨⟨top1, bot1⟩, hbf, hdone⟩ := butterfly_done top bot f (by rw [htl, hbl])
    dsimp only at hdone
    have ht1 : top1.val.length = half.val := hdone.1.trans htl
    have hb1 : bot1.val.length = half.val := hdone.2.1.trans hbl
    refine ⟨(back (sback (top1, bot1)), i2), ?_, ⟨by show i2.val ≤ blocks; omega, ?_⟩,
      by show blocks - i2.val < blocks - b.val; omega⟩
    · show ntt.AdditiveNttF64.layer_loop.body n half layer first nb d b = _
      unfold ntt.AdditiveNttF64.layer_loop.body
      rw [ite_eq_left hlt']
      rsteps [hi, hi1, hi2, hi3, hmut, hsplit, hi4, hf, hbf]
      rfl
    · show BlockInv _ _ _ i2.val (back (sback (top1, bot1))).val
      have hsb := hsback top1 bot1 ht1 (by show bot1.val.length = s.val.length - _; omega)
      rw [hback _ (by show (sback (top1, bot1)).val.length = _; rw [hsb]; simp; omega), hsb,
        hi1v', hi3v', hi2v']
      refine hinv.step hend f (by rw [hfv, hi4v]; rfl) top1.val bot1.val ?_
      rw [← hsv', ← htop, ← hbot, ← htl]
      exact hdone
  · left
    have hge : ¬ b < nb := by scalar_tac
    refine ⟨d, ?_, ?_⟩
    · show ntt.AdditiveNttF64.layer_loop.body n half layer first nb d b = _
      unfold ntt.AdditiveNttF64.layer_loop.body
      rw [ite_eq_right hge]
    · rw [show blocks = b.val by omega]
      exact hinv

/-! ## A buffer of rows -/

/-- **The buffer `data`, `rows` rows of `num` lanes, holds `f`**: lane `l` of the row `q` is
`f l` at the position `r0 + q`. -/
def Holds (num r0 rows : ℕ) (data : List F64) (f : ℕ → ℕ → K) : Prop :=
  data.length = rows * num ∧ ∀ q l, q < rows → l < num → kAt data (q * num + l) = f l (r0 + q)

/-- A layer's values word by word are the stage's, row by row. -/
theorem Holds.stage {num i first blocks : ℕ} {data data' : List F64} {f : ℕ → ℕ → K}
    (h : Holds num (first * 2 ^ (i + 1)) (blocks * 2 ^ (i + 1)) data f)
    (hlen : data'.length = data.length)
    (hw : ∀ b r, b < blocks → r < num * 2 ^ i →
      kAt data' (2 * (num * 2 ^ i) * b + r) = kAt data (2 * (num * 2 ^ i) * b + r) +
        hatAt i ((first + b) * 2 ^ (i + 1)) * kAt data (2 * (num * 2 ^ i) * b + num * 2 ^ i + r) ∧
      kAt data' (2 * (num * 2 ^ i) * b + num * 2 ^ i + r) =
        kAt data (2 * (num * 2 ^ i) * b + r) +
          hatAt i ((first + b) * 2 ^ (i + 1)) *
            kAt data (2 * (num * 2 ^ i) * b + num * 2 ^ i + r) +
          kAt data (2 * (num * 2 ^ i) * b + num * 2 ^ i + r)) :
    Holds num (first * 2 ^ (i + 1)) (blocks * 2 ^ (i + 1)) data' (fun l ↦ stagePt i (f l)) := by
  obtain ⟨hdl, hf⟩ := h
  refine ⟨hlen.trans hdl, fun q l hq hl ↦ ?_⟩
  have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
  have hP : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  obtain ⟨b, qr, rfl, hqr⟩ : ∃ b qr, q = b * 2 ^ (i + 1) + qr ∧ qr < 2 ^ (i + 1) :=
    ⟨q / 2 ^ (i + 1), q % 2 ^ (i + 1), by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm,
      Nat.mod_lt _ hpos⟩
  have hb : b < blocks := by
    by_contra hc
    have := Nat.mul_le_mul_right (2 ^ (i + 1)) (Nat.le_of_not_lt hc)
    omega
  have hb1 : (b + 1) * 2 ^ (i + 1) ≤ blocks * 2 ^ (i + 1) := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at hb1
  have hpos' : first * 2 ^ (i + 1) + (b * 2 ^ (i + 1) + qr) = (first + b) * 2 ^ (i + 1) + qr := by
    rw [Nat.add_mul]; omega
  rw [hpos']
  by_cases hlow : qr < 2 ^ i
  · have hr : qr * num + l < num * 2 ^ i := by
      have := Nat.mul_le_mul_right num (show qr + 1 ≤ 2 ^ i from hlow)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ i)] at this
      omega
    obtain ⟨e1, -⟩ := hw b (qr * num + l) hb hr
    have i1 : (b * 2 ^ (i + 1) + qr) * num + l = 2 * (num * 2 ^ i) * b + (qr * num + l) := by
      rw [hP]; ring
    have i2 : (b * 2 ^ (i + 1) + (qr + 2 ^ i)) * num + l =
        2 * (num * 2 ^ i) * b + num * 2 ^ i + (qr * num + l) := by
      rw [hP]; ring
    have f1 := hf (b * 2 ^ (i + 1) + qr) l hq hl
    have f2 := hf (b * 2 ^ (i + 1) + (qr + 2 ^ i)) l (by omega) hl
    rw [hpos'] at f1
    rw [show first * 2 ^ (i + 1) + (b * 2 ^ (i + 1) + (qr + 2 ^ i)) =
      (first + b) * 2 ^ (i + 1) + qr + 2 ^ i by rw [Nat.add_mul]; omega] at f2
    show kAt data' _ = stagePt i (f l) _
    rw [stagePt_lo _ _ _ _ hlow, ← f1, ← f2, i1, i2]
    exact e1
  · obtain ⟨j, rfl⟩ : ∃ j, qr = 2 ^ i + j := ⟨qr - 2 ^ i, by omega⟩
    have hj : j < 2 ^ i := by omega
    have hr : j * num + l < num * 2 ^ i := by
      have := Nat.mul_le_mul_right num (show j + 1 ≤ 2 ^ i from hj)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ i)] at this
      omega
    obtain ⟨-, e2⟩ := hw b (j * num + l) hb hr
    have i1 : (b * 2 ^ (i + 1) + j) * num + l = 2 * (num * 2 ^ i) * b + (j * num + l) := by
      rw [hP]; ring
    have i2 : (b * 2 ^ (i + 1) + (2 ^ i + j)) * num + l =
        2 * (num * 2 ^ i) * b + num * 2 ^ i + (j * num + l) := by
      rw [hP]; ring
    have f1 := hf (b * 2 ^ (i + 1) + j) l (by omega) hl
    have f2 := hf (b * 2 ^ (i + 1) + (2 ^ i + j)) l hq hl
    rw [hpos'] at f2
    rw [show first * 2 ^ (i + 1) + (b * 2 ^ (i + 1) + j) =
      (first + b) * 2 ^ (i + 1) + j by rw [Nat.add_mul]; omega] at f1
    show kAt data' _ = stagePt i (f l) _
    rw [show (first + b) * 2 ^ (i + 1) + (2 ^ i + j) = (first + b) * 2 ^ (i + 1) + 2 ^ i + j from
      (Nat.add_assoc _ _ _).symm] at f2 ⊢
    rw [stagePt_hi _ _ _ _ hj, ← f1, ← f2, i1, i2]
    exact e2

/-! ## `layer` and `layers`, row by row -/

/-- **`layer`**, on whole blocks of a buffer that holds `f`, leaves the stage of `f`. -/
theorem layer_holds (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64)
    (half layer first : Std.Usize) (num s blocks : ℕ) (f : ℕ → ℕ → K)
    (hs : n.dim.val = layer.val + s + 1) (hhalf : half.val = num * 2 ^ s) (hnum : 0 < num)
    (hblocks : 0 < blocks) (hfit : 2 ^ layer.val ≤ Usize.max)
    (hfirst : first.val + blocks ≤ 2 ^ layer.val)
    (h : Holds num (first.val * 2 ^ (s + 1)) (blocks * 2 ^ (s + 1)) data.val f) :
    ∃ data', ntt.AdditiveNttF64.layer n data half layer first = ok data' ∧
      Holds num (first.val * 2 ^ (s + 1)) (blocks * 2 ^ (s + 1)) data'.val
        (fun l ↦ stagePt s (f l)) := by
  have hlen : data.val.length = 2 * half.val * blocks := by
    rw [h.1, hhalf, Nat.pow_succ]; ring
  obtain ⟨data', hd, hdl, hdv⟩ := layer_words n hn data half layer first blocks hlen hblocks
    (by rw [hhalf]; exact Nat.mul_pos hnum (Nat.two_pow_pos s)) (by omega) hfit hfirst
  refine ⟨data', hd, h.stage hdl fun b r hb hr ↦ ?_⟩
  have hin : 2 * half.val * b + half.val + r < data.val.length := by
    have := Nat.mul_le_mul_left (2 * half.val) (show b + 1 ≤ blocks from hb)
    rw [Nat.mul_succ] at this
    have hr' : r < half.val := by rw [hhalf]; exact hr
    rw [hlen]
    omega
  have hT : layerT n layer.val first.val b = hatAt s ((first.val + b) * 2 ^ (s + 1)) := by
    rw [layerT, show n.dim.val - layer.val - 1 = s by omega,
      show n.dim.val - layer.val = s + 1 by omega]
  obtain ⟨e1, e2⟩ := hdv b r (by rw [hhalf]; exact hr) hin
  rw [ite_eq_left hb, hT, hhalf] at e1 e2
  exact ⟨e1, e2⟩

/-- **`layers`** runs the layers `layer..layer + g` on whole blocks of `layer`: the stages
`top - 1, …, top - g` of what the buffer holds, `top` the layers from `layer` on. -/
theorem layers_holds (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64)
    (len g layer index : Std.Usize) (num top m : ℕ) (f : ℕ → ℕ → K)
    (htop : n.dim.val = layer.val + top) (hg : g.val ≤ top) (hlen : len.val = num * 2 ^ top)
    (hnum : 0 < num) (hm : 0 < m) (hfit : 2 ^ n.dim.val ≤ Usize.max)
    (hidx : index.val + m ≤ 2 ^ layer.val)
    (h : Holds num (index.val * 2 ^ top) (m * 2 ^ top) data.val f) :
    ∃ data', ntt.AdditiveNttF64.layers n data len g layer index = ok data' ∧
      Holds num (index.val * 2 ^ top) (m * 2 ^ top) data'.val
        (fun l ↦ stagesDown top g.val (f l)) := by
  have hbits := pow_fit _ hfit
  show ∃ data', ntt.AdditiveNttF64.layers_loop n data len g layer index 0#usize = ok data' ∧ _
  unfold ntt.AdditiveNttF64.layers_loop
  refine loop_measure _
    (fun (st : Slice F64 × Std.Usize) ↦ st.2.val ≤ g.val ∧
      Holds num (index.val * 2 ^ top) (m * 2 ^ top) st.1.val
        (fun l ↦ stagesDown top st.2.val (f l)))
    _ (fun st ↦ g.val - st.2.val) ?_ (data, 0#usize) ⟨Nat.zero_le _, h⟩
  rintro ⟨d, i⟩ ⟨hi, hinv⟩
  dsimp only at hi hinv
  by_cases hlt : i.val < g.val
  · right
    have hlt' : i < g := by scalar_tac
    obtain ⟨s, hs⟩ : ∃ s, top = s + i.val + 1 := ⟨top - i.val - 1, by omega⟩
    have hpow : 2 ^ top = 2 ^ i.val * 2 ^ (s + 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hpow' : 2 ^ top = 2 ^ s * 2 ^ (i.val + 1) := by rw [← Nat.pow_add, hs, Nat.add_assoc]
    have hdimpow : 2 ^ (layer.val + i.val) ≤ 2 ^ n.dim.val :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hli : 2 ^ (layer.val + i.val) = 2 ^ layer.val * 2 ^ i.val := Nat.pow_add _ _ _
    have hidx' : index.val * 2 ^ i.val + m * 2 ^ i.val ≤ 2 ^ (layer.val + i.val) := by
      rw [← Nat.add_mul, hli]; exact Nat.mul_le_mul_right _ hidx
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_add i 1#usize (by scalar_tac)
    have hi1v' : i1.val = i.val + 1 := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := usize_shr len i1 (by omega)
    have hi2v' : i2.val = num * 2 ^ s := by
      rw [hi2v, hlen, hi1v', hpow', ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add layer i (by
      have : n.dim.val ≤ Usize.max := by scalar_tac
      omega)
    obtain ⟨i4, hi4, hi4v⟩ := usize_shl index i (by
      have : 0 ≤ m * 2 ^ i.val := Nat.zero_le _
      omega) (by omega)
    have e1 : i4.val * 2 ^ (s + 1) = index.val * 2 ^ top := by rw [hi4v, hpow, Nat.mul_assoc]
    have e2 : m * 2 ^ i.val * 2 ^ (s + 1) = m * 2 ^ top := by rw [hpow, Nat.mul_assoc]
    rw [← e1, ← e2] at hinv
    obtain ⟨d1, hd1, hd1v⟩ := layer_holds n hn d i2 i3 i4 num s (m * 2 ^ i.val) _
      (by rw [hi3v]; omega) hi2v' hnum (Nat.mul_pos hm (Nat.two_pow_pos _))
      (by rw [hi3v]; omega) (by rw [hi3v, hi4v]; exact hidx') hinv
    rw [e1, e2] at hd1v
    refine ⟨(d1, i1), ?_, ⟨by show i1.val ≤ g.val; omega, ?_⟩,
      by show g.val - i1.val < g.val - i.val; omega⟩
    · show ntt.AdditiveNttF64.layers_loop.body n len g layer index d i = _
      unfold ntt.AdditiveNttF64.layers_loop.body
      rw [ite_eq_left hlt']
      rsteps [hi1, hi2, hi3, hi4, hd1]
      rfl
    · show Holds _ _ _ d1.val (fun l ↦ stagesDown top i1.val (f l))
      rw [hi1v']
      simp only [stagesDown, show top - i.val - 1 = s by omega]
      exact hd1v
  · left
    have hge : ¬ i < g := by scalar_tac
    refine ⟨d, ?_, ?_⟩
    · show ntt.AdditiveNttF64.layers_loop.body n len g layer index d i = _
      unfold ntt.AdditiveNttF64.layers_loop.body
      rw [ite_eq_right hge]
    · rw [show g.val = i.val by omega]
      exact hinv

end PcsProofs.Ntt
