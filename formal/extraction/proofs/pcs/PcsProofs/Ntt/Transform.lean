import PcsProofs.Ntt.Layers

/-!
# The transform, block by block

`transform_block` runs every layer of a block of the split and hands its rows to the sink in
runs, and `transform` runs the layers the blocks share, then each block. The split between the
two phases follows the pool's thread count; the result is the same stages for every count.
`transform_whole` runs the same layers one at a time over the whole buffer, with no sink.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Prover
open stable_pcs

namespace PcsProofs.Ntt

/-! ## Constants and arithmetic -/

/-- The cache bound `CHUNK` is a value. -/
theorem chunk_eq : ∃ c : Std.Usize, ntt.CHUNK = ok c := by
  unfold ntt.CHUNK
  have hb : (14#i32).toNat < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have : (1#usize <<< 14#i32) ⦃ _ => True ⦄ := by
    step*
  obtain ⟨c, hc, -⟩ := WP.spec_imp_exists this
  exact ⟨c, hc⟩

/-- `x.ilog2()` of a nonzero `usize`. -/
theorem ilog2_spec (x : Std.Usize) (hx : x.val ≠ 0) :
    ∃ z : Std.U32, core.num.Usize.ilog2 x = ok z ∧ z.val = Nat.log2 x.val := by
  have hlt : x.val < 2 ^ System.Platform.numBits := x.hBounds
  have hl : Nat.log2 x.val < 64 :=
    (Nat.log2_lt hx).2 (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) bits_le))
  simp only [core.num.Usize.ilog2, rust_primitives.arithmetic.ilog2_usize, uilog2, hx, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  show (BitVec.ofNat 32 _).toNat = _
  simp
  omega

/-! ## `transform_block` -/

/-- The length of the runs a block's rows go to the sink in: positive, at most the rows. -/
theorem run_spec (num rows : Std.Usize) (hrows : 0 < rows.val)
    (hfit : rows.val * num.val ≤ Usize.max) :
    ∃ run, ntt.AdditiveNttF64.transform_block_loop0 num rows = ok run ∧
      (0 < run.val ∧ run.val ≤ rows.val) := by
  obtain ⟨c, hc⟩ := chunk_eq
  unfold ntt.AdditiveNttF64.transform_block_loop0
  refine loop_measure _ (fun r : Std.Usize ↦ 0 < r.val ∧ r.val ≤ rows.val) _ (fun r ↦ r.val) ?_
    rows ⟨hrows, Nat.le_refl _⟩
  rintro r ⟨hr0, hrr⟩
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_mul r num
    (Nat.le_trans (Nat.mul_le_mul_right _ hrr) hfit)
  by_cases hgo : i > c ∧ r > 1#usize
  · right
    obtain ⟨hic, hr1⟩ := hgo
    have hr1' : 2 ≤ r.val := by scalar_tac
    obtain ⟨i2, hi2, hi2v⟩ := ilog2_spec r (by omega)
    obtain ⟨i3, hi3, hi3v⟩ := u32_min i2 3#u32
    have hi3v' : i3.val = min (Nat.log2 r.val) 3 := by rw [hi3v, hi2v]; rfl
    have hbits : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    obtain ⟨r1, hr1e, hr1v⟩ := usize_shr_u32 r i3 (by omega)
    have hlog : 1 ≤ Nat.log2 r.val := by
      by_contra hc'
      have := (Nat.log2_lt (by omega)).1 (show Nat.log2 r.val < 1 by omega)
      omega
    have hle : 2 ^ i3.val ≤ r.val :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (by omega))
    have hone : 1 < 2 ^ i3.val := Nat.one_lt_two_pow (by omega)
    refine ⟨r1, ?_, ⟨?_, ?_⟩, ?_⟩
    · show ntt.AdditiveNttF64.transform_block_loop0.body num r = _
      unfold ntt.AdditiveNttF64.transform_block_loop0.body
      rsteps [hi, hc]
      rw [ite_eq_left hic, ite_eq_left hr1]
      rsteps [hi2, hi3, hr1e]
      rfl
    · rw [hr1v]; exact Nat.div_pos hle (by omega)
    · rw [hr1v]; exact Nat.le_trans (Nat.div_le_self _ _) hrr
    · show r1.val < r.val
      rw [hr1v]; exact Nat.div_lt_self hr0 hone
  · left
    refine ⟨r, ?_, hr0, hrr⟩
    show ntt.AdditiveNttF64.transform_block_loop0.body num r = _
    unfold ntt.AdditiveNttF64.transform_block_loop0.body
    rsteps [hi, hc]
    by_cases hic : i > c
    · rw [ite_eq_left hic, ite_eq_right (fun h ↦ hgo ⟨hic, h⟩)]
    · rw [ite_eq_right hic]

/-- The sink's loop returns, on an output of one cell per row, an output of that length. -/
theorem sink_loop {O T1 : Type} (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit)
    (block : Slice F64) (out : Slice O) (num : Std.Usize) (done : T1) (rows run : Std.Usize)
    (hsink : ∀ r o, ∃ o', ntt.sink inst done r o = ok o') (hrun : 0 < run.val)
    (hblock : block.length = rows.val * num.val) (hout : out.length = rows.val) :
    ∃ out', ntt.AdditiveNttF64.transform_block_loop1 inst block out num done rows run 0#usize =
      ok out' ∧ out'.length = out.length := by
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.KeccakGkr.usize_div rows run (by omega)
  have hbl := block.property
  have hbl' : rows.val * num.val ≤ Usize.max := by rw [← hblock]; exact hbl
  unfold ntt.AdditiveNttF64.transform_block_loop1
  refine loop_measure _
    (fun (st : Slice O × Std.Usize) ↦ st.1.length = out.length ∧ st.2.val ≤ i.val)
    _ (fun st ↦ i.val - st.2.val) ?_ (out, 0#usize) ⟨rfl, Nat.zero_le _⟩
  rintro ⟨o, j⟩ ⟨hol, hj⟩
  dsimp only at hol hj
  by_cases hlt : j.val < i.val
  · right
    have hlt' : j < i := by scalar_tac
    have hdiv : i.val * run.val ≤ rows.val := by rw [hiv]; exact Nat.div_mul_le_self _ _
    have h1 : (j.val + 1) * run.val ≤ rows.val :=
      Nat.le_trans (Nat.mul_le_mul_right _ hlt) hdiv
    have h0 : j.val * run.val ≤ (j.val + 1) * run.val := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h1n : (j.val + 1) * run.val * num.val ≤ rows.val * num.val := Nat.mul_le_mul_right _ h1
    have h0n : j.val * run.val * num.val ≤ (j.val + 1) * run.val * num.val :=
      Nat.mul_le_mul_right _ h0
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_mul j run (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_mul i1 num (by rw [hi1v]; omega)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add j 1#usize (by scalar_tac)
    have hi3v' : i3.val = j.val + 1 := hi3v
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_mul i3 run (by rw [hi3v']; scalar_tac)
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Field.usize_mul i4 num (by
      rw [hi4v, hi3v']; omega)
    obtain ⟨rows1, hrows1, -⟩ := slice_range block i2 i5 (by rw [hi2v, hi1v, hi5v, hi4v, hi3v']; omega)
      (by rw [hi5v, hi4v, hi3v', hblock]; exact h1n)
    obtain ⟨s, back, hmut, -, hback, -⟩ := slice_range_mut o i1 i4 (by rw [hi1v, hi4v, hi3v']; exact h0)
      (by rw [hi4v, hi3v', hol, hout]; exact h1)
    obtain ⟨s1, hs1⟩ := hsink rows1 s
    refine ⟨(back s1, i3), ?_, ⟨(hback s1).trans hol, by show i3.val ≤ i.val; omega⟩,
      by show i.val - i3.val < i.val - j.val; omega⟩
    show ntt.AdditiveNttF64.transform_block_loop1.body inst block num done rows run o j = _
    unfold ntt.AdditiveNttF64.transform_block_loop1.body
    rsteps [hi]
    rw [ite_eq_left hlt']
    rsteps [hi1, hi2, hi3, hi4, hi5, hrows1, hi4, hmut, hs1]
    rfl
  · left
    have hge : ¬ j < i := by scalar_tac
    refine ⟨o, ?_, hol⟩
    show ntt.AdditiveNttF64.transform_block_loop1.body inst block num done rows run o j = _
    unfold ntt.AdditiveNttF64.transform_block_loop1.body
    rsteps [hi]
    rw [ite_eq_right hge]

/-- **`transform_block`** runs every layer of a block: all the stages below the block's size. -/
theorem block_holds {O T1 : Type} (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit)
    (n : ntt.AdditiveNttF64) (hn : NttIs n) (block : Slice F64) (out : Slice O)
    (num layer index : Std.Usize) (done : T1) (top : ℕ) (f : ℕ → ℕ → K)
    (hsink : ∀ r o, ∃ o', ntt.sink inst done r o = ok o') (htop : n.dim.val = layer.val + top)
    (hnum : 0 < num.val) (hfit : 2 ^ n.dim.val ≤ Usize.max) (hidx : index.val < 2 ^ layer.val)
    (hout : out.length = 2 ^ top) (h : Holds num.val (index.val * 2 ^ top) (2 ^ top) block.val f) :
    ∃ r, ntt.AdditiveNttF64.transform_block inst n block out num layer index done = ok r ∧
      r.2.length = out.length ∧
      Holds num.val (index.val * 2 ^ top) (2 ^ top) r.1.val (fun l ↦ stagesDown top top (f l)) := by
  have hlen : (Slice.len block).val = 2 ^ top * num.val := h.1
  obtain ⟨rows, hrows, hrowsv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len block) num hnum
  have hrowsv' : rows.val = 2 ^ top := by rw [hrowsv, hlen, Nat.mul_div_cancel _ hnum]
  obtain ⟨i1, hi1, hi1v⟩ := ilog2_pow rows top hrowsv'
  have h' : Holds num.val (index.val * 2 ^ top) (1 * 2 ^ top) block.val f := by
    rw [Nat.one_mul]; exact h
  obtain ⟨block1, hb1, hb1v⟩ := layers_holds n hn block (Slice.len block) (UScalar.cast .Usize i1)
    layer index num.val top 1 f htop (by rw [cast_u32, hi1v]) (by rw [hlen, Nat.mul_comm]) hnum
    Nat.one_pos hfit (by omega) h'
  rw [Nat.one_mul, cast_u32, hi1v] at hb1v
  have hfit' : rows.val * num.val ≤ Usize.max := by
    rw [hrowsv', ← hlen]; scalar_tac
  obtain ⟨run, hrun, hrun0, -⟩ := run_spec num rows (by rw [hrowsv']; exact Nat.two_pow_pos _) hfit'
  obtain ⟨out1, ho1, ho1l⟩ := sink_loop inst block1 out num done rows run hsink hrun0
    (by rw [hrowsv']; exact hb1v.1) (by rw [hrowsv']; exact hout)
  refine ⟨(block1, out1), ?_, ho1l, hb1v⟩
  unfold ntt.AdditiveNttF64.transform_block
  rsteps [VerifierProofs.Library.slice_len block, hrows, hi1]
  refine (Keccak256Proofs.bind_of_eq (v := UScalar.cast .Usize i1) rfl _).trans ?_
  rsteps [hb1, hrun, ho1]
  rfl

/-! ## The blocks of the split -/

/-- The first `b` blocks of `R` rows hold `G`, the other rows `F`. -/
def Mixed (num R total b : ℕ) (d : List F64) (F G : ℕ → ℕ → K) : Prop :=
  d.length = total * num ∧ ∀ q l, q < total → l < num →
    kAt d (q * num + l) = if q < b * R then G l q else F l q

/-- The block `b` still holds `F`. -/
theorem Mixed.block {num R total b : ℕ} {d : List F64} {F G : ℕ → ℕ → K}
    (h : Mixed num R total b d F G) (hb : (b + 1) * R ≤ total) :
    Holds num (b * R) R ((d.drop (b * R * num)).take ((b + 1) * R * num - b * R * num)) F := by
  obtain ⟨hlen, hk⟩ := h
  have hbR : (b + 1) * R = b * R + R := by rw [Nat.add_mul, Nat.one_mul]
  have hc : (b + 1) * R * num = b * R * num + R * num := by rw [hbR, Nat.add_mul]
  have hle : (b + 1) * R * num ≤ total * num := Nat.mul_le_mul_right _ hb
  refine ⟨by simp; omega, fun q l hq hl ↦ ?_⟩
  have hq1 : q * num + num ≤ R * num := by
    have := Nat.mul_le_mul_right num (show q + 1 ≤ R from hq)
    rwa [Nat.add_mul, Nat.one_mul] at this
  rw [kAt_take, kAt_drop, ite_eq_left (show q * num + l < (b + 1) * R * num - b * R * num by omega),
    show b * R * num + (q * num + l) = (b * R + q) * num + l by rw [Nat.add_mul]; omega,
    hk _ l (by omega) hl, ite_eq_right (show ¬ b * R + q < b * R by omega)]

/-- The block `b` rewritten to hold `G`. -/
theorem Mixed.step {num R total b : ℕ} {d : List F64} {F G : ℕ → ℕ → K}
    (h : Mixed num R total b d F G) (hb : (b + 1) * R ≤ total) (blk : List F64)
    (hblk : Holds num (b * R) R blk G) :
    Mixed num R total (b + 1)
      (d.take (b * R * num) ++ blk ++ d.drop ((b + 1) * R * num)) F G := by
  obtain ⟨hlen, hk⟩ := h
  obtain ⟨hbl, hbk⟩ := hblk
  have hbR : (b + 1) * R = b * R + R := by rw [Nat.add_mul, Nat.one_mul]
  have hc : (b + 1) * R * num = b * R * num + R * num := by rw [hbR, Nat.add_mul]
  have hle : (b + 1) * R * num ≤ total * num := Nat.mul_le_mul_right _ hb
  have hA : (d.take (b * R * num)).length = b * R * num := by simp; omega
  refine ⟨by simp; omega, fun q l hq hl ↦ ?_⟩
  rw [kAt_append, kAt_append, List.length_append, hA, hbl, kAt_take, kAt_drop]
  have e := hk q l hq hl
  by_cases h1 : q < b * R
  · have h1' : q * num + num ≤ b * R * num := by
      have := Nat.mul_le_mul_right num (show q + 1 ≤ b * R from h1)
      rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [show q * num + l < b * R * num + R * num by omega,
      show q * num + l < b * R * num by omega, show q < (b + 1) * R by omega, ↓reduceIte]
    rw [e, ite_eq_left h1]
  · have h1' : b * R * num ≤ q * num := Nat.mul_le_mul_right _ (Nat.le_of_not_lt h1)
    by_cases h2 : q < (b + 1) * R
    · have h2' : q * num + num ≤ (b + 1) * R * num := by
        have := Nat.mul_le_mul_right num (show q + 1 ≤ (b + 1) * R from h2)
        rwa [Nat.add_mul q, Nat.one_mul] at this
      simp only [show q * num + l < b * R * num + R * num by omega,
        show ¬ q * num + l < b * R * num by omega, h2, ↓reduceIte]
      rw [show q * num + l - b * R * num = (q - b * R) * num + l by rw [Nat.sub_mul]; omega,
        hbk _ l (by omega) hl, show b * R + (q - b * R) = q by omega]
    · have h2' : (b + 1) * R * num ≤ q * num := Nat.mul_le_mul_right _ (Nat.le_of_not_lt h2)
      simp only [show ¬ q * num + l < b * R * num + R * num by omega, h2, ↓reduceIte]
      rw [show (b + 1) * R * num + (q * num + l - (b * R * num + R * num)) = q * num + l by omega,
        e, ite_eq_right h1]

/-- **The loop over the blocks of the split** runs every layer of each block. -/
theorem blocks_holds {O T1 : Type} (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit)
    (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64) (num : Std.Usize) (out : Slice O)
    (done : T1) (split rows : Std.Usize) (tb : ℕ) (F : ℕ → ℕ → K)
    (hsink : ∀ r o, ∃ o', ntt.sink inst done r o = ok o') (hdim : n.dim.val = split.val + tb)
    (hrows : rows.val = 2 ^ tb) (hnum : 0 < num.val) (hout : out.length = 2 ^ n.dim.val)
    (h : Holds num.val 0 (2 ^ n.dim.val) data.val F) :
    ∃ r, ntt.AdditiveNttF64.transform_loop1 inst n.rows n.dim data num out done split rows
        0#usize = ok r ∧ r.2.length = out.length ∧
      Holds num.val 0 (2 ^ n.dim.val) r.1.val (fun l ↦ stagesDown tb tb (F l)) := by
  have hdl := data.property
  have hmax : 2 ^ n.dim.val * num.val ≤ Usize.max := by rw [← h.1]; exact hdl
  have hfit : 2 ^ n.dim.val ≤ Usize.max := Nat.le_trans (Nat.le_mul_of_pos_right _ hnum) hmax
  have hpow : 2 ^ n.dim.val = 2 ^ split.val * 2 ^ tb := by rw [hdim, Nat.pow_add]
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Library.usize_shl_one split
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit)
  unfold ntt.AdditiveNttF64.transform_loop1
  refine loop_measure _
    (fun (st : Slice F64 × Slice O × Std.Usize) ↦ st.2.1.length = out.length ∧
      st.2.2.val ≤ 2 ^ split.val ∧ Mixed num.val (2 ^ tb) (2 ^ n.dim.val) st.2.2.val st.1.val F
        (fun l ↦ stagesDown tb tb (F l)))
    _ (fun st ↦ 2 ^ split.val - st.2.2.val) ?_ (data, out, 0#usize)
    ⟨rfl, Nat.zero_le _, h.1, fun q l hq hl ↦ by
      have := h.2 q l hq hl
      simpa using this⟩
  rintro ⟨d, o, b⟩ ⟨hol, hb, hinv⟩
  dsimp only at hol hb hinv
  by_cases hlt : b.val < 2 ^ split.val
  · right
    have hlt' : b < i1 := by scalar_tac
    have hb1 : (b.val + 1) * 2 ^ tb ≤ 2 ^ n.dim.val := by
      rw [hpow]; exact Nat.mul_le_mul_right _ hlt
    have hbR : (b.val + 1) * 2 ^ tb = b.val * 2 ^ tb + 2 ^ tb := by rw [Nat.add_mul, Nat.one_mul]
    have hb1n : (b.val + 1) * 2 ^ tb * num.val ≤ 2 ^ n.dim.val * num.val :=
      Nat.mul_le_mul_right _ hb1
    have hc : (b.val + 1) * 2 ^ tb * num.val = b.val * 2 ^ tb * num.val + 2 ^ tb * num.val := by
      rw [hbR, Nat.add_mul]
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_mul b rows (by rw [hrows]; omega)
    have hi2v' : i2.val = b.val * 2 ^ tb := by rw [hi2v, hrows]
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_mul i2 num (by rw [hi2v']; omega)
    have hi3v' : i3.val = b.val * 2 ^ tb * num.val := by rw [hi3v, hi2v']
    obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_add b 1#usize (by scalar_tac)
    have hi4v' : i4.val = b.val + 1 := hi4v
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Field.usize_mul i4 rows (by
      rw [hi4v', hrows]; omega)
    have hi5v' : i5.val = (b.val + 1) * 2 ^ tb := by rw [hi5v, hi4v', hrows]
    obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Field.usize_mul i5 num (by rw [hi5v']; omega)
    have hi6v' : i6.val = (b.val + 1) * 2 ^ tb * num.val := by rw [hi6v, hi5v']
    obtain ⟨blk, back, hmut, hblk, -, hback⟩ := slice_range_mut d i3 i6 (by omega) (by
      show i6.val ≤ d.val.length; rw [hinv.1]; omega)
    obtain ⟨s, back1, hmut1, hs, hback1, -⟩ := slice_range_mut o i2 i5 (by omega) (by
      rw [hol, hout]; omega)
    have hsl : s.length = 2 ^ tb := by
      have hol' : o.val.length = 2 ^ n.dim.val := hol.trans hout
      show s.val.length = _
      rw [hs]; simp; omega
    have hblkH := hinv.block hb1
    rw [← hi3v', ← hi6v', ← hblk] at hblkH
    obtain ⟨⟨blk1, s1⟩, htb, -, hG⟩ := block_holds inst n hn blk s num split b done tb F hsink
      hdim hnum hfit hlt hsl hblkH
    dsimp only at hG
    have hstep := hinv.step hb1 blk1.val hG
    rw [← hi3v', ← hi6v', ← hback blk1 (by
      show blk1.val.length = _; rw [hG.1]; omega)] at hstep
    refine ⟨(back blk1, back1 s1, i4), ?_, ⟨(hback1 s1).trans hol,
      by show i4.val ≤ 2 ^ split.val; omega, by rw [hi4v']; exact hstep⟩,
      by show 2 ^ split.val - i4.val < 2 ^ split.val - b.val; omega⟩
    show ntt.AdditiveNttF64.transform_loop1.body inst n.rows n.dim num done split rows d o b = _
    unfold ntt.AdditiveNttF64.transform_loop1.body
    rsteps [hi1]
    rw [ite_eq_left hlt']
    rsteps [hi2, hi3, hi4, hi5, hi6, hmut, hi5, hmut1, htb]
    rfl
  · left
    have hge : ¬ b < i1 := by scalar_tac
    refine ⟨(d, o), ?_, hol, hinv.1, fun q l hq hl ↦ ?_⟩
    · show ntt.AdditiveNttF64.transform_loop1.body inst n.rows n.dim num done split rows d o b = _
      unfold ntt.AdditiveNttF64.transform_loop1.body
      rsteps [hi1]
      rw [ite_eq_right hge]
    · have := hinv.2 q l hq hl
      rw [ite_eq_left (by rw [show b.val = 2 ^ split.val by omega, ← hpow]; exact hq)] at this
      rw [Nat.zero_add]
      exact this

/-! ## `transform` -/

/-- An assertion that holds. -/
theorem massert_true (p : Prop) [Decidable p] (h : p) : massert p = ok () := by
  simp [massert, h]

/-- The layer the split falls on: between the first layer and the last, whatever the tasks. -/
theorem split_spec (log_d tasks start : Std.Usize) (hs : start.val ≤ log_d.val)
    (hfit : 2 ^ log_d.val ≤ Usize.max) :
    ∃ split, ntt.AdditiveNttF64.transform_loop0 log_d tasks start = ok split ∧
      (start.val ≤ split.val ∧ split.val ≤ log_d.val) := by
  unfold ntt.AdditiveNttF64.transform_loop0
  refine loop_measure _ (fun s : Std.Usize ↦ start.val ≤ s.val ∧ s.val ≤ log_d.val) _
    (fun s ↦ log_d.val - s.val) ?_ start ⟨Nat.le_refl _, hs⟩
  rintro s ⟨hs1, hs2⟩
  by_cases hlt : s < log_d
  · have hlt' : s.val < log_d.val := by scalar_tac
    obtain ⟨i, hi, -⟩ := VerifierProofs.Library.usize_shl_one s
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) hs2) hfit)
    by_cases hit : i < tasks
    · right
      obtain ⟨s1, hs1e, hs1v⟩ := VerifierProofs.Field.usize_add s 1#usize (by scalar_tac)
      have hs1v' : s1.val = s.val + 1 := hs1v
      refine ⟨s1, ?_, ⟨by omega, by omega⟩, by show log_d.val - s1.val < log_d.val - s.val; omega⟩
      show ntt.AdditiveNttF64.transform_loop0.body log_d tasks s = _
      unfold ntt.AdditiveNttF64.transform_loop0.body
      rw [ite_eq_left hlt]
      rsteps [hi]
      rw [ite_eq_left hit]
      rsteps [hs1e]
      rfl
    · left
      refine ⟨s, ?_, hs1, hs2⟩
      show ntt.AdditiveNttF64.transform_loop0.body log_d tasks s = _
      unfold ntt.AdditiveNttF64.transform_loop0.body
      rw [ite_eq_left hlt]
      rsteps [hi]
      rw [ite_eq_right hit]
  · left
    refine ⟨s, ?_, hs1, hs2⟩
    show ntt.AdditiveNttF64.transform_loop0.body log_d tasks s = _
    unfold ntt.AdditiveNttF64.transform_loop0.body
    rw [ite_eq_right hlt]

/-- **`top_layers`** runs the layers from `start` to the split over the whole buffer. -/
theorem top_layers_holds (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64)
    (slab start split : Std.Usize) (num top : ℕ) (f : ℕ → ℕ → K)
    (htop : n.dim.val = start.val + top) (hs1 : start.val ≤ split.val)
    (hs2 : split.val ≤ n.dim.val) (hslab : slab.val = num * 2 ^ (n.dim.val - split.val))
    (hnum : 0 < num) (hfit : 2 ^ n.dim.val * num ≤ Usize.max)
    (h : Holds num 0 (2 ^ n.dim.val) data.val f) :
    ∃ data', ntt.AdditiveNttF64.top_layers n data slab start split = ok data' ∧
      Holds num 0 (2 ^ n.dim.val) data'.val
        (fun l ↦ stagesDown top (split.val - start.val) (f l)) := by
  have hfit' : 2 ^ n.dim.val ≤ Usize.max := Nat.le_trans (Nat.le_mul_of_pos_right _ hnum) hfit
  have hbits := pow_fit _ hfit'
  obtain ⟨g, hg, hgv⟩ := VerifierProofs.Field.usize_sub split start hs1
  have hpow : num * 2 ^ (n.dim.val - split.val) * 2 ^ g.val = num * 2 ^ top := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hle : num * 2 ^ top ≤ 2 ^ n.dim.val * num := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i, hi, hiv⟩ := usize_shl slab g (by rw [hslab, hpow]; omega) (by omega)
  have e0 : (0#usize : Std.Usize).val * 2 ^ top = 0 := Nat.zero_mul _
  have e1 : 2 ^ start.val * 2 ^ top = 2 ^ n.dim.val := by rw [← Nat.pow_add, htop]
  obtain ⟨data', hd, hdv⟩ := layers_holds n hn data i g start 0#usize num top (2 ^ start.val) f
    htop (by omega) (by rw [hiv, hslab, hpow]) hnum (Nat.two_pow_pos _) hfit'
    (by show 0 + _ ≤ _; omega) (by rw [e0, e1]; exact h)
  rw [e0, e1, hgv] at hdv
  refine ⟨data', ?_, hdv⟩
  unfold ntt.AdditiveNttF64.top_layers
  rsteps [hg, hi]
  exact hd

/-- The second loop over the blocks is the first. -/
theorem loop2_eq {O T1 : Type} (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit)
    (v : alloc.vec.Vec F64) (i : Std.Usize) (data : Slice F64) (num : Std.Usize) (out : Slice O)
    (done : T1) (split rows b : Std.Usize) :
    ntt.AdditiveNttF64.transform_loop2 inst v i data num out done split rows b =
      ntt.AdditiveNttF64.transform_loop1 inst v i data num out done split rows b := rfl

/-- **`transform`** runs the layers `start..dim` on a buffer of `2^dim` rows: the stages below
`2^(dim - start)` of what the buffer holds, for every thread count the pool reports. -/
theorem transform_holds {O T1 : Type}
    (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit) (n : ntt.AdditiveNttF64)
    (hn : NttIs n) (data : Slice F64) (num start : Std.Usize) (out : Slice O) (done : T1)
    (top : ℕ) (f : ℕ → ℕ → K) (hsink : ∀ r o, ∃ o', ntt.sink inst done r o = ok o')
    (hthreads : ∃ t, stable_parallel.num_threads = ok t ∧ 4 * t.val ≤ Usize.max)
    (htop : n.dim.val = start.val + top) (hnum : 0 < num.val)
    (hout : out.length = 2 ^ n.dim.val) (h : Holds num.val 0 (2 ^ n.dim.val) data.val f) :
    ∃ r, ntt.AdditiveNttF64.transform inst n data num start out done = ok r ∧
      r.2.length = out.length ∧
      Holds num.val 0 (2 ^ n.dim.val) r.1.val (fun l ↦ stagesDown top top (f l)) := by
  have hdl := data.property
  have hlen : (Slice.len data).val = 2 ^ n.dim.val * num.val := h.1
  have hmax : 2 ^ n.dim.val * num.val ≤ Usize.max := by rw [← h.1]; exact hdl
  have hfit : 2 ^ n.dim.val ≤ Usize.max := Nat.le_trans (Nat.le_mul_of_pos_right _ hnum) hmax
  have hbits := pow_fit _ hfit
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len data) num hnum
  have hi1v' : i1.val = 2 ^ n.dim.val := by rw [hi1v, hlen, Nat.mul_div_cancel _ hnum]
  obtain ⟨log_d, hlog, hlogv⟩ := log2_strict_pow i1 n.dim.val hi1v'
  obtain rfl : log_d = n.dim := by scalar_tac
  have hm1 := massert_true (n.dim = n.dim) rfl
  have hm2 := massert_true (start ≤ n.dim) (by scalar_tac)
  obtain ⟨rv, hrv, hrvv⟩ := VerifierProofs.Field.usize_mul (Slice.len out) num (by
    show out.length * _ ≤ _; rw [hout]; exact hmax)
  have heq : Slice.len data = rv := by
    have : rv.val = 2 ^ n.dim.val * num.val := by rw [hrvv]; show out.length * _ = _; rw [hout]
    scalar_tac
  obtain ⟨t, ht, htv⟩ := hthreads
  obtain ⟨tasks, htasks, -⟩ := VerifierProofs.Field.usize_mul 4#usize t htv
  obtain ⟨c, hc⟩ := chunk_eq
  have key : ∀ split : Std.Usize, start.val ≤ split.val → split.val ≤ n.dim.val →
      ∃ r, (do
        let i5 ← n.dim - split
        let i6 ← num <<< i5
        let data1 ← ntt.AdditiveNttF64.top_layers n data i6 start split
        let rows ← 1#usize <<< i5
        ntt.AdditiveNttF64.transform_loop1 inst n.rows n.dim data1 num out done split rows
          0#usize) = ok r ∧ r.2.length = out.length ∧
        Holds num.val 0 (2 ^ n.dim.val) r.1.val (fun l ↦ stagesDown top top (f l)) := by
    intro split hs1 hs2
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Field.usize_sub n.dim split hs2
    have hp : 2 ^ i5.val ≤ 2 ^ n.dim.val := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨i6, hi6, hi6v⟩ := usize_shl num i5 (by
      have := Nat.mul_le_mul_left num.val hp
      rw [Nat.mul_comm _ (2 ^ n.dim.val)] at this
      omega) (by omega)
    obtain ⟨data1, hd1, hd1v⟩ := top_layers_holds n hn data i6 start split num.val top f htop hs1
      hs2 (by rw [hi6v, hi5v]) hnum hmax h
    obtain ⟨rows, hrows, hrowsv⟩ := VerifierProofs.Library.usize_shl_one i5 (by omega)
    obtain ⟨r, hr, hrl, hrv⟩ := blocks_holds inst n hn data1 num out done split rows i5.val _
      hsink (by omega) hrowsv hnum hout hd1v
    have e : ∀ l, stagesDown i5.val i5.val (stagesDown top (split.val - start.val) (f l)) =
        stagesDown top top (f l) := fun l ↦ by
      have := stagesDown_add top (split.val - start.val) i5.val (f l)
      rw [show top - (split.val - start.val) = i5.val by omega,
        show split.val - start.val + i5.val = top by omega] at this
      exact this.symm
    simp only [e] at hrv
    refine ⟨r, ?_, hrl, hrv⟩
    rsteps [hi5, hi6, hd1, hrows]
    exact hr
  by_cases hic : Slice.len data ≥ c
  · obtain ⟨split, hsplit, hs1, hs2⟩ := split_spec n.dim tasks start (by omega) hfit
    obtain ⟨r, hr, hP⟩ := key split hs1 hs2
    refine ⟨r, ?_, hP⟩
    unfold ntt.AdditiveNttF64.transform
    rsteps [VerifierProofs.Library.slice_len data, hi1, hlog, hm1, hm2,
      VerifierProofs.Library.slice_len out, hrv]
    rw [ite_eq_left heq]
    rsteps [ht, htasks, hc]
    rw [ite_eq_left hic]
    rsteps [hsplit]
    exact hr
  · obtain ⟨r, hr, hP⟩ := key start (Nat.le_refl _) (by omega)
    refine ⟨r, ?_, hP⟩
    unfold ntt.AdditiveNttF64.transform
    rsteps [VerifierProofs.Library.slice_len data, hi1, hlog, hm1, hm2,
      VerifierProofs.Library.slice_len out, hrv]
    rw [ite_eq_left heq]
    rsteps [ht, htasks, hc]
    rw [ite_eq_right hic]
    simp only [loop2_eq]
    exact hr

/-! ## `transform_whole` -/

/-- **`transform_whole`** runs the layers `start..dim` over the whole buffer of `2^dim` rows: the
stages below `2^(dim - start)` of what the buffer holds. -/
theorem transform_whole_holds (n : ntt.AdditiveNttF64) (hn : NttIs n) (data : Slice F64)
    (num start : Std.Usize) (top : ℕ) (f : ℕ → ℕ → K) (htop : n.dim.val = start.val + top)
    (hnum : 0 < num.val) (h : Holds num.val 0 (2 ^ n.dim.val) data.val f) :
    ∃ data', ntt.AdditiveNttF64.transform_whole n data num start = ok data' ∧
      Holds num.val 0 (2 ^ n.dim.val) data'.val (fun l ↦ stagesDown top top (f l)) := by
  have hdl := data.property
  have hlen : (Slice.len data).val = 2 ^ n.dim.val * num.val := h.1
  have hmax : 2 ^ n.dim.val * num.val ≤ Usize.max := by rw [← h.1]; exact hdl
  have hfit : 2 ^ n.dim.val ≤ Usize.max := Nat.le_trans (Nat.le_mul_of_pos_right _ hnum) hmax
  have hbits := pow_fit _ hfit
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len data) num hnum
  have hi1v' : i1.val = 2 ^ n.dim.val := by rw [hi1v, hlen, Nat.mul_div_cancel _ hnum]
  obtain ⟨log_d, hlog, hlogv⟩ := log2_strict_pow i1 n.dim.val hi1v'
  obtain rfl : log_d = n.dim := by scalar_tac
  have hm1 := massert_true (n.dim = n.dim) rfl
  have hm2 := massert_true (start ≤ n.dim) (by scalar_tac)
  obtain ⟨i2, hi2, hi2v⟩ := usize_shr (Slice.len data) start (by omega)
  have e1 : 2 ^ start.val * 2 ^ top = 2 ^ n.dim.val := by rw [← Nat.pow_add, htop]
  have hi2v' : i2.val = num.val * 2 ^ top := by
    have e2 : 2 ^ n.dim.val * num.val = num.val * 2 ^ top * 2 ^ start.val := by rw [← e1]; ring
    rw [hi2v, hlen, e2, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_sub n.dim start (by omega)
  have e0 : (0#usize : Std.Usize).val * 2 ^ top = 0 := Nat.zero_mul _
  obtain ⟨data', hd, hdv⟩ := layers_holds n hn data i2 i3 start 0#usize num.val top
    (2 ^ start.val) f htop (by omega) hi2v' hnum (Nat.two_pow_pos _) hfit
    (by show 0 + _ ≤ _; omega) (by rw [e0, e1]; exact h)
  rw [e0, e1, show i3.val = top by omega] at hdv
  refine ⟨data', ?_, hdv⟩
  unfold ntt.AdditiveNttF64.transform_whole
  rsteps [VerifierProofs.Library.slice_len data, hi1, hlog, hm1, hm2, hi2, hi3]
  exact hd

end PcsProofs.Ntt
