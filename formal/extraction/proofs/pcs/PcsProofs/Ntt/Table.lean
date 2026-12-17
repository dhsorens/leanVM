import PcsProofs.Ntt.Lib
import PcsProofs.Ntt.Stage

/-!
# The table of the subspace polynomials: `standard` and `twiddle`

`standard dim` holds, row after row, `Ŵ_i(e_j)` for `i < j < dim`: row `i` starts at
`off dim i`, after the `dim - 1, …, dim - i` values of the rows before it. `twiddle layer block`
adds the values of row `dim - layer - 1` at the bits of `block`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Prover
open stable_pcs

namespace PcsProofs.Ntt

/-! ## Where a row starts -/

/-- Where row `c` starts in the table of dimension `d`. -/
def off (d c : ℕ) : ℕ := c * d - c * (c + 1) / 2

theorem tri_succ (c : ℕ) : (c + 1) * (c + 2) / 2 = c * (c + 1) / 2 + (c + 1) := by
  rw [show (c + 1) * (c + 2) = c * (c + 1) + 2 * (c + 1) by ring, Nat.add_mul_div_left _ _ (by decide)]

theorem tri_le (c d : ℕ) (h : c ≤ d) : c * (c + 1) / 2 ≤ c * d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h1 : c * (c + 1) / 2 ≤ c * c := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left _ h)

theorem off_succ (d c : ℕ) (h : c < d) : off d (c + 1) = off d c + (d - c - 1) := by
  have h1 := tri_le c d h.le
  have h2 := tri_le (c + 1) d h
  have h3 := tri_succ c
  simp only [off, Nat.add_mul, Nat.one_mul] at *
  rw [show c + 1 + 1 = c + 2 from rfl] at *
  omega

/-- The rows from `c` on hold `(d - c)(d - c - 1)/2` values. -/
theorem off_add (d : ℕ) : ∀ c, c ≤ d → off d c + (d - c) * (d - c - 1) / 2 = d * (d - 1) / 2
  | 0, _ => by simp [off]
  | c + 1, h => by
    have ih := off_add d c (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, d = c + 1 + m := ⟨d - (c + 1), by omega⟩
    rw [off_succ _ _ (by omega)]
    rw [show c + 1 + m - c = m + 1 by omega, show m + 1 - 1 = m by omega] at ih
    rw [show c + 1 + m - (c + 1) = m by omega, show c + 1 + m - c - 1 = m by omega]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using ih
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show k + 1 - 1 = k by omega, Nat.mul_comm (k + 1) k]
      rw [show (k + 1 + 1) * (k + 1) = (k + 1) * (k + 2) by ring, tri_succ] at ih
      omega

theorem off_le (d c : ℕ) (h : c < d) : off d c + (d - c - 1) ≤ d * (d - 1) / 2 := by
  rw [← off_succ d c h, ← off_add d (c + 1) h]
  exact Nat.le_add_right _ _

/-! ## `twiddle` -/

/-- `&v[b..]` within the vector. -/
theorem vec_index_from {T : Type} (v : Slice T) (b : Std.Usize) (h : b.val ≤ v.length) :
    ∃ r : Slice T, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
        (v : alloc.vec.Vec T) { start := b } = ok r ∧ r.val = v.val.drop b.val := by
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.Library.slice_index_from v b h
  exact ⟨r, (Keccak256Proofs.bind_of_eq (v := v)
    (show alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref (v : alloc.vec.Vec T) = ok v from rfl)
    _).trans hr, hrv⟩

/-- The bit `j` of `block`, as the Rust tests it. -/
theorem bit_test (block i : Std.Usize) (j : ℕ) (hi : i.val = block.val / 2 ^ j) :
    (i &&& 1#usize = 1#usize) ↔ block.val.testBit j = true := by
  have h1 : (i &&& 1#usize).val = block.val / 2 ^ j % 2 := by rw [← hi]; simp
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact ⟨fun h ↦ decide_eq_true (by rw [← h1, h]; rfl),
    fun h ↦ UScalar.eq_of_val_eq (by rw [h1, of_decide_eq_true h]; rfl)⟩

/-- The loop of `twiddle`: the sum over the bits of `block` below `layer`. -/
theorem twiddle_loop_spec (layer block : Std.Usize) (row : Slice F64) (c : ℕ)
    (hbits : layer.val ≤ System.Platform.numBits) (hrow : row.length = layer.val)
    (hval : ∀ j, j < layer.val → toK row.val[j]! = (hatRow c).getD (c + 1 + j) 0) :
    ∃ t, ntt.AdditiveNttF64.twiddle_loop layer block row 0#u64 0#usize = ok t ∧
      toK t = twSum c (block.val * 2 ^ (c + 1)) (c + 1 + layer.val) := by
  unfold ntt.AdditiveNttF64.twiddle_loop
  refine loop_measure _
    (fun (st : F64 × Std.Usize) ↦ st.2.val ≤ layer.val ∧
      toK st.1 = twSum c (block.val * 2 ^ (c + 1)) (c + 1 + st.2.val))
    _ (fun st ↦ layer.val - st.2.val) ?_ (0#u64, 0#usize)
    ⟨Nat.zero_le _, (twSum_low c block.val (c + 1) (c + 1) (Nat.le_refl _)).symm⟩
  rintro ⟨sum, j⟩ ⟨hj, hsum⟩
  dsimp only at hj hsum
  by_cases hlt : j.val < layer.val
  · right
    obtain ⟨i, hi, hiv⟩ := usize_shr block j (by omega)
    obtain ⟨j1, hj1, hj1v⟩ := VerifierProofs.Field.usize_add j 1#usize (by scalar_tac)
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.slice_index row j (by omega)
    have hf' : row.val[j.val]! = f := by simp [hfv]
    have hlt' : j < layer := by scalar_tac
    by_cases hbit : block.val.testBit j.val = true
    · refine ⟨(sum ^^^ f, j1), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      · simp only [ntt.AdditiveNttF64.twiddle_loop.body, hlt', ↓reduceIte, hi,
          Aeneas.Std.bind_ok, lift, (bit_test block i j.val hiv).2 hbit, hf, hj1,
          stable_primitives.field.gf2_64.F64.Insts.CoreOpsArithAddAssignF64.add_assign]
      · rw [show j1.val = j.val + 1 from hj1v, twSum_step, ite_eq_left hbit, ← hsum,
          ← hval j.val hlt, hf']
        rfl
    · refine ⟨(sum, j1), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      · simp only [ntt.AdditiveNttF64.twiddle_loop.body, hlt', ↓reduceIte, hi,
          Aeneas.Std.bind_ok, lift, mt (bit_test block i j.val hiv).1 hbit, hj1]
      · rw [show j1.val = j.val + 1 from hj1v, twSum_step, ite_eq_right hbit, ← hsum]
  · left
    have hge : ¬ j < layer := by scalar_tac
    refine ⟨sum, by simp only [ntt.AdditiveNttF64.twiddle_loop.body, hge, ↓reduceIte], ?_⟩
    rw [hsum, show j.val = layer.val by omega]

/-- A size the table's arithmetic reaches fits a `usize`. -/
theorem small_fits (a : ℕ) (h : a ≤ 2 ^ 31) : a ≤ Usize.max := by scalar_tac

theorem zero_eq : stable_primitives.field.gf2_64.F64.ZERO = 0#u64 := by
  unfold stable_primitives.field.gf2_64.F64.ZERO
  rfl

/-- **`twiddle layer block`** is the statement's twiddle of the block at the stage
`dim - layer - 1`. -/
theorem twiddle_eq (n : ntt.AdditiveNttF64) (hn : NttIs n) (layer block : Std.Usize)
    (hlayer : layer.val < n.dim.val) (hblock : block.val < 2 ^ layer.val)
    (hbits : layer.val ≤ System.Platform.numBits) :
    ∃ t, ntt.AdditiveNttF64.twiddle n layer block = ok t ∧
      toK t = hatAt (n.dim.val - layer.val - 1) (block.val * 2 ^ (n.dim.val - layer.val)) := by
  obtain ⟨hdim, hlen, hrows⟩ := hn
  obtain ⟨c, hc⟩ : ∃ c, n.dim.val = c + 1 + layer.val := ⟨n.dim.val - layer.val - 1, by omega⟩
  have hcd : c * n.dim.val ≤ 63 * 63 := Nat.mul_le_mul (by omega) hdim
  have hcc : c * (c + 1) ≤ 63 * 63 := Nat.mul_le_mul (by omega) (by omega)
  have htri := tri_le c n.dim.val (by omega)
  have hoff := off_le n.dim.val c (by omega)
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_sub n.dim layer (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_sub i 1#usize (by scalar_tac)
  have hi1c : i1.val = c := by scalar_tac
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_mul i1 n.dim
    (small_fits _ (by rw [hi1c]; omega))
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add i1 1#usize (by scalar_tac)
  obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_mul i1 i3
    (small_fits _ (by rw [hi3v, hi1c]; exact hcc.trans (by decide)))
  obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.KeccakGkr.usize_div i4 2#usize (by decide)
  have hi5c : i5.val = c * (c + 1) / 2 := by rw [hi5v, hi4v, hi3v, hi1c]; rfl
  obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Field.usize_sub i2 i5 (by rw [hi5c, hi2v, hi1c]; exact htri)
  have hi6c : i6.val = off n.dim.val c := by rw [hi6v, hi5c, hi2v, hi1c]; rfl
  have hlen' : n.rows.val.length = n.dim.val * (n.dim.val - 1) / 2 := hlen
  have hsub : n.dim.val - c - 1 = layer.val := by omega
  rw [hsub] at hoff
  obtain ⟨s, hs, hsv⟩ := vec_index_from n.rows i6 (by
    show i6.val ≤ n.rows.val.length
    omega)
  obtain ⟨row, hrow, hrowv⟩ := slice_range_to s layer (by
    show layer.val ≤ s.val.length
    rw [hsv, List.length_drop]
    omega)
  obtain ⟨t, ht, htv⟩ := twiddle_loop_spec layer block row c hbits
    (by show row.val.length = _; rw [hrowv, hsv, List.length_take, List.length_drop]; omega)
    (fun j hj ↦ by
      have h := hrows c (c + 1 + j) (by omega) (by omega)
      rw [show c + 1 + j - c - 1 = j by omega] at h
      rw [← h, ← kAt_eq _ _ (by rw [hrowv, hsv, List.length_take, List.length_drop]; omega),
        hrowv, hsv, kAt_take, kAt_drop, ite_eq_left hj, hi6c]
      rfl)
  refine ⟨t, ?_, ?_⟩
  · unfold ntt.AdditiveNttF64.twiddle
    simp only [hi, hi1, hi2, hi3, hi4, hi5, hi6, hs, hrow, Aeneas.Std.bind_ok, zero_eq]
    exact (Keccak256Proofs.bind_of_eq (v := (0#u64 : F64)) rfl _).trans ht
  · rw [htv, show n.dim.val - layer.val - 1 = c by omega, show n.dim.val - layer.val = c + 1 by omega,
      hatAt_eq _ _ (by omega), twSum_high c block.val (c + 1) layer.val hblock 64 (by omega)]

/-! ## `standard` -/

attribute [local instance] VerifierProofs.Field.K.commRing

theorem toK_ofBits (z : Std.U64) : toK z = K.ofBits z.val := by
  show K.ofLane (UInt64.ofBitVec z.bv) = _
  rw [← VerifierProofs.Field.ofBits_toNat]
  rfl

theorem ks_append (a b : List F64) : ks (a ++ b) = ks a ++ ks b := List.map_append

/-- The basis: `1 << j` for `j < dim`. -/
theorem standard_loop0_spec (dim : Std.Usize) (hdim : dim.val ≤ 63) (s0 : alloc.vec.Vec F64)
    (hs0 : s0.val = []) :
    ∃ s, ntt.AdditiveNttF64.standard_loop0 dim s0 0#usize = ok s ∧
      ks s.val = (List.range dim.val).map fun k ↦ K.ofBits (2 ^ k) := by
  unfold ntt.AdditiveNttF64.standard_loop0
  refine loop_measure _
    (fun (st : alloc.vec.Vec F64 × Std.Usize) ↦ st.2.val ≤ dim.val ∧
      ks st.1.val = (List.range st.2.val).map fun k ↦ K.ofBits (2 ^ k))
    _ (fun st ↦ dim.val - st.2.val) ?_ (s0, 0#usize) ⟨Nat.zero_le _, by simp [hs0, ks]⟩
  rintro ⟨s, j⟩ ⟨hj, hs⟩
  dsimp only at hj hs
  have hslen : s.val.length = j.val := by simpa [ks] using congrArg List.length hs
  by_cases hlt : j.val < dim.val
  · right
    have hlt' : j < dim := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := VerifierProofs.Whir.u64_shl_one j (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := VerifierProofs.Loops.vec_push s i (by
      have : s.length = j.val := hslen
      scalar_tac)
    obtain ⟨j1, hj1, hj1v⟩ := VerifierProofs.Field.usize_add j 1#usize (by scalar_tac)
    refine ⟨(s1, j1), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · simp only [ntt.AdditiveNttF64.standard_loop0.body, hlt', ↓reduceIte, hi, hs1, hj1,
        Aeneas.Std.bind_ok]
    · rw [show j1.val = j.val + 1 from hj1v, List.range_succ, List.map_append, ← hs, hs1v,
        ks_append]
      simp [ks, toK_ofBits, hiv]
  · left
    have hge : ¬ j < dim := by scalar_tac
    refine ⟨s, by simp only [ntt.AdditiveNttF64.standard_loop0.body, hge, ↓reduceIte], ?_⟩
    rw [hs, show j.val = dim.val by omega]

/-- A round's inner loop: the row's values past the first, normalized onto the table, and the
next row. -/
theorem standard_inner_spec (rows s next0 : alloc.vec.Vec F64) (first inv : F64)
    (hs : 1 ≤ s.val.length) (hnext : next0.val = []) (hfit : rows.val.length + s.val.length ≤ 2 ^ 31) :
    ∃ r, ntt.AdditiveNttF64.standard_loop1_loop0 rows s first inv next0 1#usize = ok r ∧
      ks r.1.val = ks rows.val ++
        (List.range (s.val.length - 1)).map (fun m ↦ toK s.val[m + 1]! * toK inv) ∧
      ks r.2.val = (List.range (s.val.length - 1)).map
        (fun m ↦ toK s.val[m + 1]! * (toK s.val[m + 1]! + toK first)) := by
  unfold ntt.AdditiveNttF64.standard_loop1_loop0
  refine loop_measure _
    (fun (st : alloc.vec.Vec F64 × alloc.vec.Vec F64 × Std.Usize) ↦
      1 ≤ st.2.2.val ∧ st.2.2.val ≤ s.val.length ∧
      ks st.1.val = ks rows.val ++
        (List.range (st.2.2.val - 1)).map (fun m ↦ toK s.val[m + 1]! * toK inv) ∧
      ks st.2.1.val = (List.range (st.2.2.val - 1)).map
        (fun m ↦ toK s.val[m + 1]! * (toK s.val[m + 1]! + toK first)))
    _ (fun st ↦ s.val.length - st.2.2.val) ?_ (rows, next0, 1#usize)
    ⟨Nat.le_refl _, hs, by simp, by simp [hnext, ks]⟩
  rintro ⟨r, nx, k⟩ ⟨hk1, hk, hr, hnx⟩
  dsimp only at hk1 hk hr hnx
  have hrlen : r.val.length = rows.val.length + (k.val - 1) := by
    simpa [ks] using congrArg List.length hr
  have hnlen : nx.val.length = k.val - 1 := by simpa [ks] using congrArg List.length hnx
  by_cases hlt : k.val < s.val.length
  · right
    have hlt' : k < Slice.len s := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index s k hlt
    have hf' : s.val[k.val - 1 + 1]?.getD default = f := by
      rw [show k.val - 1 + 1 = k.val by omega, hfv]; rfl
    obtain ⟨f1, hf1, hf1v⟩ := Field.f64_mul_spec f inv
    obtain ⟨r1, hr1, hr1v⟩ := VerifierProofs.Loops.vec_push r f1 (by
      have : r.length = rows.val.length + (k.val - 1) := hrlen
      have := small_fits (rows.val.length + s.val.length) hfit
      scalar_tac)
    obtain ⟨f2, hf2, hf2v⟩ := Field.f64_add_spec f first
    obtain ⟨f3, hf3, hf3v⟩ := Field.f64_mul_spec f f2
    obtain ⟨n1, hn1, hn1v⟩ := VerifierProofs.Loops.vec_push nx f3 (by
      have : nx.length = k.val - 1 := hnlen
      have := small_fits (rows.val.length + s.val.length) hfit
      scalar_tac)
    obtain ⟨k1, hk1', hk1v⟩ := VerifierProofs.Field.usize_add k 1#usize (by
      have := small_fits (rows.val.length + s.val.length) hfit
      scalar_tac)
    have hk1v' : k1.val - 1 = k.val - 1 + 1 := by scalar_tac
    refine ⟨(r1, n1, k1), ?_, ⟨by scalar_tac, by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
    · simp only [ntt.AdditiveNttF64.standard_loop1_loop0.body, VerifierProofs.Library.vec_len,
        hlt', ↓reduceIte, hf, hf1, hr1, hf2, hf3, hn1, hk1', Aeneas.Std.bind_ok]
    · rw [hk1v', List.range_succ, List.map_append, ← List.append_assoc, ← hr, hr1v, ks_append]
      simp [ks, hf', hf1v]
    · rw [hk1v', List.range_succ, List.map_append, ← hnx, hn1v, ks_append]
      simp [ks, hf', hf3v, hf2v]
  · left
    have hge : ¬ k < Slice.len s := by scalar_tac
    refine ⟨(r, nx), by simp only [ntt.AdditiveNttF64.standard_loop1_loop0.body,
      VerifierProofs.Library.vec_len, hge, ↓reduceIte, Aeneas.Std.bind_ok], ?_⟩
    rw [show s.val.length = k.val by omega]
    exact ⟨hr, hnx⟩

theorem off_mono (d a : ℕ) : ∀ b, a ≤ b → b ≤ d → off d a ≤ off d b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact Nat.le_refl _
  | succ b _ ih =>
    intro hb
    rw [off_succ d b (by omega)]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem vec_is_empty {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty
  simp only [rust_primitives.sequence.seq_len, Aeneas.Std.bind_ok]
  refine congrArg ok (decide_eq_decide.mpr ?_)
  rw [UScalar.eq_equiv]
  simp [List.length_eq_zero_iff]

theorem getD_map_range (g : ℕ → K) (n k : ℕ) (h : k < n) :
    ((List.range n).map g).getD k 0 = g k := by
  simp [List.getD, h]

theorem getD_append (a b : List K) (k : ℕ) :
    (a ++ b).getD k 0 = if k < a.length then a.getD k 0 else b.getD (k - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

/-- What the rounds of `standard` keep: after `i` of them the table holds the rows below `i`, and
`s` the subspace polynomial `W_i` on the basis from `e_i` on. -/
def StandardInv (dim : ℕ) (st : alloc.vec.Vec F64 × alloc.vec.Vec F64) : Prop :=
  ∃ i, i ≤ dim ∧ st.2.val.length = dim - i ∧
    (∀ k, k < dim - i → kAt st.2.val k = (vanRow i).getD (i + k) 0) ∧
    st.1.val.length = off dim i ∧
    ∀ i' j, i' < i → i' < j → j < dim →
      kAt st.1.val (off dim i' + (j - i' - 1)) = (hatRow i').getD j 0

/-- The rounds of `standard`: the rows of the table. -/
theorem standard_loop1_spec (dim : ℕ) (hdim : dim ≤ 63) (rows s : alloc.vec.Vec F64)
    (h : StandardInv dim (rows, s)) :
    ∃ r, ntt.AdditiveNttF64.standard_loop1 rows s = ok r ∧
      r.val.length = dim * (dim - 1) / 2 ∧
      ∀ i j, i < j → j < dim → kAt r.val (off dim i + (j - i - 1)) = (hatRow i).getD j 0 := by
  unfold ntt.AdditiveNttF64.standard_loop1
  refine loop_measure _ (StandardInv dim) _ (fun st ↦ st.2.val.length) ?_ (rows, s) h
  rintro ⟨rows, s⟩ ⟨i, hi, hslen, hs, hrlen, hr⟩
  dsimp only at hslen hs hrlen hr
  by_cases hempty : s.val = []
  · left
    have hid : i = dim := by
      rw [hempty] at hslen
      simp at hslen
      omega
    subst hid
    refine ⟨rows, by simp only [ntt.AdditiveNttF64.standard_loop1.body, vec_is_empty, hempty,
      decide_true, Aeneas.Std.bind_ok, ↓reduceIte], ?_, fun i' j hij hj ↦ hr i' j (by omega) hij hj⟩
    have := off_add i i (Nat.le_refl _)
    simp at this
    omega
  · right
    have hlen : 1 ≤ s.val.length := by
      rcases hl : s.val with _ | ⟨x, l⟩
      · exact absurd hl hempty
      · simp
    have hid : i < dim := by omega
    obtain ⟨first, hfirst, hfirstv⟩ := VerifierProofs.Library.vec_index s 0#usize hlen
    have hfirstK : toK first = (vanRow i).getD i 0 := by
      rw [← kAt_of_some hfirstv]
      exact hs 0 (by omega)
    obtain ⟨inv, hinv, hinvv⟩ := Field.f64_inv_spec first
    obtain ⟨i1, hi1, -⟩ := VerifierProofs.Field.usize_sub (Slice.len s) 1#usize (by scalar_tac)
    have hoff := off_le dim i hid
    have hdd : dim * (dim - 1) ≤ 63 * 63 := Nat.mul_le_mul hdim (by omega)
    obtain ⟨⟨rows1, next1⟩, hin, hrows1, hnext1⟩ := standard_inner_spec rows s (Slice.new F64)
      first inv hlen rfl (by
        have : dim * (dim - 1) / 2 ≤ 63 * 63 := (Nat.div_le_self _ _).trans hdd
        omega)
    dsimp only at hrows1 hnext1
    have hrl : (ks rows.val).length = off dim i := by simpa [ks] using hrlen
    refine ⟨(rows1, next1), ?_, ⟨i + 1, hid, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [ntt.AdditiveNttF64.standard_loop1.body, vec_is_empty, hempty, decide_false,
        Aeneas.Std.bind_ok, hfirst, hinv, VerifierProofs.Library.vec_len, hi1,
        Bool.false_eq_true, ↓reduceIte]
      rsteps [with_capacity_eq F64 i1, hin]
      rfl
    · have := congrArg List.length hnext1
      simp [ks] at this
      show next1.val.length = _
      omega
    · intro k hk
      show kAt next1.val k = _
      rw [kAt_of_ks hnext1, getD_map_range _ _ _ (by omega), ← kAt_eq _ _ (by omega),
        hs (k + 1) (by omega), hfirstK, show i + 1 + k = i + (k + 1) by omega,
        vanRow_succ_getD i _ (by omega)]
      ring
    · show rows1.val.length = _
      have := congrArg List.length hrows1
      simp [ks] at this
      rw [off_succ dim i hid]
      omega
    · intro i' j hi' hij hj
      show kAt rows1.val _ = _
      rw [kAt_of_ks hrows1, getD_append, hrl]
      by_cases hlt : i' < i
      · have h1 := off_succ dim i' (by omega)
        have h2 := off_mono dim (i' + 1) i (by omega) (by omega)
        rw [ite_eq_left (by omega), ← kAt_of_ks rfl]
        exact hr i' j hlt hij hj
      · obtain rfl : i' = i := by omega
        rw [ite_eq_right (by omega), show off dim i' + (j - i' - 1) - off dim i' = j - i' - 1 by omega,
          getD_map_range _ _ _ (by omega), ← kAt_eq _ _ (by omega), hs _ (by omega), hinvv,
          hfirstK, hatRow_getD _ _ (by omega), show i' + (j - i' - 1 + 1) = j by omega]
    · show next1.val.length < s.val.length
      have := congrArg List.length hnext1
      simp [ks] at this
      omega

/-- **`standard`** returns the table of its dimension. -/
theorem standard_eq (dim : Std.Usize) (h : dim.val ≤ 63) :
    ∃ n, ntt.AdditiveNttF64.standard dim = ok n ∧ n.dim = dim ∧ NttIs n := by
  have hle : dim ≤ 63#usize := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_add dim 1#usize (by scalar_tac)
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_mul dim i
    (small_fits _ (by
      rw [hiv]
      exact (Nat.mul_le_mul h (show dim.val + 1 ≤ 64 by scalar_tac)).trans (by decide)))
  obtain ⟨i2, hi2, -⟩ := VerifierProofs.KeccakGkr.usize_div i1 2#usize (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := standard_loop0_spec dim h (Slice.new F64) rfl
  obtain ⟨rows, hrows, hlen, hval⟩ := standard_loop1_spec dim.val h (Slice.new F64) s1
    ⟨0, Nat.zero_le _, by simpa [ks] using congrArg List.length hs1v,
      fun k hk ↦ by
        rw [kAt_of_ks hs1v, getD_map_range _ _ _ (by omega), Nat.zero_add,
          vanRow_zero_getD _ (by omega)],
      by simp [off], fun i' j hi' ↦ by omega⟩
  refine ⟨{ rows := rows, dim := dim }, ?_, rfl, h, hlen, fun i j hij hj ↦ hval i j hij hj⟩
  unfold ntt.AdditiveNttF64.standard
  simp only [massert, hle, ↓reduceIte, Aeneas.Std.bind_ok, hi, hi1, hi2]
  rsteps [with_capacity_eq F64 i2, with_capacity_eq F64 dim, hs1, hrows]
  rfl

end PcsProofs.Ntt
