import VerifierProofs.Field.Ops
import VerifierProofs.Field.Prims

/-!
# `Scaled`: the tables of a fixed multiplier

`Scaled::new r` fills, for each limb `t` and each window `w` of six bits, the table of the
products of `r · y^t` by the 64 words whose bits lie in that window (`Tab`), and `Scaled::mul`
adds one entry per window of its argument: the product by `r` (`scaled_mul`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open Keccak256Proofs (range_next_lt range_next_ge bind_of_eq range_loop)

namespace VerifierProofs.Field
open verifier

attribute [local instance] K.commRing E.commRing

/-! ## The entries of a table, as words of `E` -/

/-- Entry `i` of a table, as the statement's word; zero past the end. -/
def ent (l : List verifier.field.E) (i : ℕ) : E := (l.map toE)[i]?.getD 0

theorem ent_of_lt (l : List verifier.field.E) (i : ℕ) (h : i < l.length) : ent l i = toE l[i] := by
  simp [ent, h]

theorem ent_set (l : List verifier.field.E) (i : ℕ) (x : verifier.field.E) (j : ℕ)
    (h : i < l.length) : ent (l.set i x) j = if j = i then toE x else ent l j := by
  unfold ent
  rw [List.map_set, List.getElem?_set]
  by_cases hj : i = j
  · subst hj
    simp [h]
  · simp [hj, Ne.symm hj]

theorem ent_replicate (n : ℕ) (x : verifier.field.E) (i : ℕ) (hx : toE x = 0) :
    ent (List.replicate n x) i = 0 := by
  unfold ent
  by_cases h : i < n
  · simp [h, hx]
  · simp [h]

/-! ## `Scaled::new` -/

/-- **The innermost loop**: the entries of `2^b + j`, each the entry of `j` plus the power. -/
theorem low_loop (tables : alloc.vec.Vec verifier.field.E) (power : verifier.field.E)
    (table bit e : Std.Usize) (T b : ℕ) (hT : table.val = T) (hb : bit.val = b) (hb6 : b < 6)
    (he : e.val = 2 ^ b) (hlen : T + 64 ≤ tables.val.length) (_ : tables.val.length < 2 ^ 32) :
    ∃ tables', field.Scaled.new_loop0_loop0_loop0_loop0 { start := 0#usize, «end» := e } tables
        power table bit = ok tables' ∧
      tables'.val.length = tables.val.length ∧
      (∀ i, ¬(T + 2 ^ b ≤ i ∧ i < T + 2 ^ (b + 1)) → ent tables'.val i = ent tables.val i) ∧
      ∀ i, T + 2 ^ b ≤ i → i < T + 2 ^ (b + 1) →
        ent tables'.val i = ent tables.val (i - 2 ^ b) + toE power := by
  have hb2 : 2 ^ b ≤ 32 := by
    calc 2 ^ b ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 32 := rfl
  unfold field.Scaled.new_loop0_loop0_loop0_loop0
  obtain ⟨r, hr, h1, h2, h3⟩ := range_loop
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec verifier.field.E ↦
      field.Scaled.new_loop0_loop0_loop0_loop0.body power table bit x.1 x.2) e
    (fun j acc ↦ acc.val.length = tables.val.length ∧
      (∀ i, ¬(T + 2 ^ b ≤ i ∧ i < T + 2 ^ b + j) → ent acc.val i = ent tables.val i) ∧
      ∀ i, T + 2 ^ b ≤ i → i < T + 2 ^ b + j →
        ent acc.val i = ent tables.val (i - 2 ^ b) + toE power)
    (fun i acc hi ↦ by
      unfold field.Scaled.new_loop0_loop0_loop0_loop0.body
      exact (bind_of_eq (range_next_ge i e hi) _).trans rfl)
    (fun i acc hi ⟨hl, hframe, hnew⟩ ↦ by
      obtain ⟨s, hs, hnext⟩ := range_next_lt i e hi
      obtain ⟨i0, hi0, v0⟩ := usize_add table i (by scalar_tac)
      have h0 : i0.val < acc.val.length := by omega
      obtain ⟨e1, he1, ee1⟩ := E.add_spec acc.val[i0.val] power
      obtain ⟨i1, hi1, v1⟩ := usize_shl 1#usize bit
        (by rw [hb]; exact lt_of_le_of_lt (by simpa using hb2) (by norm_num)) (by omega)
      have v1' : i1.val = 2 ^ b := by rw [v1, hb]; simp
      have v2 : (i1 ||| i).val = 2 ^ b + i.val :=
        (usize_or i1 i b (by rw [v1']) (by omega)).trans (by rw [v1'])
      obtain ⟨i3, hi3, v3⟩ := usize_add table (i1 ||| i) (by scalar_tac)
      have h3 : i3.val < acc.val.length := by omega
      obtain ⟨back, hback, eback⟩ := vec_index_mut acc i3 h3
      refine ⟨s, back e1, hs, ?_, ?_, ?_, ?_⟩
      · unfold field.Scaled.new_loop0_loop0_loop0_loop0.body
        refine (bind_of_eq hnext _).trans ?_
        simp [hi0, vec_index acc i0 h0, he1, hi1, lift, hi3, hback]
      · rw [eback, List.length_set, hl]
      · intro j hj
        have hne : j ≠ i3.val := by omega
        rw [eback, ent_set _ _ _ _ h3]
        simp only [hne, ↓reduceIte]
        exact hframe j (by omega)
      · intro j hj1 hj2
        rw [eback, ent_set _ _ _ _ h3]
        by_cases hji : j = i3.val
        · simp only [hji, ↓reduceIte]
          rw [ee1, ← ent_of_lt _ _ h0, hframe _ (by omega)]
          congr 2
          omega
        · simp only [hji, ↓reduceIte]
          exact hnew j hj1 (by omega))
    0#usize tables (by scalar_tac) ⟨rfl, fun i _ ↦ rfl, fun i h1 h2 ↦ absurd h2 (by simp; omega)⟩
  refine ⟨r, hr, h1, fun i hi ↦ h2 i (by rw [he]; omega), fun i hi1 hi2 ↦ h3 i hi1 (by rw [he]; omega)⟩

/-- The table of the window `w` at the block `q`: entry `n` is the product of `M` by the word
whose window `w` is `n`, for the `n` that fit below `x^64`. -/
def Win (l : List verifier.field.E) (q : ℕ) (M : E) (w : ℕ) : Prop :=
  ∀ n < 64, n * 2 ^ (6 * w) < 2 ^ 64 → ent l (q * 64 + n) = M * ofK (K.ofBits (n * 2 ^ (6 * w)))

/-- **The loop over the six bits of a window**: it fills the window's table from its zero entry,
and leaves the power six steps on. -/
theorem bit_loop (tables : alloc.vec.Vec verifier.field.E) (power : verifier.field.E)
    (table : Std.Usize) (q w : ℕ) (M : E) (hT : table.val = q * 64) (hq : q < 33)
    (hlen : tables.val.length = 2112) (hp : toE power = M * ofK (gpow (6 * w)))
    (h0 : ent tables.val (q * 64) = 0) :
    ∃ tables' power', field.Scaled.new_loop0_loop0_loop0
        { start := 0#usize, «end» := field.WINDOW } tables power table = ok (tables', power') ∧
      tables'.val.length = 2112 ∧
      (∀ i, ¬(q * 64 ≤ i ∧ i < q * 64 + 64) → ent tables'.val i = ent tables.val i) ∧
      Win tables'.val q M w ∧ toE power' = M * ofK (gpow (6 * w + 6)) := by
  unfold field.Scaled.new_loop0_loop0_loop0
  obtain ⟨⟨r, p⟩, hr, h1, h2, h3, h4⟩ := range_loop
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec verifier.field.E × verifier.field.E ↦
      field.Scaled.new_loop0_loop0_loop0.body table x.1 x.2.1 x.2.2) field.WINDOW
    (fun b acc ↦ acc.1.val.length = 2112 ∧
      (∀ i, ¬(q * 64 ≤ i ∧ i < q * 64 + 2 ^ b) → ent acc.1.val i = ent tables.val i) ∧
      (∀ n < 2 ^ b, n * 2 ^ (6 * w) < 2 ^ 64 →
        ent acc.1.val (q * 64 + n) = M * ofK (K.ofBits (n * 2 ^ (6 * w)))) ∧
      toE acc.2 = M * ofK (gpow (6 * w + b)))
    (fun i acc hi ↦ by
      unfold field.Scaled.new_loop0_loop0_loop0.body
      exact (bind_of_eq (range_next_ge i field.WINDOW hi) _).trans rfl)
    (fun i ⟨acc, pw⟩ hi ⟨hl, hframe, hent, hpw⟩ ↦ by
      rw [WINDOW_val] at hi
      simp only at hl hframe hent hpw
      have hb2 : 2 ^ i.val ≤ 32 := by
        calc 2 ^ i.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 32 := rfl
      obtain ⟨s, hs, hnext⟩ := range_next_lt i field.WINDOW (by rw [WINDOW_val]; exact hi)
      obtain ⟨e, he, ve⟩ := usize_shl 1#usize i
        (lt_of_le_of_lt (by simpa using hb2) (by norm_num)) (by omega)
      have ve' : e.val = 2 ^ i.val := by rw [ve]; simp
      obtain ⟨t1, ht1, l1, f1, n1⟩ := low_loop acc pw table i e (q * 64) i.val hT rfl hi ve'
        (by omega) (by omega)
      obtain ⟨x0, hx0, ex0⟩ := times_x_spec pw.c0
      obtain ⟨x1, hx1, ex1⟩ := times_x_spec pw.c1
      obtain ⟨x2, hx2, ex2⟩ := times_x_spec pw.c2
      refine ⟨s, (t1, { c0 := x0, c1 := x1, c2 := x2 }), hs, ?_, ?_, ?_, ?_, ?_⟩
      · unfold field.Scaled.new_loop0_loop0_loop0.body
        refine (bind_of_eq hnext _).trans ?_
        simp [he, ht1, hx0, hx1, hx2, field.E.new]
      · exact l1.trans hl
      · intro j hj
        rw [hs, Nat.pow_succ] at hj
        rw [f1 j (by rw [Nat.pow_succ]; omega)]
        exact hframe j (by omega)
      · intro n hn hfit
        rw [hs, Nat.pow_succ] at hn
        by_cases hlow : n < 2 ^ i.val
        · rw [f1 _ (by omega)]
          exact hent n hlow hfit
        · obtain ⟨j, rfl⟩ : ∃ j, n = 2 ^ i.val + j := ⟨n - 2 ^ i.val, by omega⟩
          have hj : j < 2 ^ i.val := by omega
          have hjfit : j * 2 ^ (6 * w) < 2 ^ 64 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hfit
          rw [n1 _ (by omega) (by rw [Nat.pow_succ]; omega),
            show q * 64 + (2 ^ i.val + j) - 2 ^ i.val = q * 64 + j by omega, hent j hj hjfit, hpw,
            window_entry M w i.val j hj hfit]
      · show toE { c0 := x0, c1 := x1, c2 := x2 } = _
        rw [hs, ← Nat.add_assoc, gpow, ofK_mul, ← _root_.mul_assoc, ← hpw, ← mulX_eq]
        exact E.limbs_eq ex0 ex1 ex2)
    0#usize (tables, power) (by scalar_tac)
    ⟨hlen, fun i _ ↦ rfl, fun n hn _ ↦ by
      obtain rfl : n = 0 := by simpa using hn
      rw [Nat.add_zero, h0, Nat.zero_mul]
      show (0 : E) = M * ofK 0
      rw [ofK_zero, mul_zero], hp⟩
  rw [WINDOW_val] at h2 h3 h4
  exact ⟨r, p, hr, h1, h2, h3, h4⟩

/-- **The loop over the windows of a limb**: it fills the limb's eleven tables, from zeros. -/
theorem window_loop (tables : alloc.vec.Vec verifier.field.E) (monomial : verifier.field.E)
    (i limb : Std.Usize) (t : ℕ) (hi : i.val = 11) (ht : limb.val = t) (ht3 : t < 3)
    (hlen : tables.val.length = 2112)
    (h0 : ∀ j, t * 704 ≤ j → ent tables.val j = 0) :
    ∃ tables', field.Scaled.new_loop0_loop0 i { start := 0#usize, «end» := i } tables limb
        monomial = ok tables' ∧
      tables'.val.length = 2112 ∧
      (∀ j, ¬(t * 704 ≤ j ∧ j < (t + 1) * 704) → ent tables'.val j = ent tables.val j) ∧
      ∀ w < 11, Win tables'.val (t * 11 + w) (toE monomial) w := by
  unfold field.Scaled.new_loop0_loop0
  obtain ⟨⟨r, p⟩, hr, h1, h2, h3, -⟩ := range_loop_of
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec verifier.field.E × verifier.field.E ↦
      field.Scaled.new_loop0_loop0.body i limb x.1 x.2.1 x.2.2) i Prod.fst
    (fun w acc ↦ acc.1.val.length = 2112 ∧
      (∀ j, ¬(t * 704 ≤ j ∧ j < (t * 11 + w) * 64) → ent acc.1.val j = ent tables.val j) ∧
      (∀ w' < w, Win acc.1.val (t * 11 + w') (toE monomial) w') ∧
      toE acc.2 = toE monomial * ofK (gpow (6 * w)))
    (fun k acc hk ↦ by
      unfold field.Scaled.new_loop0_loop0.body
      exact (bind_of_eq (range_next_ge k i hk) _).trans rfl)
    (fun k ⟨acc, pw⟩ hk ⟨hl, hframe, hwin, hpw⟩ ↦ by
      simp only at hl hframe hwin hpw
      obtain ⟨s, hs, hnext⟩ := range_next_lt k i hk
      obtain ⟨i1, hi1, v1⟩ := usize_mul limb i (by scalar_tac)
      obtain ⟨i2, hi2, v2⟩ := usize_add i1 k (by scalar_tac)
      have v2' : i2.val = t * 11 + k.val := by rw [v2, v1, ht, hi]
      obtain ⟨tb, htb, vtb⟩ := usize_shl i2 field.WINDOW
        (by rw [WINDOW_val, v2']; omega) (by rw [WINDOW_val]; omega)
      have vtb' : tb.val = (t * 11 + k.val) * 64 := by rw [vtb, WINDOW_val, v2']; rfl
      obtain ⟨t1, p1, hloop, l1, f1, w1, e1⟩ := bit_loop acc pw tb (t * 11 + k.val) k.val
        (toE monomial) vtb' (by omega) hl hpw
        (by rw [hframe _ (by omega)]; exact h0 _ (by omega))
      refine ⟨s, (t1, p1), hs, ?_, l1, ?_, ?_, ?_⟩
      · unfold field.Scaled.new_loop0_loop0.body
        refine (bind_of_eq hnext _).trans ?_
        simp [hi1, hi2, htb, hloop]
      · intro j hj
        rw [f1 j (by omega)]
        exact hframe j (by omega)
      · intro w' hw'
        by_cases hlt : w' < k.val
        · intro n hn hfit
          rw [f1 _ (by omega)]
          exact hwin w' hlt n hn hfit
        · obtain rfl : w' = k.val := by omega
          exact w1
      · show toE p1 = _
        rw [e1, hs]
        rfl)
    0#usize (tables, monomial) (by scalar_tac)
    ⟨hlen, fun j _ ↦ rfl, fun w' hw' ↦ absurd hw' (by simp), by
      show toE monomial = toE monomial * ofK 1
      rw [ofK_one, mul_one]⟩
  rw [hi] at h2 h3
  exact ⟨r, hr, h1, fun j hj ↦ h2 j (by omega), h3⟩

/-- What `Scaled::new r` builds, `R` the word of `r`: for every limb `t` and window `w`, the
table of the products of `R · y^t`. -/
def Tab (R : E) (l : List verifier.field.E) : Prop :=
  l.length = 2112 ∧ ∀ t < 3, ∀ w < 11, Win l (t * 11 + w) (R * ypow t) w

/-- **The loop over the limbs.** -/
theorem limb_loop (tables : alloc.vec.Vec verifier.field.E) (r : verifier.field.E) (i : Std.Usize)
    (hi : i.val = 11) (hlen : tables.val.length = 2112) (h0 : ∀ j, ent tables.val j = 0) :
    ∃ tables', field.Scaled.new_loop0 i { start := 0#usize, «end» := 3#usize } tables r =
        ok tables' ∧ Tab (toE r) tables'.val := by
  unfold field.Scaled.new_loop0
  obtain ⟨⟨res, m⟩, hr, h1, h2, -, -⟩ := range_loop_of
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec verifier.field.E × verifier.field.E ↦
      field.Scaled.new_loop0.body i x.1 x.2.1 x.2.2) 3#usize Prod.fst
    (fun t acc ↦ acc.1.val.length = 2112 ∧
      (∀ t' < t, ∀ w < 11, Win acc.1.val (t' * 11 + w) (toE r * ypow t') w) ∧
      (∀ j, t * 704 ≤ j → ent acc.1.val j = 0) ∧
      toE acc.2 = toE r * ypow t)
    (fun k acc hk ↦ by
      unfold field.Scaled.new_loop0.body
      exact (bind_of_eq (range_next_ge k 3#usize hk) _).trans rfl)
    (fun k ⟨acc, m⟩ hk ⟨hl, hwin, hzero, hm⟩ ↦ by
      simp only at hl hwin hzero hm
      have hk3 : k.val < 3 := hk
      obtain ⟨s, hs, hnext⟩ := range_next_lt k 3#usize hk
      obtain ⟨t1, hloop, l1, f1, w1⟩ := window_loop acc m i k k.val hi rfl hk3 hl hzero
      refine ⟨s, (t1, { c0 := m.c2, c1 := m.c0 ^^^ m.c2, c2 := m.c1 }), hs, ?_, l1, ?_, ?_, ?_⟩
      · unfold field.Scaled.new_loop0.body
        refine (bind_of_eq hnext _).trans ?_
        simp [hloop, lift, field.E.new]
      · intro t' ht' w hw
        by_cases hlt : t' < k.val
        · intro n hn hfit
          rw [f1 _ (by omega)]
          exact hwin t' hlt w hw n hn hfit
        · obtain rfl : t' = k.val := by omega
          rw [← hm]
          exact w1 w hw
      · intro j hj
        rw [hs] at hj
        rw [f1 j fun h ↦ absurd hj (Nat.not_le.mpr h.2)]
        exact hzero j (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hj)
      · show toE { c0 := m.c2, c1 := m.c0 ^^^ m.c2, c2 := m.c1 } = _
        rw [hs, ypow, ← _root_.mul_assoc, ← hm, ← mulY_eq]
        rfl)
    0#usize (tables, r) (by scalar_tac)
    ⟨hlen, fun t' ht' ↦ absurd ht' (by simp), fun j _ ↦ h0 j, by
      show toE r = toE r * 1
      rw [mul_one]⟩
  exact ⟨res, hr, h1, h2⟩

/-- **`Scaled::new`** builds the tables of its argument. -/
theorem scaled_new (r : verifier.field.E) :
    ∃ s, field.Scaled.new r = ok s ∧ Tab (toE r) s.val := by
  obtain ⟨i, hi, vi⟩ := windows_per_limb
  obtain ⟨i1, hi1, v1⟩ := usize_mul 3#usize i (by scalar_tac)
  obtain ⟨i2, hi2, v2⟩ := usize_shl i1 field.WINDOW
    (by rw [WINDOW_val, v1, vi]; norm_num) (by rw [WINDOW_val]; omega)
  obtain ⟨z, hz, ez⟩ := E.ZERO_spec
  obtain ⟨tables, htables, vt⟩ := vec_from_elem field.E.Insts.CoreCloneClone E.clone_spec z i2
  have hlen : tables.val.length = 2112 := by
    rw [vt, List.length_replicate, v2, WINDOW_val, v1, vi]
    rfl
  obtain ⟨s, hs, hTab⟩ := limb_loop tables r i vi hlen
    (fun j ↦ by rw [vt]; exact ent_replicate _ _ _ ez)
  refine ⟨s, ?_, hTab⟩
  unfold field.Scaled.new
  simp [hi, hi1, hi2, hz, htables, hs]

/-! ## `Scaled::mul` -/

/-- **The loop over the windows of a limb**: one entry per window, the product by the limb. -/
theorem mul_window_loop (s : verifier.field.Scaled) (R : E) (hTab : Tab R s.val)
    (i i1 : Std.Usize) (limb : Std.U64) (t : ℕ) (hi : i.val = 11) (ht : i1.val = t) (ht3 : t < 3)
    (product : verifier.field.E) :
    ∃ p, field.Scaled.mul_loop0_loop0 i { start := 0#usize, «end» := i } s product i1 limb =
        ok (s, p) ∧ toE p = toE product + R * ypow t * ofK (toK limb) := by
  have hlimb : limb.val < 2 ^ 64 := limb.bv.isLt
  unfold field.Scaled.mul_loop0_loop0
  obtain ⟨⟨s', p⟩, hr, h1, h2⟩ := range_loop
    (fun x : core.ops.range.Range Std.Usize × verifier.field.Scaled × verifier.field.E ↦
      field.Scaled.mul_loop0_loop0.body i i1 limb x.1 x.2.1 x.2.2) i
    (fun w acc ↦ acc.1 = s ∧
      toE acc.2 = toE product + R * ypow t * ofK (K.ofBits (limb.val % 2 ^ (6 * w))))
    (fun k acc hk ↦ by
      unfold field.Scaled.mul_loop0_loop0.body
      exact (bind_of_eq (range_next_ge k i hk) _).trans rfl)
    (fun k ⟨s', p⟩ hk ⟨hs', hp⟩ ↦ by
      simp only at hs' hp
      subst hs'
      have hk11 : k.val < 11 := by omega
      obtain ⟨nx, hnx, hnext⟩ := range_next_lt k i hk
      obtain ⟨i2, hi2, v2⟩ := usize_mul i1 i (by scalar_tac)
      obtain ⟨tb, htb, vtb⟩ := usize_add i2 k (by scalar_tac)
      have vtb' : tb.val = t * 11 + k.val := by rw [vtb, v2, ht, hi]
      obtain ⟨i3, hi3, v3⟩ := usize_shl tb field.WINDOW
        (by rw [WINDOW_val, vtb']; omega) (by rw [WINDOW_val]; omega)
      have v3' : i3.val = (t * 11 + k.val) * 64 := by rw [v3, WINDOW_val, vtb']; rfl
      obtain ⟨i4, hi4, v4⟩ := usize_mul field.WINDOW k (by rw [WINDOW_val]; scalar_tac)
      have v4' : i4.val = 6 * k.val := by rw [v4, WINDOW_val]
      obtain ⟨i5, hi5, v5⟩ := u64_shr_usize limb i4 (by omega)
      obtain ⟨i7, hi7, v7⟩ := usize_shl 1#usize field.WINDOW
        (by rw [WINDOW_val]; norm_num) (by rw [WINDOW_val]; omega)
      have v7' : i7.val = 64 := by rw [v7, WINDOW_val]; rfl
      obtain ⟨i8, hi8, v8⟩ := usize_sub i7 1#usize (by rw [v7']; decide)
      have v8' : i8.val = 63 := by rw [v8, v7']; rfl
      have v9 : (UScalar.cast .Usize i5 &&& i8).val = limb.val / 2 ^ (6 * k.val) % 64 := by
        rw [cast_and i5 i8 v8', v5, v4']
      have hn : limb.val / 2 ^ (6 * k.val) % 64 < 64 := Nat.mod_lt _ (by omega)
      obtain ⟨ix, hix⟩ : ∃ ix, i3 ||| (UScalar.cast .Usize i5 &&& i8) = ix := ⟨_, rfl⟩
      have v10 : ix.val = (t * 11 + k.val) * 64 + limb.val / 2 ^ (6 * k.val) % 64 := by
        rw [← hix, usize_or i3 _ 6 ⟨t * 11 + k.val, by rw [v3']; ring⟩ (by rw [v9]; exact hn), v3',
          v9]
      have hlt : ix.val < s'.val.length := by
        rw [v10, hTab.1]
        omega
      obtain ⟨p1, hp1, ep1⟩ := E.add_assign_spec p s'.val[ix.val]
      have hfit : limb.val / 2 ^ (6 * k.val) % 64 * 2 ^ (6 * k.val) < 2 ^ 64 :=
        lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _))
          (Nat.div_mul_le_self _ _)) hlimb
      refine ⟨nx, (s', p1), hnx, ?_, rfl, ?_⟩
      · unfold field.Scaled.mul_loop0_loop0.body
        refine (bind_of_eq hnext _).trans ?_
        simp [hi2, htb, hi3, hi4, hi5, hi7, hi8, lift, hix, vec_index s' ix hlt, hp1]
      · show toE p1 = _
        rw [ep1, hp, ← ent_of_lt _ _ hlt, v10, hTab.2 t ht3 k.val hk11 _ hn hfit, hnx,
          ← window_sum (R * ypow t) limb.val k.val]
        ring)
    0#usize (s, product) (by scalar_tac)
    ⟨rfl, by
      show toE product = toE product + R * ypow t * ofK (K.ofBits (limb.val % 2 ^ (6 * 0)))
      rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
      show _ = _ + R * ypow t * ofK 0
      rw [ofK_zero, mul_zero, add_zero]⟩
  simp only at h1 h2
  subst h1
  refine ⟨p, hr, ?_⟩
  rw [h2, hi, Nat.mod_eq_of_lt (lt_of_lt_of_le hlimb (Nat.pow_le_pow_right (by omega) (by omega)))]
  exact congrArg (fun k ↦ toE product + R * ypow t * ofK k) (ofBits_toNat limb.bv)

/-- One turn of the loop over the limbs: the product by the limb, in `y^count`. -/
theorem mul_limb_body (s : verifier.field.Scaled) (R : E) (hTab : Tab R s.val)
    (it : core.array.iter.IntoIter Std.U64 3#usize) (c : Std.Usize) (x : Std.U64)
    (l : List Std.U64) (hit : it.val = x :: l) (hc : c.val < 3) (product : verifier.field.E) :
    ∃ (it' : core.array.iter.IntoIter Std.U64 3#usize) (c' : Std.Usize) (p : verifier.field.E),
      field.Scaled.mul_loop0.body { iter := it, count := c } s product =
        ok (.cont ({ iter := it', count := c' }, s, p)) ∧
      it'.val = l ∧ c'.val = c.val + 1 ∧
      toE p = toE product + R * ypow c.val * ofK (toK x) := by
  obtain ⟨it', hnext, hit'⟩ := array_iter_next_cons 3#usize x l it hit
  obtain ⟨c', hc', vc'⟩ := usize_add c 1#usize (by scalar_tac)
  obtain ⟨i, hi, vi⟩ := windows_per_limb
  obtain ⟨p, hp, ep⟩ := mul_window_loop s R hTab i c x c.val vi rfl hc product
  refine ⟨it', c', p, ?_, hit', vc', ep⟩
  unfold field.Scaled.mul_loop0.body
  simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
    hnext, hc', hi, hp]

/-- The last turn: the array is exhausted. -/
theorem mul_limb_done (s : verifier.field.Scaled) (it : core.array.iter.IntoIter Std.U64 3#usize)
    (c : Std.Usize) (hit : it.val = []) (product : verifier.field.E) :
    field.Scaled.mul_loop0.body { iter := it, count := c } s product = ok (.done product) := by
  unfold field.Scaled.mul_loop0.body
  simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
    array_iter_next_nil 3#usize it hit]

/-- **`Scaled::mul`**, on tables built for `R`, is the product by `R`. -/
theorem scaled_mul (s : verifier.field.Scaled) (R : E) (hTab : Tab R s.val)
    (a : verifier.field.E) :
    ∃ c, field.Scaled.mul s a = ok c ∧ toE c = R * toE a := by
  obtain ⟨z, hz, ez⟩ := E.ZERO_spec
  obtain ⟨it1, c1, p1, hb1, hit1, hc1, e1⟩ := mul_limb_body s R hTab
    (Array.make 3#usize [a.c0, a.c1, a.c2]).to_slice 0#usize a.c0 [a.c1, a.c2] (by simp)
    (by decide) z
  obtain ⟨it2, c2, p2, hb2, hit2, hc2, e2⟩ := mul_limb_body s R hTab it1 c1 a.c1 [a.c2] hit1
    (by rw [hc1]; decide) p1
  obtain ⟨it3, c3, p3, hb3, hit3, -, e3⟩ := mul_limb_body s R hTab it2 c2 a.c2 [] hit2
    (by rw [hc2, hc1]; decide) p2
  have hb4 := mul_limb_done s it3 c3 hit3 p3
  refine ⟨p3, ?_, ?_⟩
  · have hii : core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (Array.make 3#usize [a.c0, a.c1, a.c2]) =
        ok (Array.make 3#usize [a.c0, a.c1, a.c2]).to_slice := Aeneas.Std.bind_ok _ _
    unfold field.Scaled.mul field.Scaled.mul_loop0
    rw [hz, Aeneas.Std.bind_ok, hii]
    erw [Aeneas.Std.bind_ok]
    simp only [core.iter.traits.iterator.Iterator.enumerate.default,
      core.iter.adapters.enumerate.Enumerate.new, Aeneas.Std.bind_ok]
    rw [loop.eq_def]
    simp only [hb1, Aeneas.Std.bind_ok]
    rw [loop.eq_def]
    simp only [hb2, Aeneas.Std.bind_ok]
    rw [loop.eq_def]
    simp only [hb3, Aeneas.Std.bind_ok]
    rw [loop.eq_def]
    simp only [hb4, Aeneas.Std.bind_ok]
  · have v1 : c1.val = 1 := hc1
    have v2 : c2.val = 2 := by rw [hc2, v1]
    rw [e3, e2, e1, ez, v1, v2, show (0#usize).val = 0 from rfl]
    conv_rhs => rw [E.eq_limbs (toE a)]
    show _ = R * (ypow 0 * ofK (toK a.c0) + ypow 1 * ofK (toK a.c1) + ypow 2 * ofK (toK a.c2))
    ring

/-- **`Scaled::new r` multiplies by `r`.** -/
theorem scaled_new_mul (r : verifier.field.E) :
    ∃ s, field.Scaled.new r = ok s ∧
      ∀ a : verifier.field.E, ∃ c, field.Scaled.mul s a = ok c ∧ toE c = toE r * toE a := by
  obtain ⟨s, hs, hTab⟩ := scaled_new r
  exact ⟨s, hs, scaled_mul s (toE r) hTab⟩

end VerifierProofs.Field
