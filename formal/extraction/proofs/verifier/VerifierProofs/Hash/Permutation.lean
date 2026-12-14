import Verifier
import Keccak256Proofs.Keccak
import Keccak256Proofs.Library

/-!
# The verifier's `keccak_f` is Keccak-f[1600]

`verifier::hash::keccak_f`, as extracted, against the statement's `keccakF1600`
(`formal/Statement/Keccak.lean`), whose round the patched Rust follows loop for loop: the column
parities, θ's `d`, θ, ρ and π through the tables `KECCAK_RHO` and `KECCAK_PI`, χ and ι.

Each loop writes one index a turn, so each is an instance of `fill_loop` (or, for ρ and π, of
`Keccak256Proofs.range_loop` with the statement's fold as invariant); `round_eq` then reads the
five results as the statement's `Keccak.round`, and `rounds` is the induction over the round
constants. Results are stated through `Keccak256Proofs.toState` and `lane64`, which
`VerifierProofs.toState` and `VerifierProofs.lane` unfold to.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open LeanVM.Parameters LeanVM.Semantics
open Keccak256Proofs (lane64 toState range_next_lt range_next_ge range_loop)
open Keccak256Proofs.Permutation (exists_of_spec range_step range_stop loop_induct)

namespace VerifierProofs.Hash

namespace Permutation
open verifier

theorem set_getElem! {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (v : α) (hi : i < l.length) :
    (l.set i v)[k]! = if k = i then v else l[k]! := by
  by_cases hk : k < l.length
  · rw [getElem!_pos _ _ (by simpa using hk), List.getElem_set, getElem!_pos l k hk]
    simp only [eq_comm]
  · have : k ≠ i := by omega
    simp [hk, this]

/-- A loop over `0..n` whose turn `i` writes at index `i` a value that `P i` holds of, reading
nothing it wrote: it returns the array with such a value at each `k < n` and the rest as it was. -/
theorem fill_loop_pred {α : Type} [Inhabited α] {N : Std.Usize}
    (body : core.ops.range.Range Std.Usize × Array α N →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × Array α N) (Array α N)))
    (e : Std.Usize) (n : ℕ) (he : e.val = n) (hn : n ≤ N.val) (P : ℕ → α → Prop) (init : Array α N)
    (hdone : ∀ (i : Std.Usize) acc, e.val ≤ i.val →
      body ({ start := i, «end» := e }, acc) = ok (.done acc))
    (hstep : ∀ (i : Std.Usize) (acc : Array α N), i.val < n →
      acc.val[i.val]! = init.val[i.val]! →
      ∃ (i' : Std.Usize) (acc' : Array α N) (v : α), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, acc) = ok (.cont ({ start := i', «end» := e }, acc')) ∧
        acc'.val = acc.val.set i.val v ∧ P i.val v) :
    ∃ r, loop body ({ start := 0#usize, «end» := e }, init) = ok r ∧
      (∀ k < n, P k r.val[k]!) ∧ ∀ k, n ≤ k → r.val[k]! = init.val[k]! := by
  obtain ⟨r, hr, hinv⟩ := range_loop body e
    (fun i acc ↦ ∀ k, if k < i then P k acc.val[k]! else acc.val[k]! = init.val[k]!) hdone (by
      intro i acc hi hinv
      have hlen : acc.val.length = N.val := acc.property
      obtain ⟨i', acc', v, hi', hb, hacc, hv⟩ :=
        hstep i acc (by omega) (by simpa using hinv i.val)
      refine ⟨i', acc', hi', hb, fun k ↦ ?_⟩
      rw [hacc, hi', set_getElem! acc.val i.val k _ (by omega)]
      by_cases hki : k = i.val
      · subst hki
        simpa using hv
      · have hk := hinv k
        rw [ite_eq_right hki]
        split_ifs at hk ⊢ <;> first | exact hk | omega)
    0#usize init (by simp) (by simp)
  refine ⟨r, hr, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa [he, hk] using hinv k
  · simpa [he, Nat.not_lt.mpr hk] using hinv k

/-- A loop over `0..n` whose turn `i` writes `f i` at index `i`, reading nothing it wrote: it
returns the array with `f k` at each `k < n` and the rest as it was. -/
theorem fill_loop {α : Type} [Inhabited α] {N : Std.Usize}
    (body : core.ops.range.Range Std.Usize × Array α N →
      RustM (ControlFlow (core.ops.range.Range Std.Usize × Array α N) (Array α N)))
    (e : Std.Usize) (n : ℕ) (he : e.val = n) (hn : n ≤ N.val) (f : ℕ → α) (init : Array α N)
    (hdone : ∀ (i : Std.Usize) acc, e.val ≤ i.val →
      body ({ start := i, «end» := e }, acc) = ok (.done acc))
    (hstep : ∀ (i : Std.Usize) (acc : Array α N), i.val < n →
      acc.val[i.val]! = init.val[i.val]! →
      ∃ (i' : Std.Usize) (acc' : Array α N), i'.val = i.val + 1 ∧
        body ({ start := i, «end» := e }, acc) = ok (.cont ({ start := i', «end» := e }, acc')) ∧
        acc'.val = acc.val.set i.val (f i.val)) :
    ∃ r, loop body ({ start := 0#usize, «end» := e }, init) = ok r ∧
      (∀ k < n, r.val[k]! = f k) ∧ ∀ k, n ≤ k → r.val[k]! = init.val[k]! :=
  fill_loop_pred body e n he hn (fun k v ↦ v = f k) init hdone fun i acc hi hacc ↦ by
    obtain ⟨i', acc', hi', hb, hv⟩ := hstep i acc hi hacc
    exact ⟨i', acc', _, hi', hb, hv, rfl⟩

theorem c_body (a : Array Std.U64 25#usize) (x e : Std.Usize) (c : Array Std.U64 5#usize)
    (he : e.val = 5) (hx : x.val < e.val) :
    ∃ (s : Std.Usize) (c' : Array Std.U64 5#usize), s.val = x.val + 1 ∧
      hash.keccak_f_loop0_loop0.body a { start := x, «end» := e } c =
        ok (.cont ({ start := s, «end» := e }, c')) ∧
      c'.val = c.val.set x.val (a.val[x.val]! ^^^ a.val[x.val + 5]! ^^^ a.val[x.val + 10]! ^^^
        a.val[x.val + 15]! ^^^ a.val[x.val + 20]!) := by
  obtain ⟨s, hs, -⟩ := range_next_lt x e hx
  have : hash.keccak_f_loop0_loop0.body a { start := x, «end» := e } c ⦃ r => ∃ c',
      r = .cont ({ start := s, «end» := e }, c') ∧
      c'.val = c.val.set x.val (a.val[x.val]! ^^^ a.val[x.val + 5]! ^^^ a.val[x.val + 10]! ^^^
        a.val[x.val + 15]! ^^^ a.val[x.val + 20]!) ⦄ := by
    unfold hash.keccak_f_loop0_loop0.body
    rw [range_step x e s hx hs]
    simp only [Aeneas.Std.bind_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have h0 : x.val < a.val.length := by scalar_tac
    have h1 : x.val + 5 < a.val.length := by scalar_tac
    have h2 : x.val + 10 < a.val.length := by scalar_tac
    have h3 : x.val + 15 < a.val.length := by scalar_tac
    have h4 : x.val + 20 < a.val.length := by scalar_tac
    simp_all only [getElem!_pos, Array.set_val_eq]
    congr 1
    rw [UScalar.eq_equiv_bv_eq]
    simp_all
  obtain ⟨r, hr, c', rfl, hc⟩ := exists_of_spec this
  exact ⟨s, c', hs, hr, hc⟩

theorem c_done (a : Array Std.U64 25#usize) (x e : Std.Usize) (c : Array Std.U64 5#usize)
    (hx : e.val ≤ x.val) :
    hash.keccak_f_loop0_loop0.body a { start := x, «end» := e } c = ok (.done c) := by
  unfold hash.keccak_f_loop0_loop0.body
  rw [range_stop _ _ hx]
  simp

/-- Rotate left by `n < 64`, on a Rust lane. -/
def rotl (x : Std.U64) (n : ℕ) : Std.U64 := if n = 0 then x else Keccak256Proofs.Permutation.rl x n

theorem lane64_rotl (x : Std.U64) (n : ℕ) (h : n < 64) :
    lane64 (rotl x n) = Keccak.rot (lane64 x) n := by
  rw [Keccak256Proofs.KeccakSpec.rot_eq _ _ h, rotl]
  split_ifs with h0
  · subst h0
    exact (Keccak256Proofs.Permutation.rotl_zero _).symm
  · exact Keccak256Proofs.Permutation.lane64_rl x n (by omega) h

theorem rotate_left_spec (x : Std.U64) (n : Std.U32) (h : n.val < 64) :
    core.num.U64.rotate_left x n ⦃ r => r = rotl x n.val ⦄ := by
  unfold core.num.U64.rotate_left
  step*
  · have hn : n.val = 0 := by scalar_tac
    rw [rotl, ite_eq_left hn]
  · have hm : m.val = n.val := by scalar_tac
    have hn : n.val ≠ 0 := by
      intro h0
      have : m = 0#u32 := UScalar.eq_of_val_eq (by rw [hm, h0]; rfl)
      contradiction
    rw [rotl, ite_eq_right hn, UScalar.eq_equiv_bv_eq, UScalar.bv_xor, i_post1, i2_post1, i1_post, hm]
    exact Keccak256Proofs.Permutation.xor_or _ _ (by omega) (by omega)

attribute [local step] rotate_left_spec

/-- `d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)`. -/
theorem d_body (c : Array Std.U64 5#usize) (x e : Std.Usize) (d : Array Std.U64 5#usize)
    (he : e.val = 5) (hx : x.val < e.val) :
    ∃ (s : Std.Usize) (d' : Array Std.U64 5#usize), s.val = x.val + 1 ∧
      hash.keccak_f_loop0_loop1.body c { start := x, «end» := e } d =
        ok (.cont ({ start := s, «end» := e }, d')) ∧
      d'.val = d.val.set x.val (c.val[(x.val + 4) % 5]! ^^^ rotl c.val[(x.val + 1) % 5]! 1) := by
  obtain ⟨s, hs, -⟩ := range_next_lt x e hx
  have : hash.keccak_f_loop0_loop1.body c { start := x, «end» := e } d ⦃ r => ∃ d',
      r = .cont ({ start := s, «end» := e }, d') ∧
      d'.val = d.val.set x.val (c.val[(x.val + 4) % 5]! ^^^ rotl c.val[(x.val + 1) % 5]! 1) ⦄ := by
    unfold hash.keccak_f_loop0_loop1.body
    rw [range_step x e s hx hs]
    simp only [Aeneas.Std.bind_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have h0 : (x.val + 4) % 5 < c.val.length := by scalar_tac
    have h1 : (x.val + 1) % 5 < c.val.length := by scalar_tac
    simp_all only [getElem!_pos, Array.set_val_eq]
    congr 1
    rw [UScalar.eq_equiv_bv_eq]
    simp_all
  obtain ⟨r, hr, d', rfl, hd⟩ := exists_of_spec this
  exact ⟨s, d', hs, hr, hd⟩

theorem d_done (c : Array Std.U64 5#usize) (x e : Std.Usize) (d : Array Std.U64 5#usize)
    (hx : e.val ≤ x.val) :
    hash.keccak_f_loop0_loop1.body c { start := x, «end» := e } d = ok (.done d) := by
  unfold hash.keccak_f_loop0_loop1.body
  rw [range_stop _ _ hx]
  simp

/-- θ: `a[i] ^= d[i % 5]`. -/
theorem theta_body (d : Array Std.U64 5#usize) (i e : Std.Usize) (a : Array Std.U64 25#usize)
    (he : e.val = 25) (hi : i.val < e.val) :
    ∃ (s : Std.Usize) (a' : Array Std.U64 25#usize), s.val = i.val + 1 ∧
      hash.keccak_f_loop0_loop2.body d { start := i, «end» := e } a =
        ok (.cont ({ start := s, «end» := e }, a')) ∧
      a'.val = a.val.set i.val (a.val[i.val]! ^^^ d.val[i.val % 5]!) := by
  obtain ⟨s, hs, -⟩ := range_next_lt i e hi
  have : hash.keccak_f_loop0_loop2.body d { start := i, «end» := e } a ⦃ r => ∃ a',
      r = .cont ({ start := s, «end» := e }, a') ∧
      a'.val = a.val.set i.val (a.val[i.val]! ^^^ d.val[i.val % 5]!) ⦄ := by
    unfold hash.keccak_f_loop0_loop2.body
    rw [range_step i e s hi hs]
    simp only [Aeneas.Std.bind_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have h0 : i.val < a.val.length := by scalar_tac
    have h1 : i.val % 5 < d.val.length := by scalar_tac
    simp_all only [getElem!_pos, Array.set_val_eq]
    congr 1
    rw [UScalar.eq_equiv_bv_eq]
    simp_all
  obtain ⟨r, hr, a', rfl, ha⟩ := exists_of_spec this
  exact ⟨s, a', hs, hr, ha⟩

theorem theta_done (d : Array Std.U64 5#usize) (i e : Std.Usize) (a : Array Std.U64 25#usize)
    (hi : e.val ≤ i.val) :
    hash.keccak_f_loop0_loop2.body d { start := i, «end» := e } a = ok (.done a) := by
  unfold hash.keccak_f_loop0_loop2.body
  rw [range_stop _ _ hi]
  simp

/-- χ: `a[i] = b[i] ^ (!b[row + (x + 1) % 5] & b[row + (x + 2) % 5])`. -/
theorem chi_body (b : Array Std.U64 25#usize) (i e : Std.Usize) (a : Array Std.U64 25#usize)
    (he : e.val = 25) (hi : i.val < e.val) :
    ∃ (s : Std.Usize) (a' : Array Std.U64 25#usize), s.val = i.val + 1 ∧
      hash.keccak_f_loop0_loop4.body b { start := i, «end» := e } a =
        ok (.cont ({ start := s, «end» := e }, a')) ∧
      a'.val = a.val.set i.val (b.val[i.val]! ^^^
        (~~~ b.val[i.val - i.val % 5 + (i.val % 5 + 1) % 5]! &&&
          b.val[i.val - i.val % 5 + (i.val % 5 + 2) % 5]!)) := by
  obtain ⟨s, hs, -⟩ := range_next_lt i e hi
  have : hash.keccak_f_loop0_loop4.body b { start := i, «end» := e } a ⦃ r => ∃ a',
      r = .cont ({ start := s, «end» := e }, a') ∧
      a'.val = a.val.set i.val (b.val[i.val]! ^^^
        (~~~ b.val[i.val - i.val % 5 + (i.val % 5 + 1) % 5]! &&&
          b.val[i.val - i.val % 5 + (i.val % 5 + 2) % 5]!)) ⦄ := by
    unfold hash.keccak_f_loop0_loop4.body
    rw [range_step i e s hi hs]
    simp only [Aeneas.Std.bind_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have e1 : i1 = b.val[i.val]! := i1_post1.trans (getElem!_pos b.val _ i1_post).symm
    have e5 : i5 = b.val[i4.val]! := i5_post1.trans (getElem!_pos b.val _ i5_post).symm
    have e10 : i10 = b.val[i9.val]! := i10_post1.trans (getElem!_pos b.val _ i10_post).symm
    have e11 : i11 = i6 &&& i10 := (UScalar.eq_equiv_bv_eq _ _).2 i11_post1
    have e12 : i12 = i1 ^^^ i11 := (UScalar.eq_equiv_bv_eq _ _).2 i12_post1
    rw [a1_post, Array.set_val_eq, e12, e11, i6_post, e1, e5, e10, i4_post, i9_post, row_post,
      i3_post, i8_post, i2_post, i7_post, x_post]
  obtain ⟨r, hr, a', rfl, ha⟩ := exists_of_spec this
  exact ⟨s, a', hs, hr, ha⟩

theorem chi_done (b : Array Std.U64 25#usize) (i e : Std.Usize) (a : Array Std.U64 25#usize)
    (hi : e.val ≤ i.val) :
    hash.keccak_f_loop0_loop4.body b { start := i, «end» := e } a = ok (.done a) := by
  unfold hash.keccak_f_loop0_loop4.body
  rw [range_stop _ _ hi]
  simp

/-! ## The tables -/

theorem rho_at : ∀ i : Fin 25, (hash.KECCAK_RHO.val[i.val]!).val = keccakRho.getD i.val 0 ∧
    keccakRho.getD i.val 0 < 64 := by
  unfold hash.KECCAK_RHO
  decide

theorem pi_body (pi : Array Std.Usize 25#usize) (i : Std.Usize) (hi : i.val < 25) :
    hash.KECCAK_PI_loop.body pi i ⦃ r => ∃ (i' v : Std.Usize) (pi' : Array Std.Usize 25#usize),
      r = .cont (pi', i') ∧ i'.val = i.val + 1 ∧ v.val = keccakPi i.val ∧
      pi'.val = pi.val.set i.val v ⦄ := by
  unfold hash.KECCAK_PI_loop.body
  simp only [hash.STATE_LANES]
  step*
  exact ⟨i9, i8, a, rfl, i9_post, by
    rw [i8_post, i7_post, i6_post, i5_post, i3_post, i4_post, i2_post, i1_post]; rfl,
    by rw [a_post, Array.set_val_eq]⟩

/-- `KECCAK_PI`: the statement's lane permutation, tabulated. -/
theorem keccak_pi_spec :
    ∃ pi, hash.KECCAK_PI = ok pi ∧ ∀ i < 25, (pi.val[i]!).val = keccakPi i := by
  obtain ⟨z, hz, -⟩ :=
    Keccak256Proofs.array_repeat 25#usize core.Usize.Insts.CoreCloneClone (fun _ ↦ rfl) 0#usize
  unfold hash.KECCAK_PI hash.KECCAK_PI_loop
  rw [hz]
  erw [Aeneas.Std.bind_ok]
  refine loop_induct _
    (fun x : Array Std.Usize 25#usize × Std.Usize ↦
      x.2.val ≤ 25 ∧ ∀ k < x.2.val, (x.1.val[k]!).val = keccakPi k)
    (fun pi : Array Std.Usize 25#usize ↦ ∀ i < 25, (pi.val[i]!).val = keccakPi i)
    (fun x ↦ 25 - x.2.val) ?_ (z, 0#usize)
    ⟨by simp, by simp⟩
  rintro ⟨pi, i⟩ ⟨hi, hinv⟩
  simp only at hi hinv ⊢
  by_cases hlt : i.val < 25
  · obtain ⟨r, hr, i', v, pi', rfl, hi', hv, hpi⟩ := exists_of_spec (pi_body pi i hlt)
    refine ⟨_, hr, ⟨by simp only [hi']; omega, fun k hk ↦ ?_⟩, by simp only [hi']; omega⟩
    simp only [hi'] at hk
    simp only [hpi]
    rw [set_getElem! _ _ _ _ (by simp; omega)]
    split_ifs with hki
    · rw [hki, hv]
    · exact hinv k (by omega)
  · refine ⟨.done pi, ?_, ?_⟩
    · unfold hash.KECCAK_PI_loop.body
      simp only [hash.STATE_LANES]
      rw [ite_eq_right (by scalar_tac)]
    · have : i.val = 25 := by omega
      simpa [this] using hinv

/-- ρ and π: `b[KECCAK_PI[i]] = a[i].rotate_left(KECCAK_RHO[i])`. -/
theorem rhopi_body (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i) (a : Array Std.U64 25#usize)
    (i e : Std.Usize) (b : Array Std.U64 25#usize) (he : e.val = 25) (hi : i.val < e.val) :
    ∃ (s : Std.Usize) (b' : Array Std.U64 25#usize), s.val = i.val + 1 ∧
      hash.keccak_f_loop0_loop3.body a { start := i, «end» := e } b =
        ok (.cont ({ start := s, «end» := e }, b')) ∧
      b'.val = b.val.set (keccakPi i.val) (rotl a.val[i.val]! (keccakRho.getD i.val 0)) := by
  obtain ⟨s, hs, -⟩ := range_next_lt i e hi
  have : hash.keccak_f_loop0_loop3.body a { start := i, «end» := e } b ⦃ r => ∃ b',
      r = .cont ({ start := s, «end» := e }, b') ∧
      b'.val = b.val.set (keccakPi i.val) (rotl a.val[i.val]! (keccakRho.getD i.val 0)) ⦄ := by
    unfold hash.keccak_f_loop0_loop3.body
    rw [range_step i e s hi hs]
    simp only [Aeneas.Std.bind_ok, hpi]
    have hrho := rho_at ⟨i.val, by omega⟩
    have hpii := hpiv i.val (by omega)
    have hlt : keccakPi i.val < 25 := by unfold keccakPi; omega
    step*
    · rw [i2_post1, ← getElem!_pos hash.KECCAK_RHO.val _ i2_post, hrho.1]
      exact hrho.2
    · rw [i4_post1, ← getElem!_pos pi.val _ i4_post, hpii]
      simpa using hlt
    · refine ⟨_, rfl, ?_⟩
      rw [a2_post, Array.set_val_eq, i3_post, i1_post1, ← getElem!_pos a.val _ i1_post, i4_post1,
        ← getElem!_pos pi.val _ i4_post, hpii, i2_post1,
        ← getElem!_pos hash.KECCAK_RHO.val _ i2_post, hrho.1]
  obtain ⟨r, hr, b', rfl, hb⟩ := exists_of_spec this
  exact ⟨s, b', hs, hr, hb⟩

theorem rhopi_done (a : Array Std.U64 25#usize) (i e : Std.Usize) (b : Array Std.U64 25#usize)
    (hi : e.val ≤ i.val) :
    hash.keccak_f_loop0_loop3.body a { start := i, «end» := e } b = ok (.done b) := by
  unfold hash.keccak_f_loop0_loop3.body
  rw [range_stop _ _ hi]
  simp

/-! ## The loops of a round -/

/-- The column parities. -/
theorem c_loop (a : Array Std.U64 25#usize) (c0 : Array Std.U64 5#usize) :
    ∃ c, hash.keccak_f_loop0_loop0 { start := 0#usize, «end» := 5#usize } a c0 = ok c ∧
      ∀ k < 5, c.val[k]! = a.val[k]! ^^^ a.val[k + 5]! ^^^ a.val[k + 10]! ^^^ a.val[k + 15]! ^^^
        a.val[k + 20]! := by
  unfold hash.keccak_f_loop0_loop0
  obtain ⟨c, hc, h⟩ := fill_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 5#usize ↦
      hash.keccak_f_loop0_loop0.body a x.1 x.2) 5#usize 5 rfl (by simp)
    (fun k ↦ a.val[k]! ^^^ a.val[k + 5]! ^^^ a.val[k + 10]! ^^^ a.val[k + 15]! ^^^ a.val[k + 20]!)
    c0 (fun i acc hi ↦ c_done a i _ acc hi) (fun i acc hi _ ↦ c_body a i 5#usize acc rfl hi)
  exact ⟨c, hc, h.1⟩

/-- θ's `d`. -/
theorem d_loop (c d0 : Array Std.U64 5#usize) :
    ∃ d, hash.keccak_f_loop0_loop1 { start := 0#usize, «end» := 5#usize } c d0 = ok d ∧
      ∀ k < 5, d.val[k]! = c.val[(k + 4) % 5]! ^^^ rotl c.val[(k + 1) % 5]! 1 := by
  unfold hash.keccak_f_loop0_loop1
  obtain ⟨d, hd, h⟩ := fill_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 5#usize ↦
      hash.keccak_f_loop0_loop1.body c x.1 x.2) 5#usize 5 rfl (by simp)
    (fun k ↦ c.val[(k + 4) % 5]! ^^^ rotl c.val[(k + 1) % 5]! 1)
    d0 (fun i acc hi ↦ d_done c i _ acc hi) (fun i acc hi _ ↦ d_body c i 5#usize acc rfl hi)
  exact ⟨d, hd, h.1⟩

/-- θ. -/
theorem theta_loop (a : Array Std.U64 25#usize) (d : Array Std.U64 5#usize) :
    ∃ a', hash.keccak_f_loop0_loop2 { start := 0#usize, «end» := 25#usize } a d = ok a' ∧
      ∀ k < 25, a'.val[k]! = a.val[k]! ^^^ d.val[k % 5]! := by
  unfold hash.keccak_f_loop0_loop2
  obtain ⟨a', ha', h⟩ := fill_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize ↦
      hash.keccak_f_loop0_loop2.body d x.1 x.2) 25#usize 25 rfl (by simp)
    (fun k ↦ a.val[k]! ^^^ d.val[k % 5]!)
    a (fun i acc hi ↦ theta_done d i _ acc hi) (fun i acc hi hacc ↦ by
      obtain ⟨s, a', hs, hb, hv⟩ := theta_body d i 25#usize acc rfl hi
      exact ⟨s, a', hs, hb, by rw [hv, hacc]⟩)
  exact ⟨a', ha', h.1⟩

/-- χ. -/
theorem chi_loop (a0 b : Array Std.U64 25#usize) :
    ∃ a, hash.keccak_f_loop0_loop4 { start := 0#usize, «end» := 25#usize } a0 b = ok a ∧
      ∀ k < 25, a.val[k]! = b.val[k]! ^^^
        (~~~ b.val[k - k % 5 + (k % 5 + 1) % 5]! &&& b.val[k - k % 5 + (k % 5 + 2) % 5]!) := by
  unfold hash.keccak_f_loop0_loop4
  obtain ⟨a, ha, h⟩ := fill_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize ↦
      hash.keccak_f_loop0_loop4.body b x.1 x.2) 25#usize 25 rfl (by simp)
    (fun k ↦ b.val[k]! ^^^
      (~~~ b.val[k - k % 5 + (k % 5 + 1) % 5]! &&& b.val[k - k % 5 + (k % 5 + 2) % 5]!))
    a0 (fun i acc hi ↦ chi_done b i _ acc hi) (fun i acc hi _ ↦ chi_body b i 25#usize acc rfl hi)
  exact ⟨a, ha, h.1⟩

/-- Writing a lane of a Rust state writes that lane of the state it stands for. -/
theorem toState_set (b b' : Array Std.U64 25#usize) (p : ℕ) (v : Std.U64)
    (h : b'.val = b.val.set p v) : toState b' = (toState b).setIfInBounds p (lane64 v) := by
  apply Vector.ext
  intro i hi
  simp only [toState, Vector.getElem_ofFn, Vector.getElem_setIfInBounds, h]
  by_cases hp : p < b.val.length
  · rw [set_getElem! _ _ _ _ hp]
    split_ifs <;> first | rfl | omega
  · rw [List.set_eq_of_length_le (by omega)]
    have : b.val.length = 25 := by simp
    rw [ite_eq_right (by omega)]

/-- ρ and π, as the statement folds them. -/
theorem rhopi_loop (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i) (a b0 : Array Std.U64 25#usize)
    (hb0 : toState b0 = Vector.replicate 25 0) :
    ∃ b, hash.keccak_f_loop0_loop3 { start := 0#usize, «end» := 25#usize } a b0 = ok b ∧
      toState b = (List.range 25).foldl
        (fun b j ↦ b.setIfInBounds (keccakPi j)
          (Keccak.rot (Keccak.lane (toState a) j) (keccakRho.getD j 0)))
        (Vector.replicate 25 0) := by
  unfold hash.keccak_f_loop0_loop3
  refine range_loop
    (fun x : core.ops.range.Range Std.Usize × Array Std.U64 25#usize ↦
      hash.keccak_f_loop0_loop3.body a x.1 x.2) 25#usize
    (fun i acc ↦ toState acc = (List.range i).foldl
      (fun b j ↦ b.setIfInBounds (keccakPi j)
        (Keccak.rot (Keccak.lane (toState a) j) (keccakRho.getD j 0)))
      (Vector.replicate 25 0))
    (fun i acc hi ↦ rhopi_done a i _ acc hi) ?_ 0#usize b0 (by simp) (by simpa using hb0)
  intro i acc hi hinv
  have hi25 : i.val < 25 := hi
  obtain ⟨s, b', hs, hb, hv⟩ := rhopi_body pi hpi hpiv a i 25#usize acc rfl hi
  refine ⟨s, b', hs, hb, ?_⟩
  rw [hs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv,
    toState_set acc b' _ _ hv, lane64_rotl _ _ (rho_at ⟨i.val, hi25⟩).2,
    Keccak256Proofs.Sponge.lane_toState a _ hi25]

/-! ## A round -/

theorem lane64_not (x : Std.U64) : lane64 (~~~ x) = ~~~ lane64 x := rfl

theorem lane64_and (x y : Std.U64) : lane64 (x &&& y) = lane64 x &&& lane64 y := rfl

/-- A Rust state whose lanes are `f` stands for the state of lanes `f`. -/
theorem toState_of_lanes (a : Array Std.U64 25#usize) (f : Fin 25 → UInt64)
    (h : ∀ i : Fin 25, lane64 a.val[i.val]! = f i) : toState a = Vector.ofFn f :=
  congrArg Vector.ofFn (funext h)

/-- The statement's column parity, at a column. -/
theorem parity_at (A : KeccakState) (x : ℕ) (hx : x < 5) :
    (Vector.ofFn fun x : Fin 5 ↦ Keccak.lane A x ^^^ Keccak.lane A (x + 5) ^^^
      Keccak.lane A (x + 10) ^^^ Keccak.lane A (x + 15) ^^^ Keccak.lane A (x + 20)).toArray.getD x 0 =
      Keccak.lane A x ^^^ Keccak.lane A (x + 5) ^^^ Keccak.lane A (x + 10) ^^^
        Keccak.lane A (x + 15) ^^^ Keccak.lane A (x + 20) := by
  simp [hx]

/-- **One round of the Rust is one round of the statement's**, from what its loops compute. -/
theorem round_eq (a a1 b1 a2 a3 : Array Std.U64 25#usize) (c d : Array Std.U64 5#usize)
    (rc : Std.U64)
    (hc : ∀ k < 5, c.val[k]! = a.val[k]! ^^^ a.val[k + 5]! ^^^ a.val[k + 10]! ^^^ a.val[k + 15]! ^^^
      a.val[k + 20]!)
    (hd : ∀ k < 5, d.val[k]! = c.val[(k + 4) % 5]! ^^^ rotl c.val[(k + 1) % 5]! 1)
    (ha1 : ∀ k < 25, a1.val[k]! = a.val[k]! ^^^ d.val[k % 5]!)
    (hb1 : toState b1 = (List.range 25).foldl
      (fun b j ↦ b.setIfInBounds (keccakPi j)
        (Keccak.rot (Keccak.lane (toState a1) j) (keccakRho.getD j 0)))
      (Vector.replicate 25 0))
    (ha2 : ∀ k < 25, a2.val[k]! = b1.val[k]! ^^^
      (~~~ b1.val[k - k % 5 + (k % 5 + 1) % 5]! &&& b1.val[k - k % 5 + (k % 5 + 2) % 5]!))
    (ha3 : a3.val = a2.val.set 0 (a2.val[0]! ^^^ rc)) :
    toState a3 = Keccak.round (toState a) (lane64 rc) := by
  have hlane := Keccak256Proofs.Sponge.lane_toState
  have hcl : ∀ k < 5, lane64 c.val[k]! = Keccak.lane (toState a) k ^^^
      Keccak.lane (toState a) (k + 5) ^^^ Keccak.lane (toState a) (k + 10) ^^^
      Keccak.lane (toState a) (k + 15) ^^^ Keccak.lane (toState a) (k + 20) := by
    intro k hk
    rw [hc k hk, hlane a _ (by omega), hlane a _ (by omega), hlane a _ (by omega),
      hlane a _ (by omega), hlane a _ (by omega)]
    rfl
  have hθ : toState a1 = Vector.ofFn fun i : Fin 25 ↦
      Keccak.lane (toState a) i ^^^
        ((Vector.ofFn fun x : Fin 5 ↦ Keccak.lane (toState a) x ^^^ Keccak.lane (toState a) (x + 5) ^^^
          Keccak.lane (toState a) (x + 10) ^^^ Keccak.lane (toState a) (x + 15) ^^^
          Keccak.lane (toState a) (x + 20)).toArray.getD ((i.val + 4) % 5) 0) ^^^
        Keccak.rot ((Vector.ofFn fun x : Fin 5 ↦ Keccak.lane (toState a) x ^^^
          Keccak.lane (toState a) (x + 5) ^^^ Keccak.lane (toState a) (x + 10) ^^^
          Keccak.lane (toState a) (x + 15) ^^^
          Keccak.lane (toState a) (x + 20)).toArray.getD ((i.val + 1) % 5) 0) 1 := by
    refine toState_of_lanes a1 _ fun i ↦ ?_
    have h5 : i.val % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [parity_at _ _ (Nat.mod_lt _ (by decide)), parity_at _ _ (Nat.mod_lt _ (by decide)),
      ha1 i.val i.isLt, hd _ h5, show (i.val % 5 + 4) % 5 = (i.val + 4) % 5 by omega,
      show (i.val % 5 + 1) % 5 = (i.val + 1) % 5 by omega, ← hcl _ (Nat.mod_lt _ (by decide)),
      ← hcl _ (Nat.mod_lt _ (by decide)), hlane a _ i.isLt, ← lane64_rotl _ _ (by decide),
      UInt64.xor_assoc]
    rfl
  have hlin : toState b1 = Keccak.linear (toState a) := by
    rw [hb1, hθ]
    rfl
  have hχ : toState a2 = Vector.ofFn fun i : Fin 25 ↦
      Keccak.lane (toState b1) i ^^^
        (~~~ Keccak.lane (toState b1) (i.val - i.val % 5 + (i.val + 1) % 5) &&&
          Keccak.lane (toState b1) (i.val - i.val % 5 + (i.val + 2) % 5)) := by
    refine toState_of_lanes a2 _ fun i ↦ ?_
    have hi := i.isLt
    rw [ha2 i.val hi, show (i.val % 5 + 1) % 5 = (i.val + 1) % 5 by omega,
      show (i.val % 5 + 2) % 5 = (i.val + 2) % 5 by omega, hlane b1 _ hi,
      hlane b1 _ (by omega), hlane b1 _ (by omega)]
    rfl
  have hι : toState a3 = (toState a2).setIfInBounds 0 (Keccak.lane (toState a2) 0 ^^^ lane64 rc) := by
    rw [toState_set a2 a3 _ _ ha3, hlane a2 0 (by decide)]
    rfl
  rw [hι, hχ, hlin]
  rfl

/-! ## The rounds -/

/-- An array's iterator gives its next element. -/
theorem into_iter_next_cons {T : Type} {N : Std.Usize} (s : Slice T) (x : T) (xs : List T)
    (hs : s.val = x :: xs) :
    ∃ s' : Slice T, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) s =
      ok (some x, s') ∧ s'.val = xs := by
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro h
    have : (Slice.len s).val = 0 := by rw [h]; rfl
    simp [hs] at this
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hne, hs]
  exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

/-- An array's iterator, once every element is taken, gives none. -/
theorem into_iter_next_nil {T : Type} {N : Std.Usize} (s : Slice T) (hs : s.val = []) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) s =
      ok (none, s) := by
  have h0 : Slice.len s = 0#usize := by
    rw [UScalar.eq_equiv]
    simp [hs]
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rust_primitives.sequence.seq_len, h0]
  rfl

theorem rc_lanes : hash.KECCAK_RC.val.map lane64 = keccakRC := by
  unfold hash.KECCAK_RC
  decide

/-- One turn of the loop over the round constants: a round. -/
theorem round_body (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i)
    (iter iter' : core.array.iter.IntoIter Std.U64 24#usize) (rc : Std.U64)
    (hnext : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter =
      ok (some rc, iter')) (a : Array Std.U64 25#usize) :
    ∃ a', hash.keccak_f_loop0.body iter a = ok (.cont (iter', a')) ∧
      toState a' = Keccak.round (toState a) (lane64 rc) := by
  obtain ⟨c0, hc0, -⟩ :=
    Keccak256Proofs.array_repeat 5#usize core.U64.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u64
  obtain ⟨c, hc, hcv⟩ := c_loop a c0
  obtain ⟨d, hd, hdv⟩ := d_loop c c0
  obtain ⟨a1, ha1, ha1v⟩ := theta_loop a d
  obtain ⟨b0, hb0, hb0v⟩ :=
    Keccak256Proofs.array_repeat 25#usize core.U64.Insts.CoreCloneClone (fun _ ↦ rfl) 0#u64
  have hz : toState b0 = Vector.replicate 25 0 := by
    apply Vector.ext
    intro i hi
    have hb0v' : b0.val = List.replicate 25 0#u64 := hb0v
    simp only [toState, Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [hb0v', List.getElem!_replicate _ hi]
    rfl
  obtain ⟨b1, hb1, hb1v⟩ := rhopi_loop pi hpi hpiv a1 b0 hz
  obtain ⟨a2, ha2, ha2v⟩ := chi_loop a1 b1
  have hidx := Keccak256Proofs.Hasher.array_index_usize a2 0#usize (by decide)
  obtain ⟨a3, ha3, ha3v⟩ := Keccak256Proofs.Hasher.array_update a2 0#usize
    (a2.val[(0#usize).val]! ^^^ rc) (by decide)
  refine ⟨a3, ?_, round_eq a a1 b1 a2 a3 c d rc hcv hdv ha1v hb1v ha2v ha3v⟩
  unfold hash.keccak_f_loop0.body
  rw [hnext]
  erw [Aeneas.Std.bind_ok]
  simp only [hash.STATE_LANES]
  refine (Keccak256Proofs.bind_of_eq hc0 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hc _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hd _).trans ?_
  refine (Keccak256Proofs.bind_of_eq ha1 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hb0 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hb1 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq ha2 _).trans ?_
  refine (Keccak256Proofs.bind_of_eq hidx _).trans ?_
  refine (Keccak256Proofs.bind_of_eq (v := a2.val[(0#usize).val]! ^^^ rc) rfl _).trans ?_
  exact (Keccak256Proofs.bind_of_eq ha3 _).trans rfl

theorem round_done (iter : core.array.iter.IntoIter Std.U64 24#usize)
    (hnext : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter =
      ok (none, iter)) (a : Array Std.U64 25#usize) :
    hash.keccak_f_loop0.body iter a = ok (.done a) := by
  unfold hash.keccak_f_loop0.body
  rw [hnext]
  erw [Aeneas.Std.bind_ok]
  rfl

/-- The loop over the round constants still to come: a round for each. -/
theorem rounds (pi : Array Std.Usize 25#usize) (hpi : hash.KECCAK_PI = ok pi)
    (hpiv : ∀ i < 25, (pi.val[i]!).val = keccakPi i) :
    ∀ (l : List Std.U64) (iter : core.array.iter.IntoIter Std.U64 24#usize)
      (a : Array Std.U64 25#usize), iter.val = l →
      ∃ a', hash.keccak_f_loop0 iter a = ok a' ∧
        toState a' = (l.map lane64).foldl Keccak.round (toState a) := by
  intro l
  induction l with
  | nil =>
    intro iter a hl
    refine ⟨a, ?_, rfl⟩
    exact Keccak256Proofs.Permutation.loop_done _ (iter, a) a
      (round_done iter (into_iter_next_nil iter hl) a)
  | cons rc l ih =>
    intro iter a hl
    obtain ⟨iter', hnext, hl'⟩ := into_iter_next_cons (N := 24#usize) iter rc l hl
    obtain ⟨a1, hbody, ha1⟩ := round_body pi hpi hpiv iter iter' rc hnext a
    obtain ⟨a', ha', hv⟩ := ih iter' a1 hl'
    refine ⟨a', ?_, by rw [hv, ha1, List.map_cons, List.foldl_cons]⟩
    exact (Keccak256Proofs.Permutation.loop_cont _ (iter, a) (iter', a1) hbody).trans ha'

end Permutation

open Permutation in
/-- **The verifier's `keccak_f` is Keccak-f[1600]**, the statement's. -/
theorem keccak_f_spec (a : Array Std.U64 25#usize) :
    ∃ a', verifier.hash.keccak_f a = ok a' ∧ toState a' = keccakF1600 (toState a) := by
  obtain ⟨pi, hpi, hpiv⟩ := keccak_pi_spec
  obtain ⟨a', ha', hv⟩ := rounds pi hpi hpiv verifier.hash.KECCAK_RC.val
    verifier.hash.KECCAK_RC.to_slice a (by simp)
  refine ⟨a', ?_, by rw [hv, rc_lanes, keccakF1600]⟩
  unfold verifier.hash.keccak_f
  simp only [core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    rust_primitives.sequence.seq_from_array]
  erw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
  exact ha'

end VerifierProofs.Hash
