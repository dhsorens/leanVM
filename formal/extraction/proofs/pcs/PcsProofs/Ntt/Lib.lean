import PcsProofs.Field

/-!
# The library models the NTT goes through

A `while` loop by a measure (`loop_measure`), the ranges of a slice read and borrowed
(`s[b..e]`, `s[..e]`, `s[b..]`, `split_at_mut`) as `take`, `drop` and `++`, and the shifts and
logarithms of a `usize`, each as the equation its callers step through.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters

namespace PcsProofs.Ntt

/-! ## Stepping -/

/-- `rsteps [h₁, …, hₙ]`: on a goal `(do let x₁ ← m₁; …; let xₙ ← mₙ; k) = r`, with
`hᵢ : mᵢ = ok vᵢ`, leaves `k = r` at the values `vᵢ`. -/
syntax "rsteps" "[" term,* "]" : tactic

macro_rules
  | `(tactic| rsteps []) => `(tactic| skip)
  | `(tactic| rsteps [$h]) => `(tactic| refine (Keccak256Proofs.bind_of_eq $h _).trans ?_)
  | `(tactic| rsteps [$h, $hs,*]) =>
    `(tactic| (refine (Keccak256Proofs.bind_of_eq $h _).trans ?_; rsteps [$hs,*]))

/-- `Vec::with_capacity`: the empty vector. -/
theorem with_capacity_eq (T : Type) (n : Std.Usize) :
    alloc.vec.Vec.with_capacity T n = ok (Slice.new T) :=
  VerifierProofs.Whir.with_capacity_ok T n

/-! ## Loops -/

/-- A loop whose body, from a state satisfying `inv`, either returns a result satisfying `post`
or steps to a state satisfying `inv` with a smaller measure. -/
theorem loop_measure {α β : Type} (body : α → RustM (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop) (μ : α → ℕ)
    (h : ∀ a, inv a → (∃ r, body a = ok (.done r) ∧ post r) ∨
      ∃ a', body a = ok (.cont a') ∧ inv a' ∧ μ a' < μ a) :
    ∀ a, inv a → ∃ r, loop body a = ok r ∧ post r := by
  suffices gen : ∀ n a, μ a < n → inv a → ∃ r, loop body a = ok r ∧ post r from
    fun a ha ↦ gen (μ a + 1) a (Nat.lt_succ_self _) ha
  intro n
  induction n with
  | zero => intro a hn; omega
  | succ n ih =>
    intro a hn ha
    rcases h a ha with ⟨r, hbody, hr⟩ | ⟨a', hbody, ha', hlt⟩
    · exact ⟨r, by rw [loop.eq_def, hbody, Aeneas.Std.bind_ok], hr⟩
    · rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
      exact ih a' (by omega) ha'

/-! ## Ranges of a slice -/

/-- `&s[b..e]`. -/
theorem slice_range {T : Type} (s : Slice T) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ s.length) :
    ∃ r : Slice T, core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { start := b, «end» := e } = ok r ∧ r.val = (s.val.drop b.val).take (e.val - b.val) := by
  have he' : e.val ≤ s.val.length := he
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]
  simp only [Aeneas.Std.bind_ok, UScalar.le_equiv, Slice.len_val, Slice.length, h, he', ↓reduceIte,
    and_self]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-- `&s[..e]`. -/
theorem slice_range_to {T : Type} (s : Slice T) (e : Std.Usize) (he : e.val ≤ s.length) :
    ∃ r : Slice T, core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { «end» := e } = ok r ∧ r.val = s.val.take e.val := by
  have he' : e.val ≤ s.val.length := he
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]
  simp only [Aeneas.Std.bind_ok, UScalar.le_equiv, Slice.len_val, Slice.length, he', ↓reduceIte,
    show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_le, and_self]
  exact ⟨_, rfl, by simp [List.slice]⟩

theorem setSlice!_eq {T : Type} (l t : List T) (b e : ℕ) (hb : b ≤ e) (he : e ≤ l.length)
    (ht : t.length = e - b) : l.setSlice! b t = l.take b ++ t ++ l.drop e := by
  simp only [List.setSlice!]
  rw [show min t.length (l.length - b) = t.length by omega, List.take_length,
    show b + t.length = e by omega]

/-- `&mut s[b..e]`, and the slice with a run of that length written back. -/
theorem slice_range_mut {T : Type} (s : Slice T) (b e : Std.Usize) (h : b.val ≤ e.val)
    (he : e.val ≤ s.length) :
    ∃ (r : Slice T) (back : Slice T → Slice T), core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { start := b, «end» := e } = ok (r, back) ∧
      r.val = (s.val.drop b.val).take (e.val - b.val) ∧
      (∀ t : Slice T, (back t).length = s.length) ∧
      ∀ t : Slice T, t.length = e.val - b.val →
        (back t).val = s.val.take b.val ++ t.val ++ s.val.drop e.val := by
  have he' : e.val ≤ s.val.length := he
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut, Slice.subslice]
  simp only [Slice.length, h, he', and_self, ↓reduceIte, Aeneas.Std.bind_ok]
  refine ⟨_, _, rfl, by simp [List.slice], fun t ↦ by simp, fun t ht ↦ ?_⟩
  rw [Keccak256Proofs.slice_from_val]
  exact setSlice!_eq _ _ _ _ h he' ht

/-- `&mut s[..e]`. -/
theorem slice_range_to_mut {T : Type} (s : Slice T) (e : Std.Usize) (he : e.val ≤ s.length) :
    ∃ (r : Slice T) (back : Slice T → Slice T), core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { «end» := e } = ok (r, back) ∧ r.val = s.val.take e.val ∧
      ∀ t : Slice T, t.length = e.val → (back t).val = t.val ++ s.val.drop e.val := by
  obtain ⟨r, back, h, hr, -, hback⟩ := slice_range_mut s 0#usize e (Nat.zero_le _) he
  exact ⟨r, back, h, by simpa using hr, fun t ht ↦ by simpa using hback t (by simpa using ht)⟩

/-- `&mut s[b..]`. -/
theorem slice_range_from_mut {T : Type} (s : Slice T) (b : Std.Usize) (hb : b.val ≤ s.length) :
    ∃ (r : Slice T) (back : Slice T → Slice T), core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
        { start := b } = ok (r, back) ∧ r.val = s.val.drop b.val ∧
      ∀ t : Slice T, t.length = s.length - b.val → (back t).val = s.val.take b.val ++ t.val := by
  have hb' : b.val ≤ s.val.length := hb
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice_mut, Slice.subslice]
  simp only [Aeneas.Std.bind_ok, Slice.len_val, Slice.length, hb', le_refl, and_self, ↓reduceIte]
  refine ⟨_, _, rfl, by simp [List.slice], fun t ht ↦ ?_⟩
  rw [Keccak256Proofs.slice_from_val]
  simpa using setSlice!_eq s.val t.val b.val s.val.length hb' (Nat.le_refl _) ht

/-- `s.split_at_mut(n)`, and the slice with two halves of those lengths written back. -/
theorem split_at_mut {T : Type} (s : Slice T) (n : Std.Usize) (hn : n.val ≤ s.length) :
    ∃ (top bot : Slice T) (back : Slice T × Slice T → Slice T),
      core.slice.Slice.split_at_mut s n = ok ((top, bot), back) ∧
      top.val = s.val.take n.val ∧ bot.val = s.val.drop n.val ∧
      ∀ t b : Slice T, t.length = n.val → b.length = s.length - n.val →
        (back (t, b)).val = t.val ++ b.val := by
  have hn' : n ≤ s.length := by scalar_tac
  simp only [core.slice.Slice.split_at_mut, rust_primitives.slice.slice_split_at_mut,
    Aeneas.Std.core.slice.Slice.split_at_mut, hn', ↓reduceDIte]
  refine ⟨_, _, _, rfl, by simp, by simp, fun t b ht hb ↦ ?_⟩
  have hn'' : n.val ≤ s.val.length := hn
  have h1 : t.length = min n.val s.val.length ∧ b.length = s.val.length - n.val := by
    refine ⟨by omega, hb⟩
  simp [Slice.length] at h1 ⊢
  simp [h1]

/-- `d.copy_from_slice(s)` on slices of one length gives the source, for a `Copy` whose clone
returns its argument. -/
theorem copy_from_slice {T : Type} (inst : core.marker.Copy T)
    (hc : ∀ x, inst.cloneCloneInst.clone x = ok x) (d s : Slice T) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice inst d s = ok s := by
  have hm : List.mapM inst.cloneCloneInst.clone s.val = ok s.val :=
    Keccak256Proofs.mapM_ok_id _ hc _
  simp only [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice, h,
    ite_true]
  split
  · rename_i cloned heq
    rw [hm, RustM.match.ok] at heq
    cases heq
    exact congrArg ok (Slice.ext _ _ (Slice.from_val _ _))
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq
  · rename_i heq; rw [hm, RustM.match.ok] at heq; cases heq

/-- `s[i] = x` within the slice. -/
theorem slice_update {T : Type} (s : Slice T) (i : Std.Usize) (x : T) (h : i.val < s.length) :
    ∃ s' : Slice T, Slice.update s i x = ok s' ∧ s'.val = s.val.set i.val x := by
  have h' : i.val < s.val.length := h
  simp only [Slice.update, List.getElem?_eq_getElem h']
  exact ⟨_, rfl, by simp⟩

/-! ## A list of words read by index -/

/-- Entry `k` of the table a Rust list of `F64` stands for, zero past its end. -/
def kAt (l : List F64) (k : ℕ) : K := (tableK l).getD k 0

theorem kAt_def (l : List F64) (k : ℕ) : kAt l k = ((l[k]?).map toK).getD 0 := by
  simp [kAt, tableK, ks, Array.getD]
  by_cases h : k < l.length <;> simp [h]

theorem kAt_of_some {l : List F64} {k : ℕ} {x : F64} (h : l[k]? = some x) : kAt l k = toK x := by
  rw [kAt_def, h]; rfl

theorem kAt_eq (l : List F64) (k : ℕ) (h : k < l.length) : kAt l k = toK l[k]! := by
  rw [kAt_def]; simp [h]

theorem kAt_ge (l : List F64) (k : ℕ) (h : l.length ≤ k) : kAt l k = 0 := by
  rw [kAt_def, List.getElem?_eq_none h]; rfl

theorem kAt_of_ks {l : List F64} {L : List K} (h : ks l = L) (k : ℕ) : kAt l k = L.getD k 0 := by
  rw [← h, kAt_def]
  simp [ks, List.getD]

theorem kAt_append (a b : List F64) (k : ℕ) :
    kAt (a ++ b) k = if k < a.length then kAt a k else kAt b (k - a.length) := by
  simp only [kAt_def]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

theorem kAt_take (l : List F64) (n k : ℕ) :
    kAt (l.take n) k = if k < n then kAt l k else 0 := by
  simp only [kAt_def, List.getElem?_take]
  split_ifs <;> rfl

theorem kAt_drop (l : List F64) (n k : ℕ) : kAt (l.drop n) k = kAt l (n + k) := by
  simp only [kAt_def, List.getElem?_drop]

theorem kAt_set (l : List F64) (i k : ℕ) (x : F64) :
    kAt (l.set i x) k = if k = i ∧ i < l.length then toK x else kAt l k := by
  simp only [kAt_def, List.getElem?_set]
  by_cases h : i = k
  · subst h
    by_cases h' : i < l.length <;> simp [h']
  · simp [h, Ne.symm h]

/-! ## Scalars -/

/-- `x << s` with no bit lost. -/
theorem usize_shl (x s : Std.Usize) (h : x.val * 2 ^ s.val ≤ Usize.max)
    (hs : s.val < System.Platform.numBits) :
    ∃ z : Std.Usize, x <<< s = ok z ∧ z.val = x.val * 2 ^ s.val := by
  have hs' : s.val < UScalarTy.Usize.numBits := hs
  have : x <<< s ⦃ z => z.val = x.val * 2 ^ s.val ⦄ := by
    step*
    rw [z_post, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  exact WP.spec_imp_exists this

/-- `x >> s`. -/
theorem usize_shr (x s : Std.Usize) (hs : s.val < System.Platform.numBits) :
    ∃ z : Std.Usize, x >>> s = ok z ∧ z.val = x.val / 2 ^ s.val := by
  have hs' : s.val < UScalarTy.Usize.numBits := hs
  have : x >>> s ⦃ z => z.val = x.val / 2 ^ s.val ⦄ := by
    step*
  exact WP.spec_imp_exists this

/-- `x >> s`, the shift a `u32`. -/
theorem usize_shr_u32 (x : Std.Usize) (s : Std.U32) (hs : s.val < System.Platform.numBits) :
    ∃ z : Std.Usize, x >>> s = ok z ∧ z.val = x.val / 2 ^ s.val := by
  have hs' : s.val < UScalarTy.Usize.numBits := hs
  have : x >>> s ⦃ z => z.val = x.val / 2 ^ s.val ⦄ := by
    step*
  exact WP.spec_imp_exists this

/-- `min` on `usize`. -/
theorem usize_min (a b : Std.Usize) :
    ∃ z : Std.Usize, core.cmp.Ord.min core.Usize.Insts.CoreCmpOrd a b = ok z ∧ z.val = min a.val b.val := by
  simp only [core.cmp.Ord.min, core.cmp.min, core.Usize.Insts.CoreCmpOrd, core.mkUOrd, Aeneas.Std.bind_ok]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · rw [Nat.compare_eq_lt.2 h]; exact ⟨a, rfl, by omega⟩
  · rw [Nat.compare_eq_eq.2 h]; exact ⟨a, rfl, by omega⟩
  · rw [Nat.compare_eq_gt.2 h]; exact ⟨b, rfl, by omega⟩

/-- `min` on `u32`. -/
theorem u32_min (a b : Std.U32) :
    ∃ z : Std.U32, core.cmp.Ord.min core.U32.Insts.CoreCmpOrd a b = ok z ∧ z.val = min a.val b.val := by
  simp only [core.cmp.Ord.min, core.cmp.min, core.U32.Insts.CoreCmpOrd, core.mkUOrd, Aeneas.Std.bind_ok]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · rw [Nat.compare_eq_lt.2 h]; exact ⟨a, rfl, by omega⟩
  · rw [Nat.compare_eq_eq.2 h]; exact ⟨a, rfl, by omega⟩
  · rw [Nat.compare_eq_gt.2 h]; exact ⟨b, rfl, by omega⟩

/-- A power of two a `usize` holds has its exponent below the width. -/
theorem pow_lt_bits (x : Std.Usize) (k : ℕ) (h : 2 ^ k ≤ x.val) : k < System.Platform.numBits := by
  have hlt : x.val < 2 ^ System.Platform.numBits := x.hBounds
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h hlt)

theorem bits_le : System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem find_range (k : ℕ) : ∀ n, k < n → (List.range n).find? (fun x ↦ decide (k = x)) = some k
  | 0, h => by omega
  | n + 1, h => by
    rw [List.range_succ, List.find?_append]
    by_cases hk : k < n
    · rw [find_range k n hk]; rfl
    · obtain rfl : k = n := by omega
      have : (List.range k).find? (fun x ↦ decide (k = x)) = none := by
        simp
        intro x hx; omega
      simp [this]

/-- `trailing_zeros` of `2^k`. -/
theorem trailing_zeros_pow (x : Std.Usize) (k : ℕ) (h : x.val = 2 ^ k) :
    ∃ z : Std.U32, core.num.Usize.trailing_zeros x = ok z ∧ z.val = k := by
  have hk := pow_lt_bits x k h.ge
  have := bits_le
  unfold core.num.Usize.trailing_zeros
  refine ⟨_, rfl, ?_⟩
  simp only [h, Nat.testBit_two_pow]
  rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, find_range k _ hk]
  show (BitVec.ofNat 32 k).toNat = k
  simp
  omega

/-- `ilog2` of `2^k`. -/
theorem ilog2_pow (x : Std.Usize) (k : ℕ) (h : x.val = 2 ^ k) :
    ∃ z : Std.U32, core.num.Usize.ilog2 x = ok z ∧ z.val = k := by
  have hk := pow_lt_bits x k h.ge
  have := bits_le
  have hx : x.val ≠ 0 := by rw [h]; exact (Nat.two_pow_pos k).ne'
  simp only [core.num.Usize.ilog2, rust_primitives.arithmetic.ilog2_usize, uilog2, hx, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [h, Nat.log2_two_pow]
  show (BitVec.ofNat 32 k).toNat = k
  simp
  omega

/-- A `u32` as a `usize`. -/
theorem cast_u32 (i : Std.U32) : (UScalar.cast .Usize i).val = i.val := by
  simp

/-- `is_power_of_two` of `2^k`. -/
theorem is_power_of_two_pow (x : Std.Usize) (k : ℕ) (h : x.val = 2 ^ k) :
    core.num.Usize.is_power_of_two x = ok true := by
  have hpos := Nat.two_pow_pos k
  have hx : x ≠ 0#usize := by
    intro h0; rw [h0] at h; simp at h
  obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_sub x 1#usize (by scalar_tac)
  unfold core.num.Usize.is_power_of_two
  have hne : (x != 0#usize) = true := by simpa using hx
  rw [ite_eq_left hne]
  refine (Keccak256Proofs.bind_of_eq hi _).trans
    ((Keccak256Proofs.bind_of_eq (v := x &&& i) rfl _).trans ?_)
  congr 1
  have : x &&& i = 0#usize := by
    apply UScalar.eq_of_val_eq
    show (x &&& i).val = 0
    rw [UScalar.val_and, hiv, h]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_self _)
  simp [this]

/-- `log2_strict_usize` of `2^k`. -/
theorem log2_strict_pow (x : Std.Usize) (k : ℕ) (h : x.val = 2 ^ k) :
    ∃ z : Std.Usize, stable_primitives.log2_strict_usize x = ok z ∧ z.val = k := by
  obtain ⟨t, ht, htv⟩ := trailing_zeros_pow x k h
  refine ⟨UScalar.cast .Usize t, ?_, by rw [cast_u32 t, htv]⟩
  unfold stable_primitives.log2_strict_usize
  rw [is_power_of_two_pow x k h, Aeneas.Std.bind_ok]
  simp only [↓reduceIte, ht, Aeneas.Std.bind_ok]

end PcsProofs.Ntt
