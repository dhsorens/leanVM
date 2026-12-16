import PcsProofs.Ntt.Lib

/-!
# `butterfly`: a stage's map on a pair of rows

`zip_rows` pairs two rows eight words at a time through `F64x8`, then the words past the whole
eights one by one. Both loops keep one invariant (`Done`): the first `d` words of the two rows hold
the stage's values, the others what they held.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open stable_pcs
open stable_primitives.field

namespace PcsProofs.Ntt

attribute [local instance] VerifierProofs.Field.K.commRing

/-! ## Eight words side by side -/

theorem kAt_map_range (g : ℕ → F64) (n k : ℕ) (h : k < n) :
    kAt ((List.range n).map g) k = toK (g k) := by
  rw [kAt_def]; simp [h]

theorem kAt_array {N : Std.Usize} (a : Std.Array F64 N) (k : ℕ) (h : k < N.val) :
    kAt a.val k = toK a.val[k]! :=
  kAt_eq _ _ (by rw [a.property]; exact h)

/-- `<[F64; 8]>::try_from` on a slice of eight words: the words. -/
theorem try_from_eight (s : Slice F64) (h : s.val.length = 8) :
    ∃ a : Std.Array F64 8#usize,
      core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from 8#usize
        gf2_64.F64.Insts.CoreMarkerCopy s = ok (core.result.Result.Ok a) ∧ a.val = s.val := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_from_fn_eq 8#usize
    (core.convert.TryFromArrayShared0SliceTryFromSliceError.try_from.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      8#usize gf2_64.F64.Insts.CoreMarkerCopy) s (fun i ↦ s.val[i]!) (by
      intro i hi
      obtain ⟨x, hx, hxv⟩ := VerifierProofs.Library.slice_index s i (by
        show i.val < s.val.length
        rw [h]; exact hi)
      refine (Keccak256Proofs.bind_of_eq (v := x) hx _).trans ?_
      simp [hxv])
  refine ⟨a, ?_, ?_⟩
  · unfold core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
    have hl : Slice.len s = 8#usize := by scalar_tac
    simp only [rust_primitives.slice.slice_length, Aeneas.Std.bind_ok, hl, ↓reduceIte, ha]
  · rw [hav]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h2]

/-- `F64x8::splat`: eight copies. -/
theorem x8_splat (t : F64) :
    ∃ a, lanes.portable.F64x8.splat t = ok a ∧ ∀ k, k < 8 → kAt a.val k = toK t := by
  obtain ⟨a, ha, hav⟩ := Keccak256Proofs.array_repeat 8#usize gf2_64.F64.Insts.CoreCloneClone
    (fun _ ↦ rfl) t
  refine ⟨a, ?_, fun k hk ↦ ?_⟩
  · unfold lanes.portable.F64x8.splat
    rw [ha, Aeneas.Std.bind_ok]
  · rw [hav, kAt_def, List.getElem?_replicate, ite_eq_left (show k < (8#usize : Std.Usize).val from hk)]
    rfl

/-- `F64x8`'s sum, word by word. -/
theorem x8_add (a b : lanes.portable.F64x8) :
    ∃ c, lanes.portable.F64x8.Insts.CoreOpsArithAddF64x8F64x8.add a b = ok c ∧
      ∀ k, k < 8 → kAt c.val k = kAt a.val k + kAt b.val k := by
  obtain ⟨c, hc, hcv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    lanes.portable.F64x8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF64
    (a, b) (fun i ↦ a.val[i]! ^^^ b.val[i]!) (by
      intro i hi
      simp only [lanes.portable.F64x8.xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF64.call_mut,
        Field.f64_add_eq]
      exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i hi) _).trans
        ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq b i hi) _).trans
          (Aeneas.Std.bind_ok _ _)))
  refine ⟨c, ?_, fun k hk ↦ ?_⟩
  · unfold lanes.portable.F64x8.Insts.CoreOpsArithAddF64x8F64x8.add lanes.portable.F64x8.xor
    rw [hc, Aeneas.Std.bind_ok]
  · rw [hcv, kAt_map_range _ _ _ (show k < (8#usize : Std.Usize).val from hk), kAt_array a k hk,
      kAt_array b k hk]
    rfl

/-- `F64x8`'s product, word by word. -/
theorem x8_mul (a b : lanes.portable.F64x8) :
    ∃ c, lanes.portable.F64x8.Insts.CoreOpsArithMulF64x8F64x8.mul a b = ok c ∧
      ∀ k, k < 8 → kAt c.val k = kAt a.val k * kAt b.val k := by
  obtain ⟨c, hc, hcv⟩ := Keccak256Proofs.from_fn_eq 8#usize
    lanes.portable.F64x8.product.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF64
    (a, b) (fun i ↦ ⟨VerifierProofs.Field.reduceBits
      (VerifierProofs.Field.clmulBits a.val[i]!.bv b.val[i]!.bv)⟩) (by
      intro i hi
      simp only [lanes.portable.F64x8.product.closure.Insts.CoreOpsFunctionFnMutTupleUsizeF64.call_mut,
        Field.f64_mul_eq]
      exact (Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq a i hi) _).trans
        ((Keccak256Proofs.bind_of_eq (Keccak256Proofs.array_index_eq b i hi) _).trans
          (Aeneas.Std.bind_ok _ _)))
  refine ⟨c, ?_, fun k hk ↦ ?_⟩
  · unfold lanes.portable.F64x8.Insts.CoreOpsArithMulF64x8F64x8.mul lanes.portable.F64x8.product
    rw [hc, Aeneas.Std.bind_ok]
  · rw [hcv, kAt_map_range _ _ _ (show k < (8#usize : Std.Usize).val from hk), kAt_array a k hk,
      kAt_array b k hk]
    exact Field.toK_reduce_clmul _ _

/-! ## The step -/

/-- The forward step on a pair of words. -/
theorem step_word (u v t : F64) :
    ∃ r, ntt.step gf2_64.F64.Insts.CoreMarkerCopy gf2_64.F64.Insts.CoreOpsArithAddF64F64
        gf2_64.F64.Insts.CoreOpsArithMulF64F64 u v t false = ok r ∧
      toK r.1 = toK u + toK t * toK v ∧ toK r.2 = toK u + toK t * toK v + toK v := by
  obtain ⟨t1, ht1, ht1v⟩ := Field.f64_mul_spec v t
  obtain ⟨u1, hu1, hu1v⟩ := Field.f64_add_spec u t1
  obtain ⟨t2, ht2, ht2v⟩ := Field.f64_add_spec v u1
  refine ⟨(u1, t2), ?_, ?_, ?_⟩
  · simp only [ntt.step, Bool.false_eq_true, ↓reduceIte, ntt.forward]
    rsteps [ht1, hu1, ht2]
    rfl
  · rw [hu1v, ht1v]; ring
  · rw [ht2v, hu1v, ht1v]; ring

/-- The forward step on a pair of eights, under a twiddle held eight times. -/
theorem step_eight (u v t8 : lanes.portable.F64x8) (t : F64)
    (ht8 : ∀ k, k < 8 → kAt t8.val k = toK t) :
    ∃ r, ntt.step lanes.portable.F64x8.Insts.CoreMarkerCopy
        lanes.portable.F64x8.Insts.CoreOpsArithAddF64x8F64x8
        lanes.portable.F64x8.Insts.CoreOpsArithMulF64x8F64x8 u v t8 false = ok r ∧
      ∀ k, k < 8 → kAt r.1.val k = kAt u.val k + toK t * kAt v.val k ∧
        kAt r.2.val k = kAt u.val k + toK t * kAt v.val k + kAt v.val k := by
  obtain ⟨t1, ht1, ht1v⟩ := x8_mul v t8
  obtain ⟨u1, hu1, hu1v⟩ := x8_add u t1
  obtain ⟨t2, ht2, ht2v⟩ := x8_add v u1
  refine ⟨(u1, t2), ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
  · simp only [ntt.step, Bool.false_eq_true, ↓reduceIte, ntt.forward]
    rsteps [ht1, hu1, ht2]
    rfl
  · rw [hu1v k hk, ht1v k hk, ht8 k hk]; ring
  · rw [ht2v k hk, hu1v k hk, ht1v k hk, ht8 k hk]; ring

/-! ## The two loops -/

/-- The first `d` words of the rows `top` and `bot` hold the stage's values of `u` and `v` under
the twiddle `t`, the others the words of `u` and `v`. -/
def Done (u v : List F64) (t : F64) (d : ℕ) (top bot : List F64) : Prop :=
  top.length = u.length ∧ bot.length = v.length ∧ ∀ k, k < u.length →
    kAt top k = (if k < d then kAt u k + toK t * kAt v k else kAt u k) ∧
    kAt bot k = (if k < d then kAt u k + toK t * kAt v k + kAt v k else kAt v k)

/-- Writing the stage's values of the next `m` words keeps `Done`. -/
theorem Done.write {u v : List F64} {t : F64} {d : ℕ} {top bot : List F64}
    (h : Done u v t d top bot) (hlen : u.length = v.length) (eu ev : List F64) (m : ℕ)
    (heu : eu.length = m) (hev : ev.length = m) (hd : d + m ≤ u.length)
    (hval : ∀ k, k < m → kAt eu k = kAt top (d + k) + toK t * kAt bot (d + k) ∧
      kAt ev k = kAt top (d + k) + toK t * kAt bot (d + k) + kAt bot (d + k)) :
    Done u v t (d + m) (top.take d ++ eu ++ top.drop (d + m))
      (bot.take d ++ ev ++ bot.drop (d + m)) := by
  obtain ⟨ht, hb, hk⟩ := h
  refine ⟨by simp; omega, by simp; omega, fun k hkn ↦ ?_⟩
  have hl1 : (top.take d ++ eu).length = d + m := by simp; omega
  have hl2 : (bot.take d ++ ev).length = d + m := by simp; omega
  have hl3 : (top.take d).length = d := by simp; omega
  have hl4 : (bot.take d).length = d := by simp; omega
  rw [kAt_append, kAt_append, hl1, hl3, kAt_append (bot.take d ++ ev), kAt_append (bot.take d),
    hl2, hl4, kAt_take, kAt_take, kAt_drop, kAt_drop]
  by_cases h1 : k < d
  · simp only [h1, show k < d + m by omega, ↓reduceIte]
    simpa [h1] using hk k hkn
  · by_cases h2 : k < d + m
    · obtain ⟨e1, e2⟩ := hval (k - d) (by omega)
      obtain ⟨e3, e4⟩ := hk k hkn
      simp only [h1, h2, ↓reduceIte] at e3 e4 ⊢
      rw [e1, e2, show d + (k - d) = k by omega, e3, e4]
      exact ⟨rfl, rfl⟩
    · simp only [h2, ↓reduceIte, show d + m + (k - (d + m)) = k by omega]
      simpa [h1] using hk k hkn

theorem expect_ok {T : Type} (a : T) (msg : Str) :
    core.result.Result.expect core.array.TryFromSliceError.Insts.CoreFmtDebug
      (core.result.Result.Ok a) msg = ok a := rfl

theorem from_array_eq (a : Std.Array F64 8#usize) :
    lanes.portable.F64x8.from_array a = ok a := rfl

theorem to_array_eq (a : lanes.portable.F64x8) : lanes.portable.F64x8.to_array a = ok a := rfl

theorem f64_copy (d s : Slice F64) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice gf2_64.F64.Insts.CoreMarkerCopy d s = ok s :=
  copy_from_slice _ (fun _ ↦ rfl) d s h

/-- The eights: after the loop the words below `8·(n/8)` hold the stage's values. -/
theorem zip_loop0_spec (u v : Slice F64) (t : F64) (t8 : lanes.portable.F64x8)
    (top8 bot8 : Std.Usize) (hlen : u.val.length = v.val.length)
    (ht8 : ∀ k, k < 8 → kAt t8.val k = toK t) (htop : top8.val = u.val.length / 8)
    (hbot : bot8.val = v.val.length / 8) :
    ∃ r, ntt.zip_rows_loop0 u v false top8 bot8 t8 0#usize = ok r ∧
      Done u.val v.val t (8 * (u.val.length / 8)) r.1.val r.2.val := by
  unfold ntt.zip_rows_loop0
  refine loop_measure _
    (fun (st : Slice F64 × Slice F64 × Std.Usize) ↦ st.2.2.val ≤ u.val.length / 8 ∧
      Done u.val v.val t (8 * st.2.2.val) st.1.val st.2.1.val)
    _ (fun st ↦ u.val.length / 8 - st.2.2.val) ?_ (u, v, 0#usize)
    ⟨Nat.zero_le _, rfl, rfl, fun k _ ↦ by simp⟩
  rintro ⟨top, bot, i⟩ ⟨hi, hdone⟩
  dsimp only at hi hdone
  obtain ⟨i1, hi1, hi1v⟩ := usize_min top8 bot8
  have hulen := u.property
  have htl : top.val.length = u.val.length := hdone.1
  have hbl : bot.val.length = v.val.length := hdone.2.1
  by_cases hlt : i.val < u.val.length / 8
  · right
    have hlt' : i < i1 := by scalar_tac
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_mul 8#usize i (by scalar_tac)
    have hi2' : i2.val = 8 * i.val := hi2v
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add i2 8#usize (by scalar_tac)
    have hi3' : i3.val = 8 * i.val + 8 := by scalar_tac
    obtain ⟨s, hs, hsv⟩ := slice_range top i2 i3 (by omega) (by
      show i3.val ≤ top.val.length; omega)
    obtain ⟨ua, hua, huav⟩ := try_from_eight s (by rw [hsv]; simp; omega)
    obtain ⟨s1, hs1, hs1v⟩ := slice_range bot i2 i3 (by omega) (by
      show i3.val ≤ bot.val.length; omega)
    obtain ⟨va, hva, hvav⟩ := try_from_eight s1 (by rw [hs1v]; simp; omega)
    obtain ⟨⟨eu, ev⟩, hstep, hstepv⟩ := step_eight ua va t8 t ht8
    dsimp only at hstepv
    obtain ⟨s2, back, hmut, hs2v, -, hback⟩ := slice_range_mut top i2 i3 (by omega) (by
      show i3.val ≤ top.val.length; omega)
    obtain ⟨s3, hs3, hs3v⟩ := Keccak256Proofs.array_as_slice eu
    have heul : eu.val.length = 8 := eu.property
    have hevl : ev.val.length = 8 := ev.property
    have hcopy := f64_copy s2 s3 (by
      show s2.val.length = s3.val.length
      rw [hs2v, hs3v]; simp; omega)
    obtain ⟨s5, back1, hmut1, hs5v, -, hback1⟩ := slice_range_mut bot i2 i3 (by omega) (by
      show i3.val ≤ bot.val.length; omega)
    obtain ⟨s6, hs6, hs6v⟩ := Keccak256Proofs.array_as_slice ev
    have hcopy1 := f64_copy s5 s6 (by
      show s5.val.length = s6.val.length
      rw [hs5v, hs6v]; simp; omega)
    obtain ⟨i7, hi7, hi7v⟩ := VerifierProofs.Field.usize_add i 1#usize (by scalar_tac)
    refine ⟨(back s3, back1 s6, i7), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · show ntt.zip_rows_loop0.body false top8 bot8 t8 top bot i = _
      unfold ntt.zip_rows_loop0.body
      rsteps [hi1]
      rw [ite_eq_left hlt']
      rsteps [hi2, hi3, hs, hua, expect_ok ua _, hi3, hs1, hva, expect_ok va _, from_array_eq ua,
        from_array_eq va, hstep, hi3, hmut, to_array_eq eu, hs3, hcopy, hi3, hmut1,
        to_array_eq ev, hs6, hcopy1, hi7]
      rfl
    · show Done u.val v.val t (8 * i7.val) (back s3).val (back1 s6).val
      rw [hback s3 (by show s3.val.length = _; rw [hs3v]; omega),
        hback1 s6 (by show s6.val.length = _; rw [hs6v]; omega), hs3v, hs6v, hi2', hi3',
        show 8 * i7.val = 8 * i.val + 8 by scalar_tac]
      refine hdone.write hlen eu.val ev.val 8 heul hevl (by omega) fun k hk ↦ ?_
      obtain ⟨e1, e2⟩ := hstepv k hk
      rw [e1, e2, huav, hvav, hsv, hs1v, kAt_take, kAt_drop, kAt_take, kAt_drop, hi2', hi3']
      simp only [show k < 8 * i.val + 8 - 8 * i.val by omega, ↓reduceIte, and_self]
  · left
    have hge : ¬ i < i1 := by scalar_tac
    refine ⟨(top, bot), ?_, ?_⟩
    · show ntt.zip_rows_loop0.body false top8 bot8 t8 top bot i = _
      unfold ntt.zip_rows_loop0.body
      rsteps [hi1]
      rw [ite_eq_right hge]
    · rw [show u.val.length / 8 = i.val by omega]
      exact hdone

/-- The words past the eights: after the loop every word holds the stage's value. -/
theorem zip_loop1_spec (u v top bot : Slice F64) (t : F64) (top1 bot1 : Std.Usize)
    (hlen : u.val.length = v.val.length) (htop : top1.val = 8 * (u.val.length / 8))
    (hbot : bot1.val = 8 * (v.val.length / 8))
    (h : Done u.val v.val t (8 * (u.val.length / 8)) top.val bot.val) :
    ∃ r, ntt.zip_rows_loop1 top bot t false top1 bot1 0#usize = ok r ∧
      Done u.val v.val t u.val.length r.1.val r.2.val := by
  unfold ntt.zip_rows_loop1
  refine loop_measure _
    (fun (st : Slice F64 × Slice F64 × Std.Usize) ↦ top1.val + st.2.2.val ≤ u.val.length ∧
      Done u.val v.val t (top1.val + st.2.2.val) st.1.val st.2.1.val)
    _ (fun st ↦ u.val.length - st.2.2.val) ?_ (top, bot, 0#usize)
    ⟨by rw [htop]; exact Nat.mul_div_le _ _, by rw [htop]; exact h⟩
  rintro ⟨top, bot, i⟩ ⟨hi, hdone⟩
  dsimp only at hi hdone
  have hulen := u.property
  have htl : top.val.length = u.val.length := hdone.1
  have hbl : bot.val.length = v.val.length := hdone.2.1
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_add top1 i (by scalar_tac)
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add bot1 i (by scalar_tac)
  have h13 : i3.val = i1.val := by rw [hi3v, hi1v, hbot, htop, hlen]
  by_cases hlt : top1.val + i.val < u.val.length
  · right
    have hlt' : i1 < Slice.len top := by scalar_tac
    have hlt'' : i3 < Slice.len bot := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.slice_index top i1 (by
      show i1.val < top.val.length; omega)
    obtain ⟨f1, hf1, hf1v⟩ := VerifierProofs.Library.slice_index bot i3 (by
      show i3.val < bot.val.length; omega)
    obtain ⟨⟨eu, ev⟩, hstep, heu, hev⟩ := step_word f f1 t
    dsimp only at heu hev
    obtain ⟨s, hs, hsv⟩ := slice_update top i1 eu (by show i1.val < top.val.length; omega)
    obtain ⟨s1, hs1, hs1v⟩ := slice_update bot i3 ev (by show i3.val < bot.val.length; omega)
    obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Field.usize_add i 1#usize (by scalar_tac)
    refine ⟨(s, s1, i5), ?_, ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    · show ntt.zip_rows_loop1.body t false top1 bot1 top bot i = _
      unfold ntt.zip_rows_loop1.body
      rsteps [hi1, VerifierProofs.Library.slice_len top]
      rw [ite_eq_left hlt']
      rsteps [hi3, VerifierProofs.Library.slice_len bot]
      rw [ite_eq_left hlt'']
      rsteps [hf, hf1, hstep, hs, hs1, hi5]
      rfl
    · show Done u.val v.val t (top1.val + i5.val) s.val s1.val
      rw [hsv, hs1v, h13, List.set_eq_take_append_cons_drop, List.set_eq_take_append_cons_drop,
        ite_eq_left (by omega), ite_eq_left (by omega),
        show top1.val + i5.val = i1.val + 1 by scalar_tac,
        ← List.singleton_append (x := eu), ← List.singleton_append (x := ev),
        ← List.append_assoc, ← List.append_assoc]
      refine (show Done u.val v.val t i1.val top.val bot.val by rw [hi1v]; exact hdone).write hlen
        [eu] [ev] 1 rfl rfl (by omega) fun k hk ↦ ?_
      obtain rfl : k = 0 := by omega
      have e1 : kAt top.val i1.val = toK f := kAt_of_some hfv
      have e2 : kAt bot.val i1.val = toK f1 := kAt_of_some (h13 ▸ hf1v)
      rw [Nat.add_zero, e1, e2]
      exact ⟨heu, hev⟩
  · left
    have hge : ¬ i1 < Slice.len top := by scalar_tac
    refine ⟨(top, bot), ?_, ?_⟩
    · show ntt.zip_rows_loop1.body t false top1 bot1 top bot i = _
      unfold ntt.zip_rows_loop1.body
      rsteps [hi1, VerifierProofs.Library.slice_len top]
      rw [ite_eq_right hge]
    · rw [show u.val.length = top1.val + i.val by omega]
      exact hdone

theorem getD_ks (l : List F64) (k : ℕ) : (ks l).getD k 0 = kAt l k := (kAt_of_ks rfl k).symm

/-- A list of words is the list of what its entries stand for. -/
theorem ks_eq_of_kAt (l : List F64) (L : List K) (hl : l.length = L.length)
    (h : ∀ k, k < l.length → kAt l k = L.getD k 0) : ks l = L := by
  apply List.ext_getElem
  · simpa [ks] using hl
  · intro k h1 h2
    have hk : k < l.length := by simpa [ks] using h1
    have := h k hk
    rw [← getD_ks, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact this

/-- **`butterfly`** is the stage's map on a pair of rows as long as each other. -/
theorem butterfly_done (u v : Slice F64) (t : F64) (h : u.val.length = v.val.length) :
    ∃ r, ntt.butterfly u v t = ok r ∧ Done u.val v.val t u.val.length r.1.val r.2.val := by
  obtain ⟨top8, htop8, htop8v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len u) 8#usize
    (by decide)
  obtain ⟨bot8, hbot8, hbot8v⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len v) 8#usize
    (by decide)
  obtain ⟨t8, ht8, ht8v⟩ := x8_splat t
  obtain ⟨⟨top1, bot1⟩, hl0, hd0⟩ := zip_loop0_spec u v t t8 top8 bot8 h ht8v htop8v hbot8v
  dsimp only at hd0
  have hulen := u.property
  have hvlen := v.property
  obtain ⟨top11, htop11, htop11v⟩ := VerifierProofs.Field.usize_mul 8#usize top8 (by
    have : top8.val = u.val.length / 8 := htop8v
    scalar_tac)
  obtain ⟨bot11, hbot11, hbot11v⟩ := VerifierProofs.Field.usize_mul 8#usize bot8 (by
    have : bot8.val = v.val.length / 8 := hbot8v
    scalar_tac)
  obtain ⟨r, hr, hrv⟩ := zip_loop1_spec u v top1 bot1 t top11 bot11 h
    (by rw [htop11v, htop8v]; rfl) (by rw [hbot11v, hbot8v]; rfl) hd0
  refine ⟨r, ?_, hrv⟩
  unfold ntt.butterfly ntt.zip_rows
  rsteps [VerifierProofs.Library.slice_len u, htop8, VerifierProofs.Library.slice_len v, hbot8,
    ht8, hl0, htop11, hbot11]
  exact hr

end PcsProofs.Ntt
