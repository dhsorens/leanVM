import PcsProofs.Basis.SumRows
import PcsProofs.Multilinear.Lib
import PcsProofs.Multilinear.Mle

/-!
# `Terms::project`

The projections of a stack's lanes onto the terms: entry `t` of lane `l`'s row is the sum over
the lane block of the lane's words against term `t`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-- **`project` is the lanes' projections onto the terms**, a row of `nTerms` per lane. The
Rust multiplies the pool's thread count by eight, and indexes a pattern's dots by its row plus
the block, which must fit a `usize`. -/
theorem project_spec (h64 : System.Platform.numBits = 64) {terms : stack_open.basis.Terms}
    {lv : ℕ} {cl rg : List (List (E × E))} (hT : TermsIs terms lv cl rg) (hlv : lv ≤ 24)
    (hfits : 64 * nTerms cl rg ≤ Usize.max) (hq : (cl.length + 1) * 2 ^ (lv - 6) ≤ Usize.max)
    (stack : Slice F64) (lanes : ℕ) (hlanes : lanes ≤ 64)
    (hstack : stack.length = lanes * 2 ^ lv)
    (hthreads : ∃ n, stable_parallel.num_threads = ok n ∧ 8 * n.val ≤ Usize.max) :
    ∃ v, stack_open.basis.Terms.project terms stack = ok v ∧
      v.val.length = lanes * nTerms cl rg ∧
      ∀ i t, i < lanes → t < nTerms cl rg →
        (tableE v.val).getD (i * nTerms cl rg + t) 0 = ∑ x ∈ Finset.range (2 ^ lv),
          ofK ((tableK stack.val).getD (i * 2 ^ lv + x) 0) * termAt lv cl rg t x := by
  have hmax := usize_max h64
  have hlow := hT.low
  have hpow : 2 ^ (lv - 6) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2lv : 2 ^ lv = 2 ^ (lv - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]
    congr 1
    omega
  obtain ⟨nt, hnt, hntv⟩ := n_terms_eq hT (by omega)
  -- The blocks.
  obtain ⟨d, hd, hdv⟩ := VerifierProofs.Multilinear.usize_sub terms.lane_vars 6#usize (by
    rw [hT.lane_vars]
    exact hlow)
  have hdv' : d.val = lv - 6 := by
    rw [hdv, hT.lane_vars]
    rfl
  obtain ⟨nb, hnb, hnbv⟩ := VerifierProofs.Library.usize_shl_one d (by
    rw [hdv']
    omega)
  rw [hdv'] at hnbv
  have hnb' : stack_open.basis.Terms.n_blocks terms = ok nb := by
    unfold stack_open.basis.Terms.n_blocks
    rw [LOW_VARS_eq]
    rust_run [hd, hnb]
  have hnbpos : 0 < nb.val := by rw [hnbv]; exact Nat.pos_of_ne_zero (by positivity)
  obtain ⟨c, rest, hc, hcv, hrest⟩ := as_chunks_block stack
  have hsl : stack.val.length = lanes * nb.val * 64 := by
    rw [Nat.mul_assoc, hnbv, ← h2lv]
    exact hstack
  have hdiv : stack.val.length / 64 = lanes * nb.val := by
    rw [hsl, Nat.mul_div_cancel _ (by decide)]
  have hcl : c.val.length = lanes * nb.val := by
    have := congrArg List.length hcv
    rw [List.length_map, List.length_map, List.length_range, hdiv] at this
    exact this
  have hrest' : rest.val = [] := by
    rw [hrest, hdiv]
    exact List.drop_eq_nil_of_le (by omega)
  have hcj : ∀ j < lanes * nb.val, (c.val[j]!).val = (stack.val.drop (j * 64)).take 64 := by
    intro j hj
    have hjl : j < c.val.length := by omega
    rw [getElem!_pos c.val j hjl]
    have h1 : (c.val.map (·.val))[j]? = some c.val[j].val := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hjl]
      rfl
    rw [hcv, List.getElem?_map, List.getElem?_range (by omega)] at h1
    exact (Option.some.inj h1).symm
  have hmult := Multilinear.is_multiple_of_dvd (Slice.len c) nb hnbpos (by
    show nb.val ∣ c.val.length
    rw [hcl]
    exact Dvd.intro_left _ rfl)
  obtain ⟨lanesU, hlanesU, hlanesv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len c) nb hnbpos
  replace hlanesv : lanesU.val = lanes := by
    rw [hlanesv]
    show c.val.length / nb.val = lanes
    rw [hcl, Nat.mul_div_cancel _ hnbpos]
  -- The ranges.
  obtain ⟨n, hn, hn8⟩ := hthreads
  obtain ⟨n', hn', hnpos⟩ := Pool.num_threads_spec
  obtain rfl : n = n' := by simpa using hn.symm.trans hn'
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Multilinear.usize_mul 8#usize n (by rw [h8]; exact hn8)
  rw [h8] at hi2v
  obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Layout.usize_max lanesU 1#usize
  replace hi3v : i3.val = max lanes 1 := by rw [hi3v, hlanesv]; rfl
  obtain ⟨i4, hi4, hi41, -⟩ := div_ceil_spec i2 i3 (by omega)
  have hi4pos : 0 < i4.val := by
    rcases Nat.eq_zero_or_pos i4.val with h | h
    · rw [h, Nat.mul_zero] at hi41
      omega
    · exact h
  obtain ⟨per, hper, hper1, hper2⟩ := div_ceil_spec nb i4 hi4pos
  have hperpos : 0 < per.val := by
    rcases Nat.eq_zero_or_pos per.val with h | h
    · rw [h, Nat.mul_zero] at hper1
      omega
    · exact h
  have hperle : per.val ≤ nb.val := by
    by_contra hgt
    have h1 := Nat.mul_le_mul_left i4.val (show nb.val + 1 ≤ per.val by omega)
    have h2 : nb.val ≤ i4.val * nb.val := Nat.le_mul_of_pos_left _ hi4pos
    rw [Nat.mul_succ] at h1
    omega
  obtain ⟨nr, hnr, hnr1, hnr2⟩ := div_ceil_spec nb per hperpos
  have hnrpos : 0 < nr.val := by
    rcases Nat.eq_zero_or_pos nr.val with h | h
    · rw [h, Nat.mul_zero] at hnr1
      omega
    · exact h
  have hnrle : nr.val ≤ nb.val := by
    by_contra hgt
    have h1 := Nat.mul_le_mul_left per.val (show nb.val + 1 ≤ nr.val by omega)
    have h2 : nb.val ≤ per.val * nb.val := Nat.le_mul_of_pos_left _ hperpos
    rw [Nat.mul_succ] at h1
    omega
  have hcmax : c.val.length ≤ Usize.max := by scalar_tac
  have hlnr : lanes * nr.val ≤ lanes * nb.val := Nat.mul_le_mul_left _ hnrle
  obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Multilinear.usize_mul lanesU nr (by
    rw [hlanesv]
    omega)
  rw [hlanesv] at hi5v
  -- The parts.
  have : Inhabited (alloc.vec.Vec F192) := ⟨Slice.new _⟩
  obtain ⟨parts, hparts, hpartsl, hpartsv⟩ := Multilinear.map_collect_rel
    stack_open.basis.Terms.project.closure.Insts.CoreOpsFunctionFnTupleUsizeVecF192 i5
    (nr, terms, c, nb, per)
    (fun T (v : alloc.vec.Vec F192) ↦ v.val.length = nTerms cl rg ∧
      ∀ t < nTerms cl rg, (es v.val).getD t 0 =
        ∑ h ∈ Finset.Ico (T % nr.val * per.val) (min ((T % nr.val + 1) * per.val) nb.val),
          ∑ x ∈ Finset.range 64,
            ofK ((ks (c.val[T / nr.val * nb.val + h]!).val).getD x 0) *
              termAt lv cl rg t (64 * h + x))
    (fun task htask ↦ part_call hT (by omega) hq c nb per nr lanes hnbv hcl hperpos hnr1 hnr2
      (by omega) task (by rw [← hi5v]; exact htask))
  obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Multilinear.usize_mul lanesU nt (by
    rw [hlanesv, hntv]
    exact le_trans (Nat.mul_le_mul_right _ hlanes) hfits)
  rw [hlanesv, hntv] at hi6v
  obtain ⟨rows, hrows, hrowsv⟩ := VerifierProofs.Library.from_elem
    stable_primitives.field.gf2_64x3.F192.Insts.CoreCloneClone (fun _ ↦ rfl)
    ⟨0#u64, 0#u64, 0#u64⟩ i6
  have hrowsl : rows.val.length = lanes * nTerms cl rg := by
    rw [hrowsv, List.length_replicate, hi6v]
  obtain ⟨rows', hrows', hlen', hsum⟩ := sum_rows nt nr parts rows lanes hnrpos
    (by rw [hpartsl, hi5v])
    (fun part hpart ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
      obtain ⟨y, hy, hyl, -⟩ := hpartsv j (by rw [← hpartsl]; exact hj)
      rw [List.getElem?_eq_getElem hj] at hy
      rw [Option.some.inj hy, hyl, hntv])
    (by rw [hrowsl, hntv])
  refine ⟨rows', ?_, hlen'.trans hrowsl, fun i t hi ht ↦ ?_⟩
  · unfold stack_open.basis.Terms.project
    rust_run [hnt, hnb', hc, Field.is_empty_eq rest,
      massert_true (decide (rest.val = []) = true) (by simpa using hrest'),
      VerifierProofs.Library.slice_len c, hmult, massert_true (true = true) rfl, hlanesU, hn,
      hi2, hi3, hi4, hper, hnr, hi5, hparts, hi6, Field.zero_eq, hrows,
      VerifierProofs.Library.vec_len parts, hrows']
  · have h := hsum i hi t (by rw [hntv]; exact ht)
    rw [hntv] at h
    rw [tableE_es, h]
    have hz : (es rows.val).getD (i * nTerms cl rg + t) 0 = 0 := by
      rw [hrowsv]
      simp only [es, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hz, zero_add]
    have hk : ∀ k ∈ Finset.range nr.val,
        (es ((parts.val.map (·.val)).getD (i * nr.val + k) [])).getD t 0 =
          ∑ h ∈ Finset.Ico (k * per.val) (min ((k + 1) * per.val) nb.val),
            ∑ x ∈ Finset.range 64, ofK ((ks (c.val[i * nb.val + h]!).val).getD x 0) *
              termAt lv cl rg t (64 * h + x) := by
      intro k hk
      have hk' : k < nr.val := Finset.mem_range.1 hk
      have h1 : (i + 1) * nr.val ≤ lanes * nr.val := Nat.mul_le_mul_right _ hi
      have h2 : (i + 1) * nr.val = i * nr.val + nr.val := Nat.succ_mul _ _
      obtain ⟨y, hy, -, hyv⟩ := hpartsv (i * nr.val + k) (by omega)
      have hmod : (i * nr.val + k) % nr.val = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk']
      have hdv : (i * nr.val + k) / nr.val = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnrpos, Nat.div_eq_of_lt hk', Nat.zero_add]
      rw [hmod, hdv] at hyv
      rw [← hyv t ht]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hy, Option.map_some,
        Option.getD_some]
    rw [Finset.sum_congr rfl hk, sum_parts _ per.val nb.val nr.val,
      Nat.min_eq_right (by rw [Nat.mul_comm]; exact hnr1), h2lv, ← hnbv,
      Multilinear.sum_range_rows]
    refine Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    have hh' : h < nb.val := Finset.mem_range.1 hh
    have hx' : x < 64 := Finset.mem_range.1 hx
    have h1 : (i + 1) * nb.val ≤ lanes * nb.val := Nat.mul_le_mul_right _ hi
    have h2 : (i + 1) * nb.val = i * nb.val + nb.val := Nat.succ_mul _ _
    rw [hcj _ (by omega), ks_take_getD _ _ _ hx', ks_drop_getD, tableK_ks, Nat.mul_comm 64 h]
    congr 3
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

end PcsProofs.Basis
