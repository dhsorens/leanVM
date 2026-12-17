import PcsProofs.Basis.Patterns

/-!
# `initial_basis`: the patterns' active blocks

A pattern's `active` flags, one per block: set over the range of each of its claims.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

/-- **`initial_basis`'s loop over a claim's blocks**: their flags set, the others kept. -/
theorem active_range (b e : Std.Usize) (active : alloc.vec.Vec Bool) (hbe : b.val ≤ e.val)
    (he : e.val ≤ active.val.length) :
    ∃ r, stack_open.basis.initial_basis_loop3_loop0_loop0 { start := b, «end» := e } active =
        ok r ∧ r.val.length = active.val.length ∧
      ∀ h, (b.val ≤ h → h < e.val → r.val[h]? = some true) ∧
        (active.val[h]? = some true → r.val[h]? = some true) := by
  unfold stack_open.basis.initial_basis_loop3_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ e
    (fun i (r : alloc.vec.Vec Bool) ↦ r.val.length = active.val.length ∧
      ∀ h, (b.val ≤ h → h < i → r.val[h]? = some true) ∧
        (active.val[h]? = some true → r.val[h]? = some true)) _ ?_ ?_
    b active hbe ⟨rfl, fun h ↦ ⟨fun h1 h2 ↦ absurd h1 (by omega), id⟩⟩
  · rintro i r hi ⟨hlen, hinv⟩
    refine ⟨r, ?_, hlen, fun h ↦ ⟨fun h1 h2 ↦ (hinv h).1 h1 (by omega), (hinv h).2⟩⟩
    unfold stack_open.basis.initial_basis_loop3_loop0_loop0.body
    rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
  · rintro i r hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hir : i.val < r.val.length := by omega
    obtain ⟨x, back, hback, -, hbackv⟩ := VerifierProofs.Library.vec_index_mut r i hir
    refine ⟨i', back true, hi', ?_, by rw [hbackv, List.length_set]; exact hlen, fun h ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop3_loop0_loop0.body
      rust_run [hnext, hback]
    · rw [hbackv]
      by_cases hh : h = i.val
      · subst hh
        rw [List.getElem?_set_self hir]
        exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm hh)]
        exact ⟨fun h1 h2 ↦ (hinv h).1 h1 (by omega), (hinv h).2⟩

/-- **`initial_basis`'s loop over a pattern's claims**: the flags of their blocks set. -/
theorem active_claims (v : alloc.vec.Vec stack_open.basis.ClaimBlocks)
    (claims : alloc.vec.Vec Std.Usize) (active : alloc.vec.Vec Bool)
    (hall : ∀ k ∈ claims.val, ∃ cb, v.val[k.val]? = some cb ∧
      cb.range.start.val ≤ cb.range.end.val ∧ cb.range.end.val ≤ active.val.length) :
    ∃ r, stack_open.basis.initial_basis_loop3_loop0
        (claims : core.slice.iter.Iter Std.Usize) v active = ok r ∧
      r.val.length = active.val.length ∧
      ∀ k ∈ claims.val, ∀ cb, v.val[k.val]? = some cb → ∀ h, cb.range.start.val ≤ h →
        h < cb.range.end.val → r.val[h]? = some true := by
  unfold stack_open.basis.initial_basis_loop3_loop0
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter Std.Usize) xs ↦ it.val = xs)
    (fun xs (r : alloc.vec.Vec Bool) ↦ r.val.length = active.val.length ∧
      ∃ pre, pre ++ xs = claims.val ∧ ∀ k ∈ pre, ∀ cb, v.val[k.val]? = some cb →
        ∀ h, cb.range.start.val ≤ h → h < cb.range.end.val → r.val[h]? = some true)
    _ ?_ ?_ claims.val _ _ rfl ⟨rfl, [], rfl, by simp⟩
  · rintro it r hit ⟨hlen, pre, hpre, hinv⟩
    rw [List.append_nil] at hpre
    refine ⟨r, ?_, hlen, by rw [← hpre]; exact hinv⟩
    unfold stack_open.basis.initial_basis_loop3_loop0.body
    rust_run [VerifierProofs.Library.iter_next_nil it hit]
  · rintro it k xs r hit ⟨hlen, pre, hpre, hinv⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it k xs hit
    obtain ⟨cb, hcb, h1, h2⟩ := hall k (by rw [← hpre]; simp)
    obtain ⟨cb', hcb', hcb'v⟩ := VerifierProofs.Library.vec_index v k
      (List.getElem?_eq_some_iff.mp hcb).1
    obtain rfl : cb' = cb := Option.some.inj (hcb'v.symm.trans hcb)
    obtain ⟨r', hr', hr'l, hr'v⟩ := active_range cb'.range.start cb'.range.end r h1 (by omega)
    refine ⟨it', r', ?_, hit'v, hr'l.trans hlen, pre ++ [k],
      by rw [List.append_assoc]; exact hpre, fun k' hk' cb0 hcb0 h g1 g2 ↦ ?_⟩
    · unfold stack_open.basis.initial_basis_loop3_loop0.body
      rust_run [hit', hcb', hr']
    · rw [List.mem_append, List.mem_singleton] at hk'
      rcases hk' with hk' | rfl
      · exact (hr'v h).2 (hinv k' hk' cb0 hcb0 h g1 g2)
      · obtain rfl : cb0 = cb' := Option.some.inj (hcb0.symm.trans hcb)
        exact (hr'v h).1 g1 g2

/-- **`initial_basis`'s loop over the patterns**: each with the flags of its claims' blocks. -/
theorem active_build (lane_vars : Std.Usize) (v : alloc.vec.Vec stack_open.basis.ClaimBlocks)
    (ps : alloc.vec.Vec stack_open.basis.Pattern) (hl : 6 ≤ lane_vars.val)
    (hlv : lane_vars.val ≤ 30)
    (hall : ∀ p ∈ ps.val, ∀ k ∈ p.claims.val, ∃ cb, v.val[k.val]? = some cb ∧
      cb.range.start.val ≤ cb.range.end.val ∧ cb.range.end.val ≤ 2 ^ (lane_vars.val - 6)) :
    ∃ r, stack_open.basis.initial_basis_loop3 { start := 0#usize, «end» := Slice.len ps }
        lane_vars v ps = ok r ∧ r.val.length = ps.val.length ∧
      ∀ (q : ℕ) (p : stack_open.basis.Pattern), ps.val[q]? = some p → ∃ A : alloc.vec.Vec Bool,
        r.val[q]? = some { p with active := A } ∧ A.val.length = 2 ^ (lane_vars.val - 6) ∧
        ∀ k ∈ p.claims.val, ∀ cb, v.val[k.val]? = some cb → ∀ h, cb.range.start.val ≤ h →
          h < cb.range.end.val → A.val[h]? = some true := by
  have hp24 : 2 ^ (lane_vars.val - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold stack_open.basis.initial_basis_loop3
  refine VerifierProofs.Loops.range_loop _ (Slice.len ps)
    (fun i (r : alloc.vec.Vec stack_open.basis.Pattern) ↦ r.val.length = ps.val.length ∧
      ∀ (q : ℕ) (p : stack_open.basis.Pattern), ps.val[q]? = some p →
        (q < i → ∃ A : alloc.vec.Vec Bool,
          r.val[q]? = some { p with active := A } ∧ A.val.length = 2 ^ (lane_vars.val - 6) ∧
          ∀ k ∈ p.claims.val, ∀ cb, v.val[k.val]? = some cb → ∀ h, cb.range.start.val ≤ h →
            h < cb.range.end.val → A.val[h]? = some true) ∧
        (i ≤ q → r.val[q]? = some p)) _ ?_ ?_
    0#usize ps (by scalar_tac) ⟨rfl, fun q p hp ↦ ⟨fun h ↦ absurd h (by simp), fun _ ↦ hp⟩⟩
  · rintro i r hi ⟨hlen, hinv⟩
    have hi' : i.val = ps.val.length := hi
    refine ⟨r, ?_, hlen, fun q p hp ↦ (hinv q p hp).1 ?_⟩
    · unfold stack_open.basis.initial_basis_loop3.body
      rust_run [Keccak256Proofs.range_next_ge i _ hi.ge]
    · have := (List.getElem?_eq_some_iff.mp hp).1
      omega
  · rintro i r hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hi2 : i.val < ps.val.length := hi
    have h6 : (6#usize : Std.Usize).val = 6 := rfl
    obtain ⟨j, hj, hjv⟩ := VerifierProofs.Multilinear.usize_sub lane_vars 6#usize (by omega)
    have hjv' : j.val = lane_vars.val - 6 := hjv
    obtain ⟨n, hn, hnv⟩ := VerifierProofs.Library.usize_shl_one j (by
      rw [hjv']
      scalar_tac)
    obtain ⟨A0, hA0, hA0v⟩ := VerifierProofs.Library.from_elem core.Bool.Insts.CoreCloneClone
      (fun _ ↦ rfl) false n
    have hA0l : A0.val.length = 2 ^ (lane_vars.val - 6) := by
      rw [hA0v, List.length_replicate, hnv, hjv']
    have hp : ps.val[i.val]? = some ps.val[i.val] := List.getElem?_eq_getElem hi2
    have hri := (hinv i.val _ hp).2 (Nat.le_refl _)
    have hir : i.val < r.val.length := by omega
    obtain ⟨p1, hp1, hp1v⟩ := VerifierProofs.Library.vec_index r i hir
    obtain rfl : p1 = ps.val[i.val] := Option.some.inj (hp1v.symm.trans hri)
    obtain ⟨A, hA, hAl, hAv⟩ := active_claims v ps.val[i.val].claims A0 (fun k hk ↦ by
      rw [hA0l]
      exact hall _ (List.getElem_mem hi2) k hk)
    obtain ⟨p2, back, hback, hp2v, hbackv⟩ := VerifierProofs.Library.vec_index_mut r i hir
    obtain rfl : p2 = ps.val[i.val] := Option.some.inj (hp2v.symm.trans hri)
    refine ⟨i', back { ps.val[i.val] with active := A }, hi', ?_,
      by rw [hbackv, List.length_set]; exact hlen, fun q p hq ↦ ⟨fun hqi ↦ ?_, fun hqi ↦ ?_⟩⟩
    · unfold stack_open.basis.initial_basis_loop3.body
      rw [LOW_VARS_eq]
      rust_run [hnext, hj, hn, hA0, hp1, vec_ref_into_iter ps.val[i.val].claims, hA, hback]
    · rw [hbackv]
      by_cases hqi' : q = i.val
      · subst hqi'
        obtain rfl : p = ps.val[i.val] := Option.some.inj (hq.symm.trans hp)
        exact ⟨A, List.getElem?_set_self hir, hAl.trans hA0l, hAv⟩
      · rw [List.getElem?_set_ne (Ne.symm hqi')]
        exact (hinv q p hq).1 (by omega)
    · rw [hbackv, List.getElem?_set_ne (by omega)]
      exact (hinv q p hq).2 (by omega)

end PcsProofs.Basis
