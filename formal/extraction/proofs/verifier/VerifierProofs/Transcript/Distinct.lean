import VerifierProofs.Merkle

/-!
# The distinct positions of an opening, ascending

`distinct_ascending` of `crates/verifier/src/transcript.rs` (added by the patch
`11-transcript-by-index.patch` for `sort_unstable` then `dedup`), as extracted, against the
statement's `positions.eraseDups.mergeSort (· ≤ ·)` (`openWith`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (sumE sumcheckRoundPoly polyEval)
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

namespace Transcript.Distinct

/-! ## Lists -/

/-- A list without its duplicates has none. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.Nodup := by
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [List.eq_nil_of_length_eq_zero (l := l) (by omega)]
    simp
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun h ↦ ?_, ih _ ?_⟩
      · rw [List.mem_eraseDups, List.mem_filter] at h
        simp at h
      · have := List.length_filter_le (fun b ↦ !b == a) t
        simp only [List.length_cons] at hl
        omega

/-- A strictly ascending list with the members of `l` is `l` without its duplicates, sorted. -/
theorem eq_mergeSort_eraseDups (a l : List ℕ) (hs : a.Pairwise (· < ·))
    (hm : ∀ n, n ∈ a ↔ n ∈ l) : a = l.eraseDups.mergeSort (· ≤ ·) := by
  have hnd : a.Nodup := hs.imp fun h ↦ Nat.ne_of_lt h
  have hnd' : (l.eraseDups.mergeSort (· ≤ ·)).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _ l le_rfl)
  have hperm : a.Perm (l.eraseDups.mergeSort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd hnd').mpr fun n ↦ by
      rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups, hm]
  have hsorted : (l.eraseDups.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l.eraseDups
    exact this.imp fun h ↦ by simpa using h
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
    (hs.imp Nat.le_of_lt) hsorted hperm

/-- Inserting `q` before the first element not below it, where that is not `q`, keeps a list
strictly ascending. -/
theorem pairwise_insert {α : Type} [Inhabited α] (f : α → ℕ) (hf : Function.Injective f)
    (l : List α) (q : α) (n : ℕ) (hs : l.Pairwise (fun a b ↦ f a < f b)) (hn : n ≤ l.length)
    (hlt : ∀ k < n, f l[k]! < f q) (hge : n < l.length → f q ≤ f l[n]!)
    (hne : n < l.length → l[n]! ≠ q) :
    (l.take n ++ q :: l.drop n).Pairwise (fun a b ↦ f a < f b) := by
  have hidx : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → f l[i] < f l[j] :=
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp hs i j hi hj hij
  have hbelow : ∀ a ∈ l.take n, f a < f q := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hk' : k < n := by rw [List.length_take] at hk; omega
    have := hlt k hk'
    rwa [getElem!_pos l k (by omega), ← List.getElem_take] at this
  have habove : ∀ b ∈ l.drop n, f q < f b := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_drop] at hk
    have hn' : n < l.length := by omega
    have h1 := hge hn'
    have h2 := hne hn'
    rw [getElem!_pos l n hn'] at h1 h2
    have h3 : f q ≠ f l[n] := fun h ↦ h2 (hf h).symm
    rw [List.getElem_drop]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.add_zero]; omega
    · have := hidx n (n + k) hn' (by omega) (by omega)
      omega
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hs.sublist (List.take_sublist n l), ⟨habove, hs.sublist (List.drop_sublist n l)⟩,
    fun a ha b hb ↦ ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hbelow a ha
  · exact (hbelow a ha).trans (habove b hb)

/-- The members after an insertion. -/
theorem mem_insert {α : Type} (l : List α) (q x : α) (n : ℕ) :
    x ∈ l.take n ++ q :: l.drop n ↔ x ∈ l ∨ x = q := by
  have : x ∈ l ↔ x ∈ l.take n ∨ x ∈ l.drop n := by
    rw [← List.mem_append, List.take_append_drop]
  rw [List.mem_append, List.mem_cons, this]
  tauto

/-! ## `Vec::insert` -/

/-- `insert` on a `Vec` with room. -/
theorem vec_insert {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T)
    (hi : i.val ≤ v.length) (h : v.length + 1 ≤ Usize.max) :
    ∃ r, alloc.vec.Vec.insert v i x = ok r ∧ r.val = v.val.take i.val ++ x :: v.val.drop i.val := by
  have hi' : i.val ≤ v.val.length := hi
  have hcond : i.val ≤ (Slice.len v).val ∧ (Slice.len v).val ≤ Slice.length v :=
    ⟨by simpa using hi', by simp⟩
  obtain ⟨right, s, hdrain, hright, hs⟩ : ∃ right s,
      rust_primitives.sequence.seq_drain v i (Slice.len v) = ok (right, s) ∧
        right.val = v.val.drop i.val ∧ s.val = v.val.take i.val := by
    simp only [rust_primitives.sequence.seq_drain, hcond, and_self, ↓reduceDIte]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [Keccak256Proofs.slice_from_val]
      simp
    · rw [Keccak256Proofs.slice_from_val]
      simp
  have hslen : s.length = i.val := by
    show s.val.length = _; rw [hs]; simp; omega
  obtain ⟨s1, hpush, hs1⟩ := Merkle.seq_push_eq s x (by omega)
  have hlen : (s1.val ++ right.val).length ≤ Usize.max := by
    rw [hs1, hright, hs]
    simp
    have : v.val.length = v.length := rfl
    omega
  refine ⟨Slice.from (s1.val ++ right.val) hlen, ?_, ?_⟩
  · unfold alloc.vec.Vec.insert
    refine (Keccak256Proofs.bind_of_eq (v := Slice.len v) rfl _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hdrain _).trans ?_
    refine (Keccak256Proofs.bind_of_eq hpush _).trans ?_
    simp only [rust_primitives.sequence.seq_concat, hlen, ↓reduceDIte]
    exact Aeneas.Std.bind_ok _ _
  · rw [Keccak256Proofs.slice_from_val, hs1, hright, hs]
    simp

/-! ## The search for the place of a query -/

/-- One turn of the search: on past a position below the query, stop at the first that is not, or
at the end. -/
theorem find_body (positions : alloc.vec.Vec Std.U64) (query : Std.U64) (n : Std.Usize) :
    ∃ r, transcript.distinct_ascending_loop0_loop0.body positions query n = ok r ∧
      match r with
      | .cont n' => n'.val = n.val + 1 ∧ n.val < positions.length ∧
          (positions.val[n.val]!).val < query.val
      | .done n' => n' = n ∧
          (n.val < positions.length → query.val ≤ (positions.val[n.val]!).val) := by
  unfold transcript.distinct_ascending_loop0_loop0.body
  refine (?_ : ∃ r, _ ∧ _)
  have hlen : alloc.vec.Vec.len positions = ok (Slice.len positions) := rfl
  by_cases hlt : n.val < positions.length
  · have hlt' : n < Slice.len positions := by scalar_tac
    by_cases hq : positions.val[n.val]! < query
    · have hadd : n + 1#usize ⦃ r => r.val = n.val + 1 ⦄ := by step*
      obtain ⟨n', hn', hn'v⟩ := Keccak256Proofs.Permutation.exists_of_spec hadd
      refine ⟨.cont n', ?_, hn'v, hlt, by scalar_tac⟩
      refine (Keccak256Proofs.bind_of_eq hlen _).trans ?_
      rw [ite_eq_left hlt']
      refine (Keccak256Proofs.bind_of_eq (Merkle.vec_index positions n hlt) _).trans ?_
      rw [ite_eq_left hq]
      exact (Keccak256Proofs.bind_of_eq hn' _).trans rfl
    · refine ⟨.done n, ?_, rfl, fun _ ↦ by scalar_tac⟩
      refine (Keccak256Proofs.bind_of_eq hlen _).trans ?_
      rw [ite_eq_left hlt']
      refine (Keccak256Proofs.bind_of_eq (Merkle.vec_index positions n hlt) _).trans ?_
      rw [ite_eq_right hq]
  · have hlt' : ¬ n < Slice.len positions := by scalar_tac
    refine ⟨.done n, ?_, rfl, fun h ↦ absurd h hlt⟩
    refine (Keccak256Proofs.bind_of_eq hlen _).trans ?_
    rw [ite_eq_right hlt']

/-- The search: the first position not below the query, or the end. -/
theorem find_spec (positions : alloc.vec.Vec Std.U64) (query : Std.U64) :
    ∃ n, transcript.distinct_ascending_loop0_loop0 positions query 0#usize = ok n ∧
      n.val ≤ positions.length ∧ (∀ k < n.val, (positions.val[k]!).val < query.val) ∧
      (n.val < positions.length → query.val ≤ (positions.val[n.val]!).val) := by
  unfold transcript.distinct_ascending_loop0_loop0
  refine Keccak256Proofs.Permutation.loop_induct _
    (fun n : Std.Usize ↦ n.val ≤ positions.length ∧
      ∀ k < n.val, (positions.val[k]!).val < query.val)
    (fun n : Std.Usize ↦ n.val ≤ positions.length ∧
      (∀ k < n.val, (positions.val[k]!).val < query.val) ∧
      (n.val < positions.length → query.val ≤ (positions.val[n.val]!).val))
    (fun n ↦ positions.length - n.val) ?_ 0#usize ⟨by simp, by simp⟩
  rintro n ⟨hn, hinv⟩
  obtain ⟨r, hr, hpost⟩ := find_body positions query n
  refine ⟨r, hr, ?_⟩
  cases r with
  | cont n' =>
    obtain ⟨hn', hlt, hq⟩ := hpost
    refine ⟨⟨by omega, fun k hk ↦ ?_⟩, by omega⟩
    by_cases hkn : k = n.val
    · rw [hkn]; exact hq
    · exact hinv k (by omega)
  | done n' =>
    obtain ⟨rfl, hge⟩ := hpost
    exact ⟨hn, hinv, hge⟩

/-! ## The loop over the queries -/

/-- The positions so far: strictly ascending, the members of the queries seen. -/
def Inv (positions : alloc.vec.Vec Std.U64) (seen : List Std.U64) : Prop :=
  positions.val.Pairwise (fun a b ↦ a.val < b.val) ∧ ∀ q, q ∈ positions.val ↔ q ∈ seen

/-- The positions are no more than the queries seen. -/
theorem Inv.length_le {positions : alloc.vec.Vec Std.U64} {seen : List Std.U64}
    (h : Inv positions seen) : positions.length ≤ seen.length :=
  (List.subperm_of_subset (h.1.imp fun hab heq ↦ by rw [heq] at hab; omega)
    fun q hq ↦ (h.2 q).mp hq).length_le

/-- Two `u64` of one value are equal. -/
theorem u64_val_injective : Function.Injective (fun x : Std.U64 ↦ x.val) :=
  fun x y h ↦ by scalar_tac

/-- One turn of the loop on a query: it is inserted in its place unless it is there. -/
theorem insert_body (iter iter' : core.slice.iter.Iter Std.U64) (query : Std.U64)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter =
      ok (some query, iter')) (positions : alloc.vec.Vec Std.U64) (seen : List Std.U64)
    (hinv : Inv positions seen) (hlen : seen.length + 1 ≤ Usize.max) :
    ∃ positions', transcript.distinct_ascending_loop0.body iter positions =
        ok (.cont (iter', positions')) ∧ Inv positions' (seen ++ [query]) := by
  obtain ⟨n, hn, hle, hlt, hge⟩ := find_spec positions query
  have hroom : positions.length + 1 ≤ Usize.max := by have := hinv.length_le; omega
  have hplen : alloc.vec.Vec.len positions = ok (Slice.len positions) := rfl
  obtain ⟨ins, hins, hinsv⟩ := vec_insert positions n query hle hroom
  have hinsert : (n.val < positions.length → positions.val[n.val]! ≠ query) →
      Inv ins (seen ++ [query]) := fun hne ↦ by
    refine ⟨?_, fun q ↦ ?_⟩
    · rw [hinsv]
      exact pairwise_insert (fun x : Std.U64 ↦ x.val) u64_val_injective positions.val query n.val
        hinv.1 hle hlt hge hne
    · rw [hinsv, mem_insert, hinv.2 q]
      simp
  unfold transcript.distinct_ascending_loop0.body
  refine (?_ : ∃ r, _ ∧ _)
  by_cases hend : n = Slice.len positions
  · refine ⟨ins, ?_, hinsert fun h ↦ ?_⟩
    · refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hn _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hplen _).trans ?_
      rw [ite_eq_left hend]
      exact (Keccak256Proofs.bind_of_eq hins _).trans rfl
    · rw [hend] at h
      simp at h
  · have hlt' : n.val < positions.length := by
      have : n.val ≠ (Slice.len positions).val := fun h ↦ hend (by scalar_tac)
      simp at this
      have : positions.val.length = positions.length := rfl
      omega
    by_cases hq : positions.val[n.val]! = query
    · refine ⟨positions, ?_, hinv.1, fun q ↦ ?_⟩
      · refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hn _).trans ?_
        refine (Keccak256Proofs.bind_of_eq hplen _).trans ?_
        rw [ite_eq_right hend]
        refine (Keccak256Proofs.bind_of_eq (Merkle.vec_index positions n hlt') _).trans ?_
        rw [ite_eq_right (by simp [hq])]
      · have hmem : query ∈ positions.val := by
          rw [← hq, getElem!_pos positions.val n.val hlt']
          exact List.getElem_mem _
        rw [List.mem_append, List.mem_singleton, hinv.2 q]
        refine ⟨Or.inl, fun h ↦ h.elim id fun h ↦ ?_⟩
        rw [h, ← hinv.2 query]
        exact hmem
    · refine ⟨ins, ?_, hinsert fun _ ↦ hq⟩
      refine (Keccak256Proofs.bind_of_eq hnext _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hn _).trans ?_
      refine (Keccak256Proofs.bind_of_eq hplen _).trans ?_
      rw [ite_eq_right hend]
      refine (Keccak256Proofs.bind_of_eq (Merkle.vec_index positions n hlt') _).trans ?_
      rw [ite_eq_left (bne_iff_ne.mpr hq)]
      exact (Keccak256Proofs.bind_of_eq hins _).trans rfl

/-- The loop over the queries still to come. -/
theorem insert_loop : ∀ (l : List Std.U64) (iter : core.slice.iter.Iter Std.U64)
    (positions : alloc.vec.Vec Std.U64) (seen : List Std.U64), iter.val = l →
    seen.length + l.length ≤ Usize.max → Inv positions seen →
    ∃ v, transcript.distinct_ascending_loop0 iter positions = ok v ∧ Inv v (seen ++ l) := by
  intro l
  induction l with
  | nil =>
    intro iter positions seen hl _ hinv
    refine ⟨positions, ?_, by simpa using hinv⟩
    refine Keccak256Proofs.Permutation.loop_done _ (iter, positions) positions ?_
    show transcript.distinct_ascending_loop0.body iter positions = _
    unfold transcript.distinct_ascending_loop0.body
    exact (Keccak256Proofs.bind_of_eq (Merkle.iter_next_nil iter hl) _).trans rfl
  | cons query l ih =>
    intro iter positions seen hl hlen hinv
    simp only [List.length_cons] at hlen
    obtain ⟨iter', hnext, hl'⟩ := Merkle.iter_next_cons iter query l hl
    obtain ⟨positions1, hbody, hinv1⟩ := insert_body iter iter' query hnext positions seen hinv
      (by omega)
    obtain ⟨v, hv, hinvv⟩ := ih iter' positions1 (seen ++ [query]) hl'
      (by simp only [List.length_append, List.length_singleton]; omega) hinv1
    refine ⟨v, ?_, by simpa using hinvv⟩
    exact (Keccak256Proofs.Permutation.loop_cont _ (iter, positions) (iter', positions1)
      hbody).trans hv

/-- **`distinct_ascending`**: the statement's distinct positions, ascending. -/
theorem distinct_ascending_spec (queries : Slice Std.U64) :
    ∃ v, transcript.distinct_ascending queries = ok v ∧
      v.val.map (·.val) = ((queries.val.map (·.val)).eraseDups).mergeSort (· ≤ ·) ∧
      (v.val.map (·.val)).Pairwise (· < ·) ∧ (∀ q, q ∈ v.val ↔ q ∈ queries.val) := by
  obtain ⟨v, hv, hsorted, hmem⟩ := insert_loop queries.val queries (Slice.new Std.U64) [] rfl
    (by simp) ⟨by simp, by simp⟩
  rw [List.nil_append] at hmem
  have hpw : (v.val.map (·.val)).Pairwise (· < ·) := List.pairwise_map.mpr hsorted
  refine ⟨v, ?_, eq_mergeSort_eraseDups _ _ hpw fun n ↦ ?_, hpw, hmem⟩
  · unfold transcript.distinct_ascending
    refine (Keccak256Proofs.bind_of_eq (Merkle.vec_new Std.U64) _).trans ?_
    exact (Keccak256Proofs.bind_of_eq (Merkle.slice_into_iter queries) _).trans hv
  · simp only [List.mem_map, hmem]

end Transcript.Distinct

end VerifierProofs
