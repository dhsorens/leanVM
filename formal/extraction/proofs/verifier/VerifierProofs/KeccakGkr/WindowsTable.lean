import VerifierProofs.KeccakGkr.WindowsRuns

/-!
# A table of words' windows

`keccak.rs`'s `WordWindows`, `N` words as runs of at most `M` windows each: word `w`'s windows are
`row t w`, the first `rowLen t w` of its array, as the statement's. `new` has no window for any
word, `push` and `push_all` add to one word's (`Pushed`), and `get` returns a word's. A table
built a word at a time is `Filled` up to the word it is at.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open Keccak256Proofs.Permutation (exists_of_spec loop_induct loop_cont loop_done)
open verifier

namespace VerifierProofs.KeccakGkr

variable {N M : Std.Usize}

/-- How many windows word `w` has (none past the table). -/
def rowLen (t : keccak.WordWindows N M) (w : ℕ) : ℕ := ((t.len.val[w]?).map (·.val)).getD 0

/-- Word `w`'s windows, as the statement's. -/
def row (t : keccak.WordWindows N M) (w : ℕ) : List Window :=
  ((t.windows.val[w]?).map fun a ↦ (a.val.take (rowLen t w)).map toWindow).getD []

/-- `t'` is `t` with the windows `l` added to word `w`'s. -/
def Pushed (t t' : keccak.WordWindows N M) (w : ℕ) (l : List Window) : Prop :=
  (∀ j, rowLen t' j = if j = w then rowLen t j + l.length else rowLen t j) ∧
    ∀ j, row t' j = if j = w then row t j ++ l else row t j

theorem Pushed.refl (t : keccak.WordWindows N M) (w : ℕ) : Pushed t t w [] :=
  ⟨fun j ↦ by simp, fun j ↦ by simp⟩

theorem Pushed.trans {t t1 t2 : keccak.WordWindows N M} {w : ℕ} {l1 l2 : List Window}
    (h1 : Pushed t t1 w l1) (h2 : Pushed t1 t2 w l2) : Pushed t t2 w (l1 ++ l2) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [h2.1 j, h1.1 j]
    split_ifs <;> simp [Nat.add_assoc]
  · rw [h2.2 j, h1.2 j]
    split_ifs <;> simp

theorem take_set_succ {α : Type} (l : List α) (i : ℕ) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.take_set_of_le le_rfl]
  simp

/-- **`WordWindows::push`**: one more window for word `w`. `hw` says there is such a word, `hlen`
that its array has room. -/
theorem push_spec (t : keccak.WordWindows N M) (w : Std.Usize) (win : keccak.Window)
    (hw : w.val < N.val) (hlen : rowLen t w.val < M.val) :
    ∃ t', keccak.WordWindows.push t w win = ok t' ∧ Pushed t t' w.val [toWindow win] := by
  have h : keccak.WordWindows.push t w win ⦃ t' => Pushed t t' w.val [toWindow win] ⦄ := by
    unfold keccak.WordWindows.push
    have hl : t.len.val.length = N.val := t.len.property
    have hwl : t.windows.val.length = N.val := t.windows.property
    simp only [rowLen, List.getElem?_eq_getElem (hl ▸ hw), Option.map_some, Option.getD_some]
      at hlen
    step*
    have ha : i.val < a.val.length := by
      rw [a.property]
      exact i_post1 ▸ hlen
    have hlw : t.len.val[w.val]? = some i := by rw [i_post1]; exact List.getElem?_eq_getElem _
    have haw : t.windows.val[w.val]? = some a := by rw [a_post1]; exact List.getElem?_eq_getElem _
    have hlw' : (t.len.val.set w.val i1)[w.val]? = some i1 :=
      List.getElem?_set_self (by omega)
    have haw' : (t.windows.val.set w.val (a.set i win))[w.val]? = some (a.set i win) :=
      List.getElem?_set_self (by omega)
    subst a2_post index_mut_back_post
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j = w.val
      · subst hj
        simp only [rowLen, Array.set_val_eq, hlw', hlw, Option.map_some, Option.getD_some, i1_post,
          List.length_singleton, ite_true]
      · simp [rowLen, hj, List.getElem?_set_ne (Ne.symm hj)]
    · by_cases hj : j = w.val
      · subst hj
        simp only [row, rowLen, Array.set_val_eq, hlw', haw', hlw, haw, Option.map_some,
          Option.getD_some, i1_post, a1_post, take_set_succ _ _ _ ha, List.map_append,
          List.map_cons, List.map_nil, ite_true]
      · simp [row, rowLen, hj, List.getElem?_set_ne (Ne.symm hj)]
  exact exists_of_spec h

/-- **`WordWindows::new`**: no window for any word. -/
theorem new_spec (N M : Std.Usize) :
    ∃ t, keccak.WordWindows.new N M = ok t ∧ ∀ j, rowLen t j = 0 := by
  obtain ⟨a, ha, -⟩ := Keccak256Proofs.array_repeat M keccak.Window.Insts.CoreCloneClone
    (fun _ ↦ rfl) ⟨0#usize, 0#usize, 0#usize, 0#usize⟩
  obtain ⟨a1, ha1, -⟩ := Keccak256Proofs.array_repeat N
    (core.Array.Insts.CoreCloneClone M keccak.Window.Insts.CoreCloneClone)
    (Keccak256Proofs.array_clone _ fun _ ↦ rfl) a
  obtain ⟨a2, ha2, ha2v⟩ := Keccak256Proofs.array_repeat N core.Usize.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#usize
  unfold keccak.WordWindows.new
  rust_steps [window_spec 0#usize 0#usize 0#usize 0#usize, ha, ha1, ha2]
  refine ⟨_, rfl, fun j ↦ ?_⟩
  simp only [rowLen, ha2v, List.getElem?_replicate]
  split_ifs <;> rfl

/-- **`WordWindows::get`**: word `w`'s windows. `hw` says there is such a word, `hlen` that it has
no more windows than its array holds (a table `Filled` up to past `w` has). -/
theorem get_spec (t : keccak.WordWindows N M) (w : Std.Usize) (hw : w.val < N.val)
    (hlen : rowLen t w.val ≤ M.val) :
    ∃ s, keccak.WordWindows.get t w = ok s ∧ s.val.map toWindow = row t w.val := by
  have h : keccak.WordWindows.get t w ⦃ s => s.val.map toWindow = row t w.val ⦄ := by
    unfold keccak.WordWindows.get
    have hl : t.len.val.length = N.val := t.len.property
    have hwl : t.windows.val.length = N.val := t.windows.property
    step*
    have hlw : t.len.val[w.val]? = some i := by rw [i_post1]; exact List.getElem?_eq_getElem _
    have haw : t.windows.val[w.val]? = some a := by rw [a_post1]; exact List.getElem?_eq_getElem _
    simp only [rowLen, hlw, Option.map_some, Option.getD_some] at hlen
    obtain ⟨s, hs, hsv⟩ := Keccak256Proofs.Hasher.array_index_to a i hlen
    rw [hs]
    refine (WP.spec_ok _).2 ?_
    simp only [hsv, row, rowLen, hlw, haw, Option.map_some, Option.getD_some]
  exact exists_of_spec h

theorem push_all_body (t : keccak.WordWindows N M) (w : Std.Usize)
    (wins : Array (core.option.Option keccak.Window) 2#usize) (k : Std.Usize)
    (o : Option keccak.Window) (ho : wins.val[k.val]? = some o) (hw : w.val < N.val)
    (hlen : rowLen t w.val < M.val) :
    ∃ t' k', keccak.WordWindows.push_all_loop.body w wins t k = ok (.cont (t', k')) ∧
      k'.val = k.val + 1 ∧ Pushed t t' w.val (o.toList.map toWindow) := by
  have hk : k.val < 2 := by
    have := (List.getElem?_eq_some_iff.1 ho).1
    simpa using this
  have hidx : Array.index_usize wins k = ok o := by
    have h : Array.index_usize wins k ⦃ x => x = o ⦄ := by
      step*
      rw [List.getElem?_eq_getElem x_post] at ho
      exact x_post1.trans (Option.some.inj ho)
    obtain ⟨x, hx, rfl⟩ := exists_of_spec h
    exact hx
  obtain ⟨k', hk', hk'v⟩ := Multilinear.usize_add k 1#usize (by scalar_tac)
  have hlt : k < wins.to_slice.len := by scalar_tac
  have hhead : ∀ t' : keccak.WordWindows N M,
      (match (motive := Option keccak.Window → RustM (keccak.WordWindows N M)) o with
        | core.option.Option.None => ok t
        | core.option.Option.Some win => keccak.WordWindows.push t w win) = ok t' →
      keccak.WordWindows.push_all_loop.body w wins t k = ok (.cont (t', k')) := by
    intro t' ht'
    unfold keccak.WordWindows.push_all_loop.body
    refine (bind_of_eq (v := wins.to_slice) rfl _).trans
      ((bind_of_eq (Library.slice_len _) _).trans ?_)
    rw [ite_eq_left hlt]
    exact (bind_of_eq hidx _).trans ((bind_of_eq ht' _).trans ((bind_of_eq hk' _).trans rfl))
  cases o with
  | none => exact ⟨t, k', hhead t rfl, hk'v, Pushed.refl t _⟩
  | some win =>
    obtain ⟨t', ht', hp⟩ := push_spec t w win hw hlen
    exact ⟨t', k', hhead t' ht', hk'v, hp⟩

theorem push_all_done (t : keccak.WordWindows N M) (w : Std.Usize)
    (wins : Array (core.option.Option keccak.Window) 2#usize) (k : Std.Usize) (hk : 2 ≤ k.val) :
    keccak.WordWindows.push_all_loop t w wins k = ok t := by
  have h : keccak.WordWindows.push_all_loop.body w wins t k = ok (.done t) := by
    unfold keccak.WordWindows.push_all_loop.body
    refine (bind_of_eq (v := wins.to_slice) rfl _).trans
      ((bind_of_eq (Library.slice_len _) _).trans ?_)
    rw [ite_eq_right (by scalar_tac)]
  exact loop_done _ (t, k) t h

/-- **`WordWindows::push_all`**: the windows the array holds, in order, added to word `w`'s. `hw`
says there is such a word, `hlen` that its array has room for two more. -/
theorem push_all_spec (t : keccak.WordWindows N M) (w : Std.Usize)
    (wins : Array (core.option.Option keccak.Window) 2#usize) (hw : w.val < N.val)
    (hlen : rowLen t w.val + 2 ≤ M.val) :
    ∃ t', keccak.WordWindows.push_all t w wins = ok t' ∧ Pushed t t' w.val (someWindows wins) := by
  obtain ⟨o0, o1, hwins⟩ := List.length_eq_two.1 wins.property
  obtain ⟨t1, k1, hb1, hk1, hp1⟩ := push_all_body t w wins 0#usize o0 (by simp [hwins]) hw
    (by omega)
  have hl1 : rowLen t1 w.val ≤ rowLen t w.val + 1 := by
    rw [hp1.1, ite_eq_left rfl]
    cases o0 <;> simp
  obtain ⟨t2, k2, hb2, hk2, hp2⟩ := push_all_body t1 w wins k1 o1 (by simp [hwins, hk1]) hw
    (by omega)
  refine ⟨t2, ?_, ?_⟩
  · unfold keccak.WordWindows.push_all keccak.WordWindows.push_all_loop
    refine (loop_cont _ (t, 0#usize) (t1, k1) hb1).trans
      ((loop_cont _ (t1, k1) (t2, k2) hb2).trans ?_)
    exact push_all_done t2 w wins k2 (by scalar_tac)
  · have := hp1.trans hp2
    have hs : someWindows wins = o0.toList.map toWindow ++ o1.toList.map toWindow := by
      rw [someWindows, hwins]
      cases o0 <;> cases o1 <;> rfl
    rwa [hs]

/-- A table built a word at a time, at word `n`: each word before has the windows `L` gives it,
no more than its array holds, and no word from `n` on has any. -/
def Filled (t : keccak.WordWindows N M) (n : ℕ) (L : ℕ → List Window) : Prop :=
  (∀ j < n, row t j = L j ∧ rowLen t j ≤ M.val) ∧ ∀ j, n ≤ j → rowLen t j = 0

theorem row_of_rowLen {t : keccak.WordWindows N M} {j : ℕ} (h : rowLen t j = 0) : row t j = [] := by
  rw [row, h]
  cases t.windows.val[j]? <;> simp

theorem Filled.zero {t : keccak.WordWindows N M} (h : ∀ j, rowLen t j = 0) (L : ℕ → List Window) :
    Filled t 0 L :=
  ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun j _ ↦ h j⟩

/-- The table once word `n`'s windows are pushed. -/
theorem Filled.step {t t' : keccak.WordWindows N M} {n : ℕ} {L : ℕ → List Window}
    (h : Filled t n L) (hp : Pushed t t' n (L n)) (hlen : (L n).length ≤ M.val) :
    Filled t' (n + 1) L := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hp.1 j, hp.2 j]
    by_cases hjn : j = n
    · subst hjn
      rw [ite_eq_left rfl, ite_eq_left rfl, row_of_rowLen (h.2 j le_rfl), h.2 j le_rfl]
      exact ⟨rfl, by omega⟩
    · rw [ite_eq_right hjn, ite_eq_right hjn]
      exact h.1 j (by omega)
  · rw [hp.1 j, ite_eq_right (by omega)]
    exact h.2 j (by omega)

end VerifierProofs.KeccakGkr
