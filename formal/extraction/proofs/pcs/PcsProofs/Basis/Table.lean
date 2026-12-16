import PcsProofs.Basis.Lib

/-!
# `stack_open::basis::table`

The table of a list of factors: a factor is what a weight does to one bit of the index, the pair
of its values where the bit is 0 and where it is 1, and the table's entry `x` is the product of
the factors at the bits of `x` (`tableL`, `tableL_getD`). The Rust builds it a factor at a time,
the entries so far times the factor's first value and then times its second.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open stable_pcs

namespace PcsProofs.Basis

attribute [local instance] VerifierProofs.Multilinear.E.commRing

/-! ## The table of a list of factors -/

/-- The table of a list of factors: a factor doubles it, the entries times the factor's value at
0, then the entries times its value at 1. -/
def tableL (fs : List (E × E)) : List E :=
  fs.foldl (fun out f ↦ out.map (· * f.1) ++ out.map (· * f.2)) [1]

/-- A factor's value at a bit. -/
def facAt (f : E × E) (b : Bool) : E := if b then f.2 else f.1

theorem tableL_nil : tableL [] = [1] := rfl

theorem tableL_snoc (fs : List (E × E)) (f : E × E) :
    tableL (fs ++ [f]) = (tableL fs).map (· * f.1) ++ (tableL fs).map (· * f.2) := by
  simp [tableL]

theorem tableL_length (fs : List (E × E)) : (tableL fs).length = 2 ^ fs.length := by
  induction fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton fs f ih =>
    rw [tableL_snoc, List.length_append, List.length_map, List.length_map, ih, List.length_append,
      List.length_singleton, pow_succ]
    omega

/-- Bit `n` of an index below `2^(n+1)`. -/
theorem testBit_top (n x : ℕ) (hx : x < 2 * 2 ^ n) : x.testBit n = decide (2 ^ n ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  by_cases h : 2 ^ n ≤ x
  · have : x / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [this, h]
  · have : x / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, h]

/-- A doubled table, entry by entry. -/
theorem double_getD (T : List E) (a b : E) (n x : ℕ) (hT : T.length = 2 ^ n) (hx : x < 2 * 2 ^ n) :
    (T.map (· * a) ++ T.map (· * b)).getD x 0 =
      T.getD (x % 2 ^ n) 0 * facAt (a, b) (x.testBit n) := by
  rw [testBit_top n x hx]
  by_cases h : 2 ^ n ≤ x
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hT]; exact h), List.length_map, hT,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have hlt : x - 2 ^ n < T.length := by omega
    simp [facAt, h, List.getElem?_eq_getElem hlt]
  · have hlt : x < T.length := by omega
    rw [List.getD_append _ _ _ _ (by rw [List.length_map]; exact hlt), Nat.mod_eq_of_lt (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    simp [facAt, h, List.getElem?_eq_getElem hlt]

/-- **Entry `x` of a table is the product of the factors at the bits of `x`.** -/
theorem tableL_getD (fs : List (E × E)) : ∀ x, x < 2 ^ fs.length →
    (tableL fs).getD x 0 =
      ((List.range fs.length).map fun i ↦ facAt (fs.getD i (0, 0)) (x.testBit i)).prod := by
  induction fs using List.reverseRecOn with
  | nil =>
    intro x hx
    obtain rfl : x = 0 := by simpa using hx
    rfl
  | append_singleton fs f ih =>
    intro x hx
    rw [List.length_append, List.length_singleton, pow_succ] at hx
    rw [tableL_snoc, List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton,
      double_getD _ _ _ fs.length x (tableL_length fs) (by omega),
      ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)), List.getD_append_right _ _ _ _ (Nat.le_refl _),
      Nat.sub_self]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    have hi' : i < fs.length := List.mem_range.1 hi
    rw [List.getD_append _ _ _ _ hi', Nat.testBit_mod_two_pow]
    simp [hi']

/-! ## The Rust -/

/-- The factor a Rust pair stands for. -/
def fac (a : Array F192 2#usize) : E × E := ((es a.val).getD 0 0, (es a.val).getD 1 0)

/-- The factors a Rust list of pairs stands for. -/
def facs (l : List (Array F192 2#usize)) : List (E × E) := l.map fac

/-- A Rust pair is its two values. -/
theorem es_pair (a : Array F192 2#usize) : es a.val = [(fac a).1, (fac a).2] := by
  have hl : a.val.length = 2 := a.property
  have h0 : a.val = [a.val[0], a.val[1]] := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  rw [fac, h0]
  rfl

/-- A factor's value at a bit, as an entry of the Rust pair. -/
theorem facAt_fac (a : Array F192 2#usize) (b : Bool) :
    facAt (fac a) b = (es a.val).getD (if b then 1 else 0) 0 := by
  rw [es_pair]
  cases b <;> rfl

/-- **`table`'s first inner loop**: the entries so far times a value, after `next`. -/
theorem scale_loop (out next : alloc.vec.Vec F192) (c : F192) (e : Std.Usize)
    (he : e.val = out.length) (hroom : next.length + out.length ≤ Usize.max) :
    ∃ v, stack_open.basis.table_loop0_loop0 { start := 0#usize, «end» := e } out c next = ok v ∧
      es v.val = es next.val ++ (es out.val).map (· * toE c) := by
  unfold stack_open.basis.table_loop0_loop0
  refine VerifierProofs.Loops.range_loop _ e
    (fun i acc ↦ es acc.val = es next.val ++ ((es out.val).take i).map (· * toE c)) _ ?_ ?_
    0#usize next (by scalar_tac) (by simp)
  · rintro i acc hi hinv
    refine ⟨acc, ?_, ?_⟩
    · simp only [stack_open.basis.table_loop0_loop0.body,
        Keccak256Proofs.range_next_ge i e hi.ge, Aeneas.Std.bind_ok]
      rfl
    · rw [hinv, hi, he, List.take_of_length_le (by simp [es])]
  · rintro i acc hi hinv
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.vec_index out i (by omega)
    obtain ⟨f1, hf1, hf1v⟩ := Field.mul_spec f c
    have hlen : acc.val.length = next.val.length + i.val := by
      have := congrArg List.length hinv
      simp only [es, List.length_map, List.length_append, List.length_take] at this
      have ho : out.val.length = out.length := rfl
      omega
    obtain ⟨v', hv', hv'v⟩ := VerifierProofs.Loops.vec_push acc f1 (by
      show acc.val.length < _
      have hn : next.val.length = next.length := rfl
      omega)
    refine ⟨i', v', hi', ?_, ?_⟩
    · simp only [stack_open.basis.table_loop0_loop0.body, hnext, Aeneas.Std.bind_ok]
      exact (Keccak256Proofs.bind_of_eq hf _).trans ((Keccak256Proofs.bind_of_eq hf1 _).trans
        ((Keccak256Proofs.bind_of_eq hv' _).trans rfl))
    · rw [hv'v, hi', List.take_add_one]
      simp only [es, List.map_append, List.map_take, List.map_map, List.getElem?_map, hfv,
        Option.map_some, Option.toList_some, List.map_cons, List.map_nil, hf1v] at hinv ⊢
      rw [hinv, List.append_assoc]

/-- `table`'s second inner loop is its first. -/
theorem scale_loop' (out next : alloc.vec.Vec F192) (c : F192) (e : Std.Usize)
    (he : e.val = out.length) (hroom : next.length + out.length ≤ Usize.max) :
    ∃ v, stack_open.basis.table_loop0_loop1 { start := 0#usize, «end» := e } out c next = ok v ∧
      es v.val = es next.val ++ (es out.val).map (· * toE c) :=
  scale_loop out next c e he hroom

/-- **`table` is the table of its factors.** -/
theorem table_eq (factors : Slice (Array F192 2#usize)) (h : 2 ^ factors.length ≤ Usize.max) :
    ∃ v, stack_open.basis.table factors = ok v ∧ es v.val = tableL (facs factors.val) := by
  unfold stack_open.basis.table
  rust_steps [Field.one_eq, rfl, VerifierProofs.Whir.into_vec_ok _,
    VerifierProofs.Library.slice_into_iter factors]
  unfold stack_open.basis.table_loop0
  refine VerifierProofs.Loops.list_loop _
    (fun (it : core.slice.iter.Iter (Array F192 2#usize)) xs ↦ it.val = xs)
    (fun xs (acc : alloc.vec.Vec F192) ↦ ∃ pre, pre ++ xs = factors.val ∧
      es acc.val = tableL (facs pre)) _ ?_ ?_ factors.val _ _ rfl ⟨[], rfl, ?_⟩
  · rintro it acc hit ⟨pre, hpre, hacc⟩
    refine ⟨acc, ?_, ?_⟩
    · unfold stack_open.basis.table_loop0.body
      rust_run [VerifierProofs.Library.iter_next_nil it hit]
    · rw [hacc, ← hpre, List.append_nil]
  · rintro it a xs acc hit ⟨pre, hpre, hacc⟩
    obtain ⟨it', hit', hit'v⟩ := VerifierProofs.Library.iter_next_cons it a xs hit
    have hplen : pre.length < factors.length := by
      have := congrArg List.length hpre
      simp only [List.length_append, List.length_cons] at this
      have hf : factors.val.length = factors.length := rfl
      omega
    have hlen : acc.val.length = 2 ^ pre.length := by
      have := congrArg List.length hacc
      simpa [es, facs, tableL_length] using this
    have hpow : 2 * 2 ^ pre.length ≤ 2 ^ factors.length := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) hplen
    obtain ⟨lo, hlo, hlov⟩ := VerifierProofs.Layout.array_index a 0#usize (by simp)
    obtain ⟨hi, hhi, hhiv⟩ := VerifierProofs.Layout.array_index a 1#usize (by simp)
    obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Multilinear.usize_mul 2#usize (Slice.len acc) (by
      show 2 * acc.val.length ≤ _
      omega)
    obtain ⟨n1, hn1, hn1v⟩ := scale_loop acc (Slice.new F192) lo (Slice.len acc) rfl (by
      show 0 + acc.val.length ≤ _
      omega)
    obtain ⟨n2, hn2, hn2v⟩ := scale_loop' acc n1 hi (Slice.len acc) rfl (by
      have : n1.val.length = acc.val.length := by
        simpa [es] using congrArg List.length hn1v
      show n1.val.length + acc.val.length ≤ _
      omega)
    refine ⟨it', n2, ?_, hit'v, pre ++ [a], by rw [List.append_assoc, ← hpre]; rfl, ?_⟩
    · unfold stack_open.basis.table_loop0.body
      rust_run [hit', hlo, hhi, VerifierProofs.Library.vec_len acc, hi1,
        VerifierProofs.Whir.with_capacity_ok F192 i1, hn1, VerifierProofs.Library.vec_len acc, hn2]
    · have hlov' : a.val[0]? = some lo := hlov
      have hhiv' : a.val[1]? = some hi := hhiv
      have hfac : fac a = (toE lo, toE hi) := by
        simp only [fac, es, List.getD_eq_getElem?_getD, List.getElem?_map, hlov', hhiv',
          Option.map_some, Option.getD_some]
      rw [hn2v, hn1v, facs, List.map_append, List.map_singleton, tableL_snoc, ← facs, ← hacc, hfac]
      rfl
  · rfl

end PcsProofs.Basis
