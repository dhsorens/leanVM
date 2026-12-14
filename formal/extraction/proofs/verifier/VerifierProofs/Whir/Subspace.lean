import VerifierProofs.Whir.Defs

/-!
# The subspace polynomials and the novel basis

`subspace_roots`, `Subspace::new`, `Subspace::at`, `novel_basis`, `novel_eval` and
`induced_weight` of `crates/verifier/src/whir.rs` against the statement's `subspaceRoots`,
`subspaceAt`, `novelBasis`, `novelEval` and `inducedWeight`
(`formal/Statement/Verifier/Whir.lean`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Whir

/-- A query position as a `K` word: the Rust's `K(query)` is the statement's `K.ofBits query`. -/
theorem toK_ofBits (q : Std.U64) : toK q = K.ofBits q.val := by
  unfold toK lane K.ofBits
  congr 1
  apply UInt64.toBitVec_inj.mp
  show q.bv = BitVec.ofNat 64 q.bv.toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `1u64 << s` for `s < 64`. -/
theorem u64_shl_one (s : Std.Usize) (hs : s.val < 64) :
    ∃ z : Std.U64, 1#u64 <<< s = ok z ∧ z.val = 2 ^ s.val := by
  have hlt : s.val < UScalarTy.U64.numBits := hs
  refine ⟨⟨(1#u64).bv <<< s.val⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hlt,
      ↓reduceIte]
  · show ((1#u64).bv <<< s.val).toNat = 2 ^ s.val
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    show 1 * 2 ^ s.val % 2 ^ 64 = 2 ^ s.val
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hs)

/-- `v.remove(0)` on a vector with a first entry: that entry, and the rest. -/
theorem vec_remove_zero {T : Type} (v : Slice T) (x : T) (xs : List T) (h : v.val = x :: xs) :
    ∃ r : Slice T,
      alloc.vec.Vec.remove (v : alloc.vec.Vec T) 0#usize = ok (x, r) ∧ r.val = xs := by
  simp [alloc.vec.Vec.remove, rust_primitives.sequence.seq_remove, h]
  exact ⟨_, rfl, Keccak256Proofs.slice_from_val _ _⟩

/-- The inner loop of `subspace_roots`: every entry `v` of the layer becomes `v² + root·v`. -/
theorem roots_inner (root : field.K) (layer : Slice field.K) :
    ∃ l' : Slice field.K,
      whir.subspace_roots_loop0_loop0 { start := 0#usize, «end» := Slice.len layer }
        (layer : alloc.vec.Vec field.K) root = ok (l' : alloc.vec.Vec field.K) ∧
      l'.val.map toK = (layer.val.map toK).map fun v ↦ v * v + toK root * v := by
  unfold whir.subspace_roots_loop0_loop0
  generalize hC : layer.val.map toK = C
  have hCl : C.length = layer.val.length := by rw [← hC, List.length_map]
  have he : (Slice.len layer).val = layer.val.length := by simp
  refine Loops.range_loop (β := alloc.vec.Vec field.K) _ (Slice.len layer)
    (fun i (o : Slice field.K) ↦ o.val.length = layer.val.length ∧
      o.val.map toK = (C.map fun v ↦ v * v + toK root * v).take i ++ C.drop i) _ ?_ ?_ 0#usize
    layer (by simp) ⟨rfl, by simp [hC]⟩
  · rintro i o hi ⟨hl, h1⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [h1, hi, he, List.take_of_length_le (by simp [hCl]), List.drop_of_length_le hCl.le,
      List.append_nil]
  · rintro i o hi ⟨hl, h1⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨k, hk, hkv⟩ := Library.vec_index o i (by show i.val < o.val.length; omega)
    have hCk : C[i.val]? = some (toK k) := by
      have := congrArg (fun l ↦ l[i.val]?) h1
      simp only [List.getElem?_map, hkv, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by simp; omega) le_rfl]
    obtain ⟨k1, hk1, hk1v⟩ := K.square_spec k
    obtain ⟨k2, hk2, hk2v⟩ := K.mul_spec root k
    obtain ⟨k3, hk3, hk3v⟩ := K.add_spec k1 k2
    obtain ⟨x, back, hback, -, hbackv⟩ := Library.vec_index_mut o i (by
      show i.val < o.val.length; omega)
    refine ⟨i', back k3, hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans ((bind_of_eq hk1 _).trans
        ((bind_of_eq hk2 _).trans ((bind_of_eq hk3 _).trans ((bind_of_eq hback _).trans rfl)))))
    · show (back k3 : Slice field.K).val.length = _
      rw [hbackv]; simpa using hl
    · show (back k3 : Slice field.K).val.map toK = _
      rw [hbackv, List.map_set, h1, hi']
      refine Library.set_take_drop _ _ _ _ ?_ (by omega)
      rw [List.getElem?_map, hCk, hk3v, hk1v, hk2v]
      rfl

/-- The outer loop of `subspace_roots`: the statement's `subspaceRootsAux` appended to the roots.
The layer holds a value for each round left, so `remove(0)` never meets an empty one. -/
theorem roots_outer (log_n : Std.Usize) (roots layer : Slice field.K) (pre : List field.K)
    (last : field.K) (hroots : roots.val = pre ++ [last]) (hlayer : log_n.val ≤ layer.val.length)
    (hmax : roots.val.length + log_n.val ≤ Usize.max) :
    ∃ r : Slice field.K,
      whir.subspace_roots_loop0 { start := 0#usize, «end» := log_n }
        (roots : alloc.vec.Vec field.K) (layer : alloc.vec.Vec field.K) =
          ok (r : alloc.vec.Vec field.K) ∧
      r.val.map toK =
        roots.val.map toK ++ subspaceRootsAux log_n.val (toK last) (layer.val.map toK) := by
  unfold whir.subspace_roots_loop0
  generalize hT :
    roots.val.map toK ++ subspaceRootsAux log_n.val (toK last) (layer.val.map toK) = T
  refine Loops.range_loop (β := alloc.vec.Vec field.K × alloc.vec.Vec field.K) _ log_n
    (fun i (s : Slice field.K × Slice field.K) ↦ ∃ pre last, s.1.val = pre ++ [last] ∧
      log_n.val - i ≤ s.2.val.length ∧ s.1.val.length + (log_n.val - i) ≤ Usize.max ∧
      s.1.val.map toK ++ subspaceRootsAux (log_n.val - i) (toK last) (s.2.val.map toK) = T)
    (fun r : Slice field.K ↦ r.val.map toK = T) ?_ ?_ 0#usize (roots, layer) (by simp)
    ⟨pre, last, hroots, hlayer, hmax, hT⟩
  · rintro i ⟨rs, ly⟩ hi ⟨pre, last, -, -, -, h⟩
    refine ⟨rs, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [hi, Nat.sub_self, subspaceRootsAux, List.append_nil] at h
    exact h
  · rintro i ⟨rs, ly⟩ hi ⟨pre, last, hrs, hly, hmax, h⟩
    simp only at hrs hly hmax h
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hrl : (Slice.len rs).val = pre.length + 1 := by simp [hrs]
    obtain ⟨i1, hi1, hi1v⟩ := Field.usize_sub (Slice.len rs) 1#usize (by
      show 1 ≤ (Slice.len rs).val; omega)
    have hi1v' : i1.val = pre.length := by rw [hi1v, hrl]; rfl
    obtain ⟨root, hroot, hrootv⟩ := Library.vec_index rs i1 (by
      show i1.val < rs.val.length; rw [hrs]; simp [hi1v'])
    have hrl : root = last := by
      rw [hrs, hi1v'] at hrootv
      simpa using hrootv.symm
    subst hrl
    obtain ⟨l1, hl1, hl1v⟩ := roots_inner root ly
    obtain ⟨k, rest, hl1c⟩ : ∃ k rest, l1.val = k :: rest := by
      have : l1.val.length = ly.val.length := by
        simpa using congrArg List.length hl1v
      cases hc : l1.val with
      | nil => rw [hc, List.length_nil] at this; omega
      | cons k rest => exact ⟨k, rest, rfl⟩
    obtain ⟨l2, hl2, hl2v⟩ := vec_remove_zero l1 k rest hl1c
    obtain ⟨rs1, hrs1, hrs1v⟩ := Loops.vec_push rs k (by
      show rs.val.length < Usize.max; omega)
    have hlen : rest.length + 1 = ly.val.length := by
      have := congrArg List.length hl1v
      rw [hl1c] at this
      simpa using this
    refine ⟨i', (rs1, l2), hi', ?_, pre ++ [root], k, ?_, ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len rs) _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq hroot _).trans
        ((bind_of_eq (Library.vec_len ly) _).trans ((bind_of_eq hl1 _).trans
        ((bind_of_eq hl2 _).trans ((bind_of_eq hrs1 _).trans rfl)))))))
    · show rs1.val = _
      rw [hrs1v, hrs]
    · show log_n.val - i'.val ≤ l2.val.length
      rw [hl2v]; omega
    · show rs1.val.length + (log_n.val - i'.val) ≤ Usize.max
      rw [hrs1v, List.length_append, List.length_singleton]; omega
    · show rs1.val.map toK ++ subspaceRootsAux (log_n.val - i'.val) (toK k) (l2.val.map toK) = T
      rw [← h, show log_n.val - i.val = (log_n.val - i'.val) + 1 by omega, subspaceRootsAux,
        ← hl1v, hl1c, hrs1v, hl2v]
      simp

/-- `Vec::with_capacity`: the empty vector. -/
theorem with_capacity_ok (T : Type) (n : Std.Usize) :
    alloc.vec.Vec.with_capacity T n = ok (Slice.new T) := by
  unfold alloc.vec.Vec.with_capacity alloc.vec.Vec.new rust_primitives.sequence.seq_empty
  exact Aeneas.Std.bind_ok _ _

/-- A list zipped with its image is the list of its items with their images. -/
theorem zip_map_self {α β : Type} (f : α → β) (l : List α) :
    l.zip (l.map f) = l.map fun a ↦ (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- `into_vec` of a boxed slice: the same items. -/
theorem into_vec_ok {T : Type} (s : Slice T) : alloc.slice.Slice.into_vec s = ok s :=
  bind_of_eq (v := s) rfl _

/-- **`subspace_roots`**: the statement's `subspaceRoots`. The Rust computes `1u64 << i` for
`i ≤ log_n`. -/
theorem subspace_roots_spec (log_n : Std.Usize) (h : log_n.val < 64) :
    ∃ v, whir.subspace_roots log_n = ok v ∧ v.val.map toK = subspaceRoots log_n.val := by
  have hmax : 65 ≤ Usize.max := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := Field.usize_add log_n 1#usize (by
    show log_n.val + 1 ≤ Usize.max; omega)
  have hiv' : i.val = log_n.val + 1 := hiv
  obtain ⟨layer, hlayer, hall⟩ := Library.collect_map
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
    whir.subspace_roots.closure.Insts.CoreOpsFunctionFnMutTupleUsizeK ()
    Library.rangeRep (fun a x ↦ x.val = a) (fun it h ↦ ⟨it, Library.rangeRep_nil it h⟩)
    Library.rangeRep_cons (fun a (y : field.K) ↦ toK y = K.ofBits (2 ^ a))
    (List.range' 1 log_n.val) { start := 1#usize, «end» := i } (by simp [Library.rangeRep, hiv'])
    (fun a ha x hx ↦ by
      have : a < 64 := by
        simp only [List.mem_range'_1] at ha
        omega
      subst hx
      obtain ⟨z, hz, hzv⟩ := u64_shl_one x this
      exact ⟨z, (bind_of_eq hz _).trans rfl, by rw [toK_ofBits, hzv]⟩)
    (by simp only [List.length_range']; omega)
  have hlen : layer.val.length = log_n.val := by simpa using hall.length_eq.symm
  obtain ⟨r, hr, hrv⟩ := roots_outer log_n
    (Std.Array.to_slice (Array.make 1#usize [ field.K.ONE ] : Array field.K 1#usize)) layer []
    field.K.ONE rfl hlen.ge (by
      show 1 + log_n.val ≤ Usize.max; omega)
  refine ⟨r, ?_, ?_⟩
  · unfold whir.subspace_roots
    exact (bind_of_eq (v := Std.Array.to_slice (Array.make 1#usize [ field.K.ONE ] :
      Array field.K 1#usize)) rfl _).trans ((bind_of_eq (into_vec_ok _) _).trans
      ((bind_of_eq hi _).trans ((bind_of_eq (v := (⟨{ start := 1#usize, «end» := i }, ()⟩ :
        core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) Unit)) rfl _).trans
      ((bind_of_eq hlayer _).trans hr))))
  · rw [hrv, Library.forall₂_map (fun a ↦ K.ofBits (2 ^ a)) toK _ _ hall, subspaceRoots,
      List.range'_eq_map_range, List.map_map]
    show [toK field.K.ONE] ++ _ = _
    rw [K.ONE_spec]
    simp [Function.comp_def, Nat.add_comm]

/-- **`Subspace::new`**: the roots and their inverses. -/
theorem Subspace.new_spec (mu : Std.Usize) (h : mu.val < 64) :
    ∃ s, whir.Subspace.new mu = ok s ∧ Subspace.Rep s mu.val := by
  obtain ⟨roots, hroots, hrv⟩ := subspace_roots_spec mu h
  obtain ⟨inv, hinv, hall⟩ := Library.collect_map
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT field.K)
    whir.Subspace.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0KK ()
    Library.sliceRep (fun a x ↦ x = a) (fun it h ↦ ⟨it, Library.sliceRep_nil it h⟩)
    (fun it a rest h ↦ by
      obtain ⟨it', h1, h2⟩ := Library.sliceRep_cons it a rest h
      exact ⟨a, it', h1, rfl, h2⟩)
    (fun a (y : field.K) ↦ toK y = (toK a)⁻¹) roots.val roots rfl
    (fun a _ x hx ↦ by
      subst hx
      obtain ⟨c, hc, hcv⟩ := K.inv_spec x
      exact ⟨c, (bind_of_eq hc _).trans rfl, hcv⟩)
    roots.property
  refine ⟨{ roots := roots, inverses := inv }, ?_, hrv, ?_⟩
  · unfold whir.Subspace.new
    exact (bind_of_eq hroots _).trans ((bind_of_eq (Library.vec_deref roots) _).trans
      ((bind_of_eq (Library.slice_iter roots) _).trans
      ((bind_of_eq (v := ({ iter := roots, f := () } :
        core.iter.adapters.map.Map (core.slice.iter.Iter field.K) Unit)) rfl _).trans
      ((bind_of_eq hinv _).trans rfl))))
  · show inv.val.map toK = _
    rw [Library.forall₂_map (fun a ↦ (toK a)⁻¹) toK _ _ hall, ← hrv, List.map_map]
    rfl

/-- The loop of `Subspace::at` over roots and inverses of one length: the statement's
`subspaceAtAux` on their pairs. -/
theorem at_loop_spec (roots inverses : Slice field.K)
    (hlen : inverses.val.length = roots.val.length) (x : field.K) (values : Slice field.K)
    (hvalues : values.val = []) :
    ∃ v : Slice field.K,
      whir.Subspace.at_loop { start := 0#usize, «end» := Slice.len roots }
        (roots : alloc.vec.Vec field.K) (inverses : alloc.vec.Vec field.K) x
        (values : alloc.vec.Vec field.K) = ok (v : alloc.vec.Vec field.K) ∧
      v.val.map toK =
        subspaceAtAux ((roots.val.map toK).zip (inverses.val.map toK)) (toK x) := by
  unfold whir.Subspace.at_loop
  generalize hL : (roots.val.map toK).zip (inverses.val.map toK) = L
  have hLl : L.length = roots.val.length := by simp [← hL, hlen]
  have he : (Slice.len roots).val = roots.val.length := by simp
  have hmax := roots.property
  refine Loops.range_loop (β := field.K × alloc.vec.Vec field.K) _ (Slice.len roots)
    (fun i (s : field.K × Slice field.K) ↦ s.2.val.length = i ∧
      s.2.val.map toK ++ subspaceAtAux (L.drop i) (toK s.1) = subspaceAtAux L (toK x))
    (fun r : Slice field.K ↦ r.val.map toK = subspaceAtAux L (toK x)) ?_ ?_ 0#usize (x, values)
    (by simp) ⟨by simp [hvalues], by simp [hvalues]⟩
  · rintro i ⟨basis, vs⟩ hi ⟨-, h⟩
    refine ⟨vs, (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_⟩
    rw [List.drop_of_length_le (by omega), subspaceAtAux, List.append_nil] at h
    exact h
  · rintro i ⟨basis, vs⟩ hi ⟨hvl, h⟩
    simp only at hvl h
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    obtain ⟨k, hk, hkv⟩ := Library.vec_index inverses i (by
      show i.val < inverses.val.length; omega)
    obtain ⟨k1, hk1, hk1v⟩ := K.mul_spec basis k
    obtain ⟨vs1, hvs1, hvs1v⟩ := Loops.vec_push vs k1 (by
      show vs.val.length < Usize.max
      have : roots.val.length ≤ Usize.max := hmax
      omega)
    obtain ⟨k2, hk2, hk2v⟩ := K.square_spec basis
    obtain ⟨k3, hk3, hk3v⟩ := Library.vec_index roots i (by
      show i.val < roots.val.length; omega)
    obtain ⟨k4, hk4, hk4v⟩ := K.mul_spec k3 basis
    obtain ⟨b1, hb1, hb1v⟩ := K.add_spec k2 k4
    have hLi : L[i.val]? = some (toK k3, toK k) := by
      rw [← hL, List.getElem?_zip_eq_some]
      simp [hk3v, hkv]
    obtain ⟨hiL, hLi'⟩ := List.getElem?_eq_some_iff.mp hLi
    refine ⟨i', (b1, vs1), hi', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans ((bind_of_eq hk1 _).trans
        ((bind_of_eq hvs1 _).trans ((bind_of_eq hk2 _).trans ((bind_of_eq hk3 _).trans
        ((bind_of_eq hk4 _).trans ((bind_of_eq hb1 _).trans rfl)))))))
    · show vs1.val.length = i'.val
      rw [hvs1v, List.length_append, List.length_singleton, hvl, hi']
    · show vs1.val.map toK ++ subspaceAtAux (L.drop i'.val) (toK b1) = _
      rw [← h, List.drop_eq_getElem_cons hiL, hLi', subspaceAtAux, hvs1v, hi', hb1v, hk2v,
        hk4v]
      simp [hk1v]

/-- **`Subspace::at`**: the statement's `subspaceAt`. -/
theorem Subspace.at_spec (s : whir.Subspace) (mu : Nat) (x : field.K) (h : Subspace.Rep s mu) :
    ∃ v, whir.Subspace.at s x = ok v ∧ v.val.map toK = subspaceAt mu (toK x) := by
  obtain ⟨hroots, hinv⟩ := h
  have hlen : s.inverses.val.length = s.roots.val.length := by
    have h1 := congrArg List.length hroots
    have h2 := congrArg List.length hinv
    simp only [List.length_map] at h1 h2
    omega
  obtain ⟨v, hv, hvv⟩ := at_loop_spec s.roots s.inverses hlen x (Slice.new field.K) rfl
  refine ⟨v, ?_, ?_⟩
  · unfold whir.Subspace.at
    exact (bind_of_eq (Library.vec_len s.roots) _).trans
      ((bind_of_eq (with_capacity_ok field.K _) _).trans hv)
  · rw [hvv, hroots, hinv, subspaceAt, zip_map_self]

/-! ## The novel basis -/

/-- One doubling of `novel_basis`: the basis, then its entries times `what[i]`. -/
theorem basis_inner (what : Slice field.K) (i : Std.Usize) (w : field.K)
    (hw : what.val[i.val]? = some w) (basis : Slice field.K)
    (hmax : 2 * basis.val.length ≤ Usize.max) :
    ∃ b : Slice field.K,
      whir.novel_basis_loop0_loop0 { start := 0#usize, «end» := Slice.len basis } what
        (basis : alloc.vec.Vec field.K) i = ok (b : alloc.vec.Vec field.K) ∧
      b.val.map toK = basis.val.map toK ++ (basis.val.map toK).map (· * toK w) ∧
      b.val.length = 2 * basis.val.length := by
  unfold whir.novel_basis_loop0_loop0
  have he : (Slice.len basis).val = basis.val.length := by simp
  have hi : i.val < what.val.length := (List.getElem?_eq_some_iff.mp hw).1
  refine Loops.range_loop (β := alloc.vec.Vec field.K) _ (Slice.len basis)
    (fun c (o : Slice field.K) ↦ ∃ ext, o.val = basis.val ++ ext ∧ ext.length = c ∧
      ext.map toK = ((basis.val.map toK).take c).map (· * toK w))
    (fun b : Slice field.K ↦
      b.val.map toK = basis.val.map toK ++ (basis.val.map toK).map (· * toK w) ∧
      b.val.length = 2 * basis.val.length) ?_ ?_ 0#usize basis (by simp) ⟨[], by simp⟩
  · rintro c o hc ⟨ext, ho, hel, hext⟩
    refine ⟨o, (bind_of_eq (Keccak256Proofs.range_next_ge c _ hc.ge) _).trans rfl, ?_, ?_⟩
    · rw [ho, List.map_append, hext, hc, he, List.take_of_length_le (by simp)]
    · rw [ho, List.length_append, hel, hc, he]; omega
  · rintro c o hc ⟨ext, ho, hel, hext⟩
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    obtain ⟨k, hk, hkv⟩ := Library.vec_index o c (by
      show c.val < o.val.length; rw [ho, List.length_append]; omega)
    have hkb : basis.val[c.val]? = some k := by
      rw [ho, List.getElem?_append_left (by omega)] at hkv
      exact hkv
    obtain ⟨k1, hk1, hk1v⟩ := Library.slice_index what i hi
    have hk1w : k1 = w := Option.some.inj (hk1v.symm.trans hw)
    subst hk1w
    obtain ⟨k2, hk2, hk2v⟩ := K.mul_spec k k1
    obtain ⟨o1, ho1, ho1v⟩ := Loops.vec_push o k2 (by
      show o.val.length < Usize.max; rw [ho, List.length_append]; omega)
    refine ⟨c', o1, hc', ?_, ext ++ [k2], ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hk _).trans ((bind_of_eq hk1 _).trans
        ((bind_of_eq hk2 _).trans ((bind_of_eq ho1 _).trans rfl))))
    · show o1.val = _
      rw [ho1v, ho, List.append_assoc]
    · rw [List.length_append, List.length_singleton, hel, hc']
    · rw [List.map_append, hext, hc', List.take_add_one, List.getElem?_map, hkb, List.map_append]
      simp [hk2v]

/-- A round of the statement's `novelBasis`. -/
def basisStep (count : ℕ) (basis : List K) (value : K) : List K :=
  if count ≤ basis.length then basis else basis ++ basis.map (· * value)

/-- Once the basis has `count` entries the rounds left keep it. -/
theorem foldl_basisStep_of_le (count : ℕ) (l : List K) (basis : List K)
    (h : count ≤ basis.length) : l.foldl (basisStep count) basis = basis := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, basisStep, ite_eq_left h, ih]

/-- The loop of `novel_basis`: the statement's fold, of at least `count` entries. -/
theorem basis_outer (what : Slice field.K) (count : Std.Usize) (k : ℕ)
    (hk : k ≤ what.val.length) (hcount : count.val ≤ 2 ^ k) (hmax : 2 ^ k ≤ Usize.max)
    (one : Slice field.K) (hone : one.val = [field.K.ONE]) :
    ∃ b : Slice field.K,
      whir.novel_basis_loop0 what count (one : alloc.vec.Vec field.K) 0#usize =
        ok (b : alloc.vec.Vec field.K) ∧
      b.val.map toK = (what.val.map toK).foldl (basisStep count.val) [1] ∧
      count.val ≤ b.val.length := by
  unfold whir.novel_basis_loop0
  have hwl : (Slice.len what).val = what.val.length := by simp
  refine Keccak256Proofs.Hasher.loop_induct
    (fun x : alloc.vec.Vec field.K × Std.Usize ↦ whir.novel_basis_loop0.body what count x.1 x.2)
    (fun x ↦ x.2.val ≤ what.val.length ∧ (x.1 : Slice field.K).val.length = 2 ^ x.2.val ∧
      ((what.val.map toK).drop x.2.val).foldl (basisStep count.val)
        ((x.1 : Slice field.K).val.map toK) = (what.val.map toK).foldl (basisStep count.val) [1])
    (fun b : Slice field.K ↦
      b.val.map toK = (what.val.map toK).foldl (basisStep count.val) [1] ∧
      count.val ≤ b.val.length)
    (fun x ↦ what.val.length - x.2.val) ?_ (one, 0#usize)
    ⟨by simp, by simp [hone], by simp [hone, K.ONE_spec]⟩
  rintro ⟨b, i⟩ ⟨hi, hbl, hfold⟩
  simp only at hi hbl hfold
  have hlen : (Slice.len (b : Slice field.K)).val = b.val.length := by simp
  by_cases h1 : i.val < what.val.length
  · have h1' : i < Slice.len what := by scalar_tac
    by_cases h2 : b.val.length < count.val
    · have h2' : Slice.len (b : Slice field.K) < count := by scalar_tac
      have hik : i.val < k := by
        by_contra hge
        have : 2 ^ k ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpow : 2 ^ (i.val + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hik
      have hpow' : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      obtain ⟨b1, hb1, hb1v, hb1l⟩ := basis_inner what i (what.val[i.val]'h1)
        (List.getElem?_eq_getElem h1) b (by omega)
      obtain ⟨i3, hi3, hi3v⟩ := Field.usize_add i 1#usize (by
        show i.val + 1 ≤ Usize.max
        have := what.property
        scalar_tac)
      have hi3v' : i3.val = i.val + 1 := hi3v
      refine ⟨.cont (b1, i3), ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (bind_of_eq (Library.slice_len what) _).trans ((ite_eq_left h1').trans
          ((bind_of_eq (Library.vec_len b) _).trans ((ite_eq_left h2').trans
          ((bind_of_eq hb1 _).trans ((bind_of_eq hi3 _).trans rfl)))))
      · show i3.val ≤ what.val.length
        omega
      · show b1.val.length = 2 ^ i3.val
        rw [hb1l, hbl, hi3v', hpow']
      · show ((what.val.map toK).drop i3.val).foldl (basisStep count.val) (b1.val.map toK) = _
        have hstep : basisStep count.val (b.val.map toK) (toK (what.val[i.val]'h1)) =
            b1.val.map toK := by
          rw [basisStep, ite_eq_right (by simpa using h2), hb1v]
        rw [← hfold, List.drop_eq_getElem_cons (i := i.val) (by simpa using h1), List.foldl_cons,
          List.getElem_map, hstep, hi3v']
      · show what.val.length - i3.val < what.val.length - i.val
        omega
    · have h2' : ¬ Slice.len (b : Slice field.K) < count := by scalar_tac
      refine ⟨.done b, ?_, ?_, by omega⟩
      · exact (bind_of_eq (Library.slice_len what) _).trans ((ite_eq_left h1').trans
          ((bind_of_eq (Library.vec_len b) _).trans (ite_eq_right h2')))
      · rw [← hfold, foldl_basisStep_of_le _ _ _ (by simpa using h2)]
  · have h1' : ¬ i < Slice.len what := by scalar_tac
    refine ⟨.done b, (bind_of_eq (Library.slice_len what) _).trans (ite_eq_right h1'), ?_, ?_⟩
    · rw [← hfold, List.drop_of_length_le (by simp; omega), List.foldl_nil]
    · have : 2 ^ k ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- `novel_basis`, with the length of what it returns. -/
theorem novel_basis_full (what : Slice field.K) (count : Std.Usize)
    (h : ∃ k, k ≤ what.length ∧ count.val ≤ 2 ^ k ∧ 2 ^ k ≤ Usize.max) :
    ∃ v : Slice field.K, whir.novel_basis what count = ok (v : alloc.vec.Vec field.K) ∧
      v.val.map toK = novelBasis (what.val.map toK) count.val ∧ v.val.length = count.val := by
  obtain ⟨k, hk, hcount, hmax⟩ := h
  obtain ⟨b, hb, hbv, hbl⟩ := basis_outer what count k hk hcount hmax
    (Std.Array.to_slice (Array.make 1#usize [ field.K.ONE ] : Array field.K 1#usize)) rfl
  obtain ⟨v, hv, hvv⟩ := Library.vec_truncate b count
  have hge : Slice.len b >= count := by scalar_tac
  refine ⟨v, ?_, ?_, ?_⟩
  · unfold whir.novel_basis
    exact (bind_of_eq (v := Std.Array.to_slice (Array.make 1#usize [ field.K.ONE ] :
      Array field.K 1#usize)) rfl _).trans ((bind_of_eq (into_vec_ok _) _).trans
      ((bind_of_eq hb _).trans ((bind_of_eq (Library.vec_len b) _).trans
      ((bind_of_eq (v := ()) (by simp [massert, hge]) _).trans hv))))
  · rw [hvv, List.map_take, hbv]
    rfl
  · rw [hvv, List.length_take]
    omega

/-- **`novel_basis`**: the statement's `novelBasis`. The Rust asserts the doubled basis reaches
`count` elements, and each doubling must fit a `Vec`: some `2^k` with `k` at most the number of
values is at least `count` and fits a `usize`. -/
theorem novel_basis_spec (what : Slice field.K) (count : Std.Usize)
    (h : ∃ k, k ≤ what.length ∧ count.val ≤ 2 ^ k ∧ 2 ^ k ≤ Usize.max) :
    ∃ v, whir.novel_basis what count = ok v ∧
      v.val.map toK = novelBasis (what.val.map toK) count.val := by
  obtain ⟨v, hv, hvv, -⟩ := novel_basis_full what count h
  exact ⟨v, hv, hvv⟩

/-- **`novel_eval`**: the statement's `novelEval`, under `novel_basis`'s condition. -/
theorem novel_eval_spec (coefficients : Slice field.E) (what : Slice field.K)
    (h : ∃ k, k ≤ what.length ∧ coefficients.length ≤ 2 ^ k ∧ 2 ^ k ≤ Usize.max) :
    ∃ e, whir.novel_eval coefficients what = ok e ∧
      toE e = novelEval (coefficients.val.map toE) (what.val.map toK) := by
  have he : (Slice.len coefficients).val = coefficients.val.length := by simp
  obtain ⟨basis, hbasis, hbv, hbl⟩ := novel_basis_full what (Slice.len coefficients) (by
    rw [he]; exact h)
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold whir.novel_eval whir.novel_eval_loop
  rust_steps [Library.slice_len coefficients, hbasis, hzero]
  rw [novelEval, List.length_map, ← he, ← hbv]
  generalize hZ : List.zipWith (fun p b ↦ p * ofK b) (coefficients.val.map toE)
    (basis.val.map toK) = Z
  have hZl : Z.length = coefficients.val.length := by
    rw [← hZ, List.length_zipWith, List.length_map, List.length_map, hbl, he, Nat.min_self]
  refine Loops.range_loop (β := field.E) _ (Slice.len coefficients)
    (fun c sum ↦ (Z.drop c).foldl (· + ·) (toE sum) = sumE Z) (fun e ↦ toE e = sumE Z) ?_ ?_
    0#usize zero (by simp) (by rw [hzerov]; rfl)
  · rintro c sum hc h
    refine ⟨sum, (bind_of_eq (Keccak256Proofs.range_next_ge c _ hc.ge) _).trans rfl, ?_⟩
    rw [List.drop_of_length_le (by omega), List.foldl_nil] at h
    exact h
  · rintro c sum hc h
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    obtain ⟨e, hee, hev⟩ := Library.slice_index coefficients c (by
      show c.val < coefficients.val.length; omega)
    obtain ⟨k, hk, hkv⟩ := Library.vec_index basis c (by
      show c.val < basis.val.length; omega)
    obtain ⟨e1, he1, he1v⟩ := E.mulK_spec e k
    obtain ⟨sum1, hsum1, hsum1v⟩ := E.add_assign_spec sum e1
    have hZc : Z[c.val]? = some (toE e * ofK (toK k)) := by
      rw [← hZ, List.getElem?_zipWith, List.getElem?_map, List.getElem?_map, hev, hkv]
      rfl
    obtain ⟨hcZ, hZc'⟩ := List.getElem?_eq_some_iff.mp hZc
    refine ⟨c', sum1, hc', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hee _).trans ((bind_of_eq hk _).trans
        ((bind_of_eq he1 _).trans ((bind_of_eq hsum1 _).trans rfl))))
    · rw [← h, List.drop_eq_getElem_cons hcZ, List.foldl_cons, hZc', hc', hsum1v, he1v]

/-! ## The induced weight -/

/-- A query's column weight in `induced_weight`: the statement's product over the point and the
subspace polynomials, to the shorter. -/
theorem weight_inner (point : Slice field.E) (what : Slice field.K) (e : Std.Usize)
    (he : e.val = min point.val.length what.val.length) (product : field.E) :
    ∃ p, whir.induced_weight_loop0_loop0 { start := 0#usize, «end» := e } point
        (what : alloc.vec.Vec field.K) product = ok p ∧
      toE p = (List.zip (point.val.map toE) (what.val.map toK)).foldl
        (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value)))
        (toE product) := by
  unfold whir.induced_weight_loop0_loop0
  generalize hZ : List.zip (point.val.map toE) (what.val.map toK) = Z
  generalize hG : (fun (product : E) (cv : E × K) ↦
    match cv with | (challenge, value) => product * (1 + challenge * ofK (1 + value))) = G
  have hZl : Z.length = e.val := by simp [← hZ, he]
  obtain ⟨one, hone, honev⟩ := E.ONE_spec
  refine Loops.range_loop (β := field.E) _ e
    (fun c p ↦ (Z.drop c).foldl G (toE p) = Z.foldl G (toE product))
    (fun p ↦ toE p = Z.foldl G (toE product)) ?_ ?_ 0#usize product (by simp) (by simp)
  · rintro c p hc h
    refine ⟨p, (bind_of_eq (Keccak256Proofs.range_next_ge c _ hc.ge) _).trans rfl, ?_⟩
    rw [List.drop_of_length_le (by omega), List.foldl_nil] at h
    exact h
  · rintro c p hc h
    obtain ⟨c', hc', hnext⟩ := Keccak256Proofs.range_next_lt c _ hc
    obtain ⟨x, hx, hxv⟩ := Library.slice_index point c (by
      show c.val < point.val.length; omega)
    obtain ⟨k1, hk1, hk1v⟩ := Library.vec_index what c (by
      show c.val < what.val.length; omega)
    obtain ⟨k2, hk2, hk2v⟩ := K.add_spec field.K.ONE k1
    obtain ⟨e1, he1, he1v⟩ := E.mulK_spec x k2
    obtain ⟨e3, he3, he3v⟩ := E.add_spec one e1
    obtain ⟨p1, hp1, hp1v⟩ := E.mul_assign_spec p e3
    have hZc : Z[c.val]? = some (toE x, toK k1) := by
      rw [← hZ, List.getElem?_zip_eq_some]
      simp [hxv, hk1v]
    obtain ⟨hcZ, hZc'⟩ := List.getElem?_eq_some_iff.mp hZc
    refine ⟨c', p1, hc', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hx _).trans ((bind_of_eq hk1 _).trans
        ((bind_of_eq hk2 _).trans ((bind_of_eq he1 _).trans ((bind_of_eq hone _).trans
        ((bind_of_eq he3 _).trans ((bind_of_eq hp1 _).trans rfl)))))))
    · rw [← h, List.drop_eq_getElem_cons hcZ, List.foldl_cons, hZc', hc', hp1v, he3v, he1v, hk2v,
        honev, K.ONE_spec, ← hG]

/-- **`induced_weight`**: the statement's `inducedWeight`. The Rust builds the subspace of
`message_log`, so `message_log < 64`. -/
theorem induced_weight_spec (message_log : Std.Usize) (queries : Slice Std.U64)
    (query_weights point : Slice field.E) (h : message_log.val < 64) :
    ∃ e, whir.induced_weight message_log queries query_weights point = ok e ∧
      toE e = inducedWeight message_log.val (toQueries queries.val) (query_weights.val.map toE)
        (point.val.map toE) := by
  obtain ⟨s, hs, hrep⟩ := Subspace.new_spec message_log h
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨n, hn, hnv⟩ : ∃ n : Std.Usize,
      core.Usize.Insts.CoreCmpOrd.min (Slice.len query_weights) (Slice.len queries) = ok n ∧
      n.val = min query_weights.val.length queries.val.length := by
    refine ⟨_, Keccak256Proofs.Hasher.usize_min _ _, ?_⟩
    split_ifs with hle
    · simp at hle ⊢; omega
    · simp at hle ⊢; omega
  unfold whir.induced_weight whir.induced_weight_loop0
  rust_steps [hs, hzero, Library.slice_len query_weights, Library.slice_len queries, hn]
  rw [inducedWeight]
  generalize hZ : List.zip (query_weights.val.map toE) (toQueries queries.val) = Z
  generalize hG : (fun (total : E) (wq : E × ℕ) ↦
    match wq with
    | (weight, query) =>
      let what := subspaceAt message_log.val (K.ofBits query)
      total + (List.zip (point.val.map toE) what).foldl
        (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value))) weight) = G
  have hZl : Z.length = n.val := by simp [← hZ, hnv, toQueries]
  refine Loops.range_loop (β := field.E) _ n
    (fun q total ↦ (Z.drop q).foldl G (toE total) = Z.foldl G 0) (fun e ↦ toE e = Z.foldl G 0)
    ?_ ?_ 0#usize zero (by simp) (by simp [hzerov])
  · rintro q total hq h
    refine ⟨total, (bind_of_eq (Keccak256Proofs.range_next_ge q _ hq.ge) _).trans rfl, ?_⟩
    rw [List.drop_of_length_le (by omega), List.foldl_nil] at h
    exact h
  · rintro q total hq h
    obtain ⟨q', hq', hnext⟩ := Keccak256Proofs.range_next_lt q _ hq
    obtain ⟨i, hi, hiv⟩ := Library.slice_index queries q (by
      show q.val < queries.val.length; omega)
    obtain ⟨what, hwhat, hwhatv⟩ := Subspace.at_spec s message_log.val i hrep
    obtain ⟨w, hw, hwv⟩ := Library.slice_index query_weights q (by
      show q.val < query_weights.val.length; omega)
    obtain ⟨m, hm, hmv⟩ : ∃ m : Std.Usize,
        core.Usize.Insts.CoreCmpOrd.min (Slice.len point) (Slice.len (what : Slice field.K)) =
          ok m ∧ m.val = min point.val.length what.val.length := by
      refine ⟨_, Keccak256Proofs.Hasher.usize_min _ _, ?_⟩
      split_ifs with hle
      · simp at hle ⊢; omega
      · simp at hle ⊢; omega
    obtain ⟨p, hp, hpv⟩ := weight_inner point what m hmv w
    obtain ⟨total1, htotal1, htotal1v⟩ := E.add_assign_spec total p
    have hZq : Z[q.val]? = some (toE w, i.val) := by
      rw [← hZ, List.getElem?_zip_eq_some]
      simp [hwv, hiv, toQueries]
    obtain ⟨hqZ, hZq'⟩ := List.getElem?_eq_some_iff.mp hZq
    refine ⟨q', total1, hq', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq hi _).trans ((bind_of_eq hwhat _).trans
        ((bind_of_eq hw _).trans ((bind_of_eq (Library.slice_len point) _).trans
        ((bind_of_eq (Library.vec_len what) _).trans ((bind_of_eq hm _).trans
        ((bind_of_eq hp _).trans ((bind_of_eq htotal1 _).trans rfl))))))))
    · rw [← h, List.drop_eq_getElem_cons hqZ, List.foldl_cons, hZq', hq', htotal1v, hpv, hwhatv,
        toK_ofBits, ← hG]

end VerifierProofs.Whir
