import LeanSphincsProofs.Hash
import Keccak256Proofs.Path

/-!
# The trees: a path's fold, a hypertree's tree and FORS

`keccak256::path_fold` with a node function that computes the statement's is the statement's
`climb` on the bytes of the leaf and of the path (`path_fold_bytes`). `tree_fold` is `climb` with
`treeNode` (`tree_fold_eq`), and `fors_recover` the statement's `forsPublicKeyFromSignature` on the
bytes of the openings (`fors_recover_eq`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open LeanVM.Semantics (KeccakState)
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

variable {π : KeccakState → KeccakState}

namespace Trees

/-! ## The fold of a path -/

/-- The statement's climb, one more sibling. -/
theorem climb_snoc (node : ℕ → ℕ → HashInput → Id HashInput) (v : HashInput) (e : ℕ)
    (l : List HashInput) (s : HashInput) :
    Id.run (climb node v e (l ++ [s])) =
      Id.run (node (l.length + 1) (e / 2 ^ (l.length + 1))
        (if e / 2 ^ l.length % 2 = 0 then Id.run (climb node v e l) ++ s
          else s ++ Id.run (climb node v e l))) := by
  simp only [climb, List.zipIdx_append, List.foldlM_append]
  simp

/-- The two children a node hashes, as the statement's bytes. -/
theorem flat_pair (a b : Array Std.U8 18#usize) (h : [a, b].length = (2#usize).val) :
    flat (Array.make 2#usize [a, b] h).val = bytes a.val ++ bytes b.val := by
  simp [flat, Array.make]

end Trees

open Trees in
/-- **`keccak256::path_fold`** with a node function that computes `node`: the statement's `climb`
on the bytes of the leaf and of the path. -/
theorem path_fold_bytes {T1 : Type}
    (inst : core.ops.function.Fn T1 (Std.Usize × Std.Usize × Array (Array Std.U8 18#usize) 2#usize)
      (Array Std.U8 18#usize)) (nd : T1) (node : ℕ → ℕ → HashInput → Id HashInput)
    (leaf : Array Std.U8 18#usize) (e : Std.Usize) (path : Slice (Array Std.U8 18#usize))
    (hcall : ∀ (z j : Std.Usize) (ch : Array (Array Std.U8 18#usize) 2#usize), 1 ≤ z.val →
      z.val ≤ path.length → j.val = e.val / 2 ^ z.val → ∃ r, inst.call nd (z, j, ch) = ok r ∧
        bytes r.val = Id.run (node z.val j.val (flat ch.val)))
    (hlen : path.length ≤ 32) :
    ∃ r, keccak256.path_fold inst leaf e path nd = ok r ∧
      bytes r.val = Id.run (climb node (bytes leaf.val) e.val
        (path.val.map fun a => bytes a.val)) := by
  apply WP.spec_imp_exists
  unfold keccak256.path_fold
  have hl : core.slice.Slice.len path = ok path.len := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length]
  rw [hl]
  simp only [Aeneas.Std.bind_ok]
  unfold keccak256.path_fold_loop
  apply loop.spec_decr_nat (fun x => x.1.«end».val - x.1.start.val)
    (fun x => x.1.«end» = path.len ∧ x.1.start.val ≤ path.length ∧
      bytes x.2.val = Id.run (climb node (bytes leaf.val) e.val
        ((path.val.take x.1.start.val).map fun a => bytes a.val)))
  · rintro ⟨⟨i, en⟩, cur⟩ ⟨hen, hi, hcur⟩
    simp only at hen hi hcur
    subst hen
    unfold keccak256.path_fold_loop.body
    have hplen : path.len.val = path.length := Slice.len_val path
    step with range_next_spec as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      have hil : i.val < path.length := by omega
      step as ⟨sib, hsib⟩
      step as ⟨i0, hi0⟩
      · have := numBits_ge; omega
      simp only [lift, ite_ok, Aeneas.Std.bind_ok]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have h3 : i3.val = e.val / 2 ^ i2.val := by
        rw [hi3, hi0, hi2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      obtain ⟨r, hr, hv⟩ := hcall i2 i3
        (if i0 &&& 1#usize = 0#usize then Array.make 2#usize [cur, sib] (by rfl)
          else Array.make 2#usize [sib, cur] (by rfl)) (by omega) (by omega) h3
      rw [hr]
      simp only [Aeneas.Std.bind_ok, WP.spec_ok]
      refine ⟨trivial, by omega, ?_, by omega⟩
      have hil' : i.val < path.val.length := hil
      have hsibv : path.val[i.val] = sib := by subst sib; rfl
      have hbit : (i0 &&& 1#usize = 0#usize) ↔ e.val / 2 ^ i.val % 2 = 0 := by
        rw [← Nat.shiftRight_eq_div_pow, ← hi0]
        constructor
        · intro h
          have := congrArg UScalar.val h
          rw [UScalar.val_and, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod] at this
          exact this
        · intro h
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod]
          exact h
      rw [hv, hs, List.take_succ_eq_append_getElem hil', List.map_append, List.map_singleton,
        climb_snoc, ← hcur, h3, hi2, hsibv, List.length_map, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hil')]
      by_cases hb : i0 &&& 1#usize = 0#usize
      · simp only [hb, ↓reduceIte, hbit.mp hb, flat_pair]
      · simp only [hb, ↓reduceIte, mt hbit.mpr hb, flat_pair]
    · simp only [WP.spec_ok]
      have : i.val = path.length := by omega
      rw [hcur, this, List.take_of_length_le (Nat.le_refl _)]
  · exact ⟨rfl, by simp, rfl⟩

/-! ## A tree of the hypertree -/

/-- `tree_fold`'s closure: the statement's `treeNode` at the key's layer and tree. -/
theorem tree_call (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (z j : Std.Usize) (ch : Array (Array Std.U8 18#usize) 2#usize) (hz : z.val < 2 ^ 32)
    (hj : j.val < 2 ^ 32) :
    ∃ r, scheme.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8182ArrayU818.call
        (seed, k) (z, j, ch) = ok r ∧
      bytes r.val = Id.run (treeNode (inId π) (bytes seed.val) k.layer.val k.tree.val z.val j.val
        (flat ch.val)) := by
  obtain ⟨a, ha, hab⟩ := adrs_spec k.layer k.tree keccak256.ADRS_TREE 0#u32 (UScalar.cast .U32 z)
    (UScalar.cast .U32 j)
  obtain ⟨r, hr, hrb⟩ := th_digests_bytes H seed a ch (by
    have := usize_size_ge
    scalar_tac)
  refine ⟨r, ?_, ?_⟩
  · simp [scheme.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8182ArrayU818.call,
      scheme.tree_node, scheme.tree_adrs, lift]
    erw [Aeneas.Std.bind_ok, ha]
    exact (Aeneas.Std.bind_ok _ _).trans hr
  · rw [hrb, hab, cast_u32_val z hz, cast_u32_val j hj]
    simp [treeNode, keccak256.ADRS_TREE, AddressType.tree]

/-- **`tree_fold`**: the statement's `climb` with `treeNode`, from the key's leaf. -/
theorem tree_fold_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (leaf : Array Std.U8 18#usize) (path : Slice (Array Std.U8 18#usize))
    (hlen : path.length ≤ 32) :
    ∃ r, scheme.tree_fold seed k leaf path = ok r ∧
      bytes r.val = Id.run (climb (treeNode (inId π) (bytes seed.val) k.layer.val k.tree.val)
        (bytes leaf.val) k.leaf.val (path.val.map fun a => bytes a.val)) := by
  have hus := usize_size_ge
  have hc : (UScalar.cast .Usize k.leaf).val = k.leaf.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨r, hr, hrb⟩ := path_fold_bytes
    scheme.tree_fold.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2ArrayArrayU8182ArrayU818
    (seed, k) (treeNode (inId π) (bytes seed.val) k.layer.val k.tree.val) leaf
    (UScalar.cast .Usize k.leaf) path
    (fun z j ch _ hz hj => tree_call H seed k z j ch (by omega) (by
      rw [hj, hc]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by scalar_tac)))
    hlen
  refine ⟨r, ?_, by rw [hrb, hc]⟩
  simp [scheme.tree_fold, lift, hr]

/-! ## FORS -/

/-- **`fors_adrs`**: the address of node `i` at height `z` of FORS tree `c`. -/
theorem fors_adrs_eq (k : wots.OtsKey) (c z : Std.Usize) (i : Std.U32) (hk : k.layer = 0#usize)
    (hz : z.val ≤ 10) (hc : c.val < 16) (hi : i.val < 2 ^ (10 - z.val)) :
    ∃ a, fors.fors_adrs k c z i = ok a ∧
      bytes a.val = address 0 k.tree.val AddressType.forsTree k.leaf.val z.val
        (c.val * 2 ^ (10 - z.val) + i.val) := by
  have hus := usize_size_ge
  have hz' : z ≤ 10#usize := by scalar_tac
  have hp : (2 : ℕ) ^ (10 - z.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 10#usize - z ⦃ r => r.val = 10 - z.val ⦄ := by step*
  obtain ⟨i1, hi1, hi1v⟩ := WP.spec_imp_exists h1
  have h2 : 1#u32 <<< i1 ⦃ r => r.val = 2 ^ (10 - z.val) ⦄ := by
    step*
  obtain ⟨i2, hi2, hi2v⟩ := WP.spec_imp_exists h2
  have hlt : i.val < i2.val := by omega
  have hcv : (UScalar.cast .U32 c).val = c.val := cast_u32_val c (by omega)
  have hcp : c.val * 2 ^ (10 - z.val) < 2 ^ 14 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hc hp (by positivity)) (by decide)
  have h5 : UScalar.cast .U32 c <<< i1 ⦃ r => r.val = c.val * 2 ^ (10 - z.val) ⦄ := by
    step*
  obtain ⟨i5, hi5, hi5v⟩ := WP.spec_imp_exists h5
  obtain ⟨a, ha, hab⟩ := key_adrs k hash.ADRS_FORS_TREE (UScalar.cast .U32 z) (i5 ||| i)
  refine ⟨a, ?_, ?_⟩
  · simp [fors.fors_adrs, internals.FORS_HEIGHT, hk, massert, hz', hi1, hi2, hlt, lift, hi5, ha]
  · have hor : (i5 ||| i).val = c.val * 2 ^ (10 - z.val) + i.val := by
      rw [UScalar.val_or, hi5v, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hi]
    rw [hab, hk, cast_u32_val z (by omega), hor]
    simp [hash.ADRS_FORS_TREE, AddressType.forsTree]

/-- **`fors_leaf`**: the statement's `forsNode` at height `0`, on a secret. -/
theorem fors_leaf_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (c : Std.Usize) (i : Std.U32) (secret : Array Std.U8 18#usize) (hk : k.layer = 0#usize)
    (hc : c.val < 16) (hi : i.val < 2 ^ 10) :
    ∃ r, fors.fors_leaf seed k c i secret = ok r ∧
      bytes r.val = Id.run (forsNode (inId π) (bytes seed.val) k.tree.val k.leaf.val c.val 0 i.val
        (bytes secret.val)) := by
  obtain ⟨a, ha, hab⟩ := fors_adrs_eq k c 0#usize i hk (by decide) hc hi
  obtain ⟨r, hr, hrb⟩ := th_bytes H seed a secret.to_slice
  refine ⟨r, ?_, ?_⟩
  · simp [fors.fors_leaf, ha, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hr]
  · rw [hrb, hab]
    simp [forsNode, forsTreeHeight, Array.to_slice]

/-- `fors_recover`'s node closure: the statement's `forsNode` of tree `c`. -/
theorem fors_call (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (c z j : Std.Usize) (ch : Array (Array Std.U8 18#usize) 2#usize) (hk : k.layer = 0#usize)
    (hc : c.val < 16) (hz : z.val ≤ 10) (hj : j.val < 2 ^ (10 - z.val)) :
    ∃ r, fors.fors_recover.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared3ArrayArrayU8182ArrayU818.call
        (seed, k, c) (z, j, ch) = ok r ∧
      bytes r.val = Id.run (forsNode (inId π) (bytes seed.val) k.tree.val k.leaf.val c.val z.val
        j.val (flat ch.val)) := by
  have hus := usize_size_ge
  have hp : (2 : ℕ) ^ (10 - z.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  have hjv : (UScalar.cast .U32 j).val = j.val := cast_u32_val j (by omega)
  obtain ⟨a, ha, hab⟩ := fors_adrs_eq k c z (UScalar.cast .U32 j) hk hz hc (by rw [hjv]; exact hj)
  obtain ⟨r, hr, hrb⟩ := th_digests_bytes H seed a ch (by scalar_tac)
  refine ⟨r, ?_, ?_⟩
  · simp [fors.fors_recover.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared3ArrayArrayU8182ArrayU818.call,
      fors.fors_node, lift, ha, hr]
  · rw [hrb, hab, hjv]
    simp [forsNode, forsTreeHeight]

/-- **`fors_pk`**: the hash of the roots at the key's `FORS_ROOTS` address. -/
theorem fors_pk_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (roots : Array (Array Std.U8 18#usize) 16#usize) (hk : k.layer = 0#usize) :
    ∃ r, fors.fors_pk seed k roots = ok r ∧
      bytes r.val = Id.run (tweakableHash (inId π) (bytes seed.val)
        (address 0 k.tree.val AddressType.forsRoots k.leaf.val) (flat roots.val)) := by
  have hus := usize_size_ge
  obtain ⟨a, ha, hab⟩ := key_adrs k hash.ADRS_FORS_ROOTS 0#u32 0#u32
  obtain ⟨r, hr, hrb⟩ := th_digests_bytes H seed a roots (by scalar_tac)
  refine ⟨r, ?_, ?_⟩
  · simp [fors.fors_pk, ha, hr]
  · rw [hrb, hab, hk]
    simp [hash.ADRS_FORS_ROOTS, AddressType.forsRoots]

/-- The root of FORS tree `c` from its leaf index `s` and its opening, as the statement
computes it. -/
def forsRoot (π : KeccakState → KeccakState) (P : HashInput) (tree leaf c s : ℕ)
    (opening : HashInput) : HashInput :=
  Id.run (climb (forsNode (inId π) P tree leaf c)
    (Id.run (forsNode (inId π) P tree leaf c 0 s (opening.take 18))) s
    (chunks (opening.drop 18) 18))

/-- The statement's FORS key from a signature, in `Id`. -/
theorem forsPublicKeyFromSignature_run (P : HashInput) (tree leaf : ℕ) (indices : List ℕ)
    (sig : HashInput) :
    Id.run (forsPublicKeyFromSignature (inId π) P tree leaf indices sig) =
      Id.run (tweakableHash (inId π) P (address 0 tree AddressType.forsRoots leaf)
        (((indices.zip (chunks sig 198)).zipIdx.map fun q : (ℕ × HashInput) × ℕ =>
          forsRoot π P tree leaf q.2 q.1.1 q.1.2).flatten)) := by
  simp only [forsPublicKeyFromSignature, Id.run_bind, id_mapM]
  rfl

/-- `fors_recover`'s closure at tree `c`: the root of the tree. -/
theorem fors_root_call (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (leaves : Array Std.Usize 16#usize) (opening : Array fors.ForsTreeOpening 16#usize)
    (c : Std.Usize) (hk : k.layer = 0#usize) (hc : c.val < 16)
    (hl : (leaves.val[c.val]!).val < 2 ^ 10) :
    ∃ r, fors.fors_recover.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut
        (leaves, opening, seed, k) c = ok (r, (leaves, opening, seed, k)) ∧
      bytes r.val = forsRoot π (bytes seed.val) k.tree.val k.leaf.val c.val
        (leaves.val[c.val]!).val (forsOpeningBytes (opening.val[c.val]!)) := by
  have hus := usize_size_ge
  have hil := array_index_eq leaves c (by scalar_tac)
  have hio := array_index_eq opening c (by scalar_tac)
  generalize leaves.val[c.val]! = s at *
  generalize opening.val[c.val]! = o at *
  have hsv : (UScalar.cast .U32 s).val = s.val := cast_u32_val s (by omega)
  obtain ⟨lf, hlf, hlfb⟩ := fors_leaf_eq H seed k c (UScalar.cast .U32 s) o.secret hk hc
    (by rw [hsv]; exact hl)
  obtain ⟨r, hr, hrb⟩ := path_fold_bytes
    fors.fors_recover.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared3ArrayArrayU8182ArrayU818
    (seed, k, c) (forsNode (inId π) (bytes seed.val) k.tree.val k.leaf.val c.val) lf s
    o.path.to_slice
    (fun z j ch _ hz hj => fors_call H seed k c z j ch hk hc (by simpa using hz) (by
      have hz' : z.val ≤ 10 := by simpa using hz
      rw [hj, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
        show 10 - z.val + z.val = 10 by omega]
      exact hl))
    (by simp)
  refine ⟨r, ?_, ?_⟩
  · simp [fors.fors_recover.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818.call_mut, hil,
      hio, lift, hlf, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hr]
    rfl
  · have ht : (forsOpeningBytes o).take 18 = bytes o.secret.val := by
      rw [forsOpeningBytes, List.take_left' (by simp)]
    have hd : (forsOpeningBytes o).drop 18 = flat o.path.val := by
      rw [forsOpeningBytes, List.drop_left' (by simp)]
    rw [hrb, forsRoot, ht, hd, chunks_flat, hlfb, hsv]
    simp [Array.to_slice]

/-- **`fors_recover`**: the statement's FORS key from the openings' bytes. -/
theorem fors_recover_eq (H : HasherSpec π) (seed : Array Std.U8 18#usize) (k : wots.OtsKey)
    (leaves : Array Std.Usize 16#usize) (opening : Array fors.ForsTreeOpening 16#usize)
    (hk : k.layer = 0#usize) (hl : ∀ c < 16, (leaves.val[c]!).val < 2 ^ 10) :
    ∃ r, fors.fors_recover seed k leaves opening = ok r ∧
      bytes r.val = Id.run (forsPublicKeyFromSignature (inId π) (bytes seed.val) k.tree.val
        k.leaf.val (leaves.val.map (·.val)) ((opening.val.map forsOpeningBytes).flatten)) := by
  have h16 : (16#usize).val = 16 := by decide
  obtain ⟨roots, hroots, hrv⟩ := from_fn_pred 16#usize
    fors.fors_recover.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU818
    (leaves, opening, seed, k)
    (fun n (r : Array Std.U8 18#usize) => bytes r.val = forsRoot π (bytes seed.val) k.tree.val
      k.leaf.val n (leaves.val[n]!).val (forsOpeningBytes (opening.val[n]!)))
    (fun c hc => fors_root_call H seed k leaves opening c hk (by omega) (hl c.val (by omega)))
  rw [h16] at hrv
  obtain ⟨r, hr, hrb⟩ := fors_pk_eq H seed k roots hk
  refine ⟨r, ?_, ?_⟩
  · simp [fors.fors_recover, hroots, hr]
  · rw [hrb, forsPublicKeyFromSignature_run,
      chunks_flatten forsOpeningBytes 198 (by decide) _ (fun x _ => forsOpeningBytes_length x),
      flat_eq]
    refine congrArg (fun l : List HashInput => Id.run (tweakableHash (inId π) (bytes seed.val)
      (address 0 k.tree.val AddressType.forsRoots k.leaf.val) l.flatten))
      (List.ext_getElem (by simp) fun n h1 h2 => ?_)
    have hn : n < 16 := by simpa using h1
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add]
    rw [← getElem!_pos roots.val n (by simpa using hn),
      ← getElem!_pos leaves.val n (by simpa using hn),
      ← getElem!_pos opening.val n (by simpa using hn)]
    exact hrv n hn

end LeanSphincsProofs
