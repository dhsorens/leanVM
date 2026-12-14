import LeanSphincsProofs.Digest
import LeanSphincsProofs.Wots
import LeanSphincsProofs.Trees
import Keccak256Proofs.Permutation

/-!
# `verify`

The loop of `verify` over the three layers. Each turn is the statement's `verifyLayer` on the
layer's bytes (`layer_body`), so the extracted `verify` returns the statement's verdict on the
fields the Rust key and signature hold (`verify_eq_verdict`). `Fields.lean` shows that the
statement's `verifyBytes` cuts those fields out of the key's and the signature's bytes.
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

/-- The statement's layers `l` to `l + k - 1`, from the bottom: what the last one reaches from
`M`, layer `j` verified on the bytes `L j`. -/
def layersFrom (π : KeccakState → KeccakState) (P : HashInput) (index : ℕ) (L : ℕ → HashInput) :
    ℕ → ℕ → HashInput → Option HashInput
  | 0, _, M => some M
  | k + 1, l, M =>
    match Id.run (verifyLayer (inId π) P index l M (L l)) with
    | none => none
    | some M' => layersFrom π P index L k (l + 1) M'

/-- The statement's verdict on the fields of a key and a signature: the digest, the FORS key,
the three layers, and the comparison with the root. -/
def verdict (π : KeccakState → KeccakState) (P root M R F : HashInput) (L : ℕ → HashInput) :
    Bool :=
  let d := Id.run (messageDigest (inId π) R P root M)
  match layersFrom π P d.1 L 3 0 (Id.run (forsPublicKeyFromSignature (inId π) P
      (position d.1 0).1 (position d.1 0).2 d.2 F)) with
  | none => false
  | some r => r == root

namespace Verify

/-! ## Where a layer's path sits -/

/-- The loop of `path_range`: the heights of the layers below `e`. -/
theorem path_range_loop_eq (e : Std.Usize) (he : e.val ≤ 3) :
    ∃ r : Std.Usize, scheme.path_range_loop { start := 0#usize, «end» := e } 0#usize = ok r ∧
      r.val = (layerHeights.take e.val).sum := by
  unfold scheme.path_range_loop
  refine range_loop (fun x => scheme.path_range_loop.body x.1 x.2) e
    (fun n (acc : Std.Usize) => acc.val = (layerHeights.take n).sum) ?_ ?_ 0#usize 0#usize
    (by scalar_tac) (by simp)
  · intro i acc hi
    simp only [scheme.path_range_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, range_next_ge i e hi,
      Aeneas.Std.bind_ok]
    rfl
  · intro i acc hi hacc
    obtain ⟨i', hi', hnext⟩ := range_next_lt i e hi
    obtain ⟨h, hh, hhv⟩ := layer_height i (by omega)
    have hb := Wots.heights_below_le i.val
    have hle := Wots.height_le i.val
    have hadd : acc + h ⦃ r => r.val = acc.val + h.val ⦄ := by step*
    obtain ⟨acc', hacc', hacc'v⟩ := WP.spec_imp_exists hadd
    refine ⟨i', acc', hi', ?_, ?_⟩
    · simp [scheme.path_range_loop.body,
        core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, hh, hacc']
    · rw [hi', Wots.heights_below_succ i.val (by omega), hacc'v, hacc, hhv]

/-- **`path_range`**: layer `l`'s path nodes come after those of the layers below. -/
theorem path_range_eq (layer : Std.Usize) (hl : layer.val < 3) :
    ∃ r, scheme.path_range layer = ok r ∧ r.start.val = (layerHeights.take layer.val).sum ∧
      r.«end».val = r.start.val + layerHeights.getD layer.val 0 := by
  obtain ⟨start, hloop, hstart⟩ := path_range_loop_eq layer (by omega)
  obtain ⟨h, hh, hhv⟩ := layer_height layer hl
  have hb := Wots.heights_below_le layer.val
  have hle := Wots.height_le layer.val
  have hadd : start + h ⦃ r => r.val = start.val + h.val ⦄ := by step*
  obtain ⟨e, he, hev⟩ := WP.spec_imp_exists hadd
  exact ⟨{ start := start, «end» := e }, by simp [scheme.path_range, hloop, hh, he], hstart,
    by rw [hev, hhv]⟩

/-- **`LeanSphincsSignature::path`**: layer `l`'s path nodes. -/
theorem path_eq (sig : scheme.LeanSphincsSignature) (layer : Std.Usize) (hl : layer.val < 3) :
    ∃ s, scheme.LeanSphincsSignature.path sig layer = ok s ∧
      s.val = layerPathNodes sig layer.val := by
  obtain ⟨r, hr, hs, he⟩ := path_range_eq layer hl
  have hsum : (layerHeights.take layer.val).sum + layerHeights.getD layer.val 0 ≤ 28 := by
    rcases (by omega : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2) with h | h | h <;>
      rw [h] <;> decide
  obtain ⟨s, hs1, hs2⟩ := array_index_range sig.paths r (by omega)
    (by rw [he, hs]; exact hsum)
  refine ⟨s, by simp only [scheme.LeanSphincsSignature.path, hr, Aeneas.Std.bind_ok, hs1], ?_⟩
  rw [hs2, he, hs, layerPathNodes]
  simp [List.slice]

/-! ## One layer -/

/-- The statement's layer on a WOTS+C signature and a path laid end to end. -/
theorem verifyLayer_run (P : HashInput) (index l : ℕ) (M W path : HashInput)
    (hW : W.length = 652) :
    Id.run (verifyLayer (inId π) P index l M (W ++ path)) =
      (Id.run (wotsPublicKeyFromSignature (inId π) P l (position index l).1 (position index l).2
        M W)).map fun pk => Id.run (climb (treeNode (inId π) P l (position index l).1) pk
          (position index l).2 (chunks path 18)) := by
  have h652 : 4 + chainCount * valueBytes = W.length := by rw [hW]; rfl
  have ht : (W ++ path).take (4 + chainCount * valueBytes) = W := by rw [h652, List.take_left]
  have hd : (W ++ path).drop (4 + chainCount * valueBytes) = path := by rw [h652, List.drop_left]
  unfold verifyLayer
  rw [ht, hd]
  generalize position index l = p
  obtain ⟨t, lf⟩ := p
  simp only [Id.run_bind]
  generalize Id.run (wotsPublicKeyFromSignature (inId π) P l t lf M W) = o
  cases o <;> rfl

/-- A turn of `verify`'s loop, given what its first three calls return. -/
theorem verify_body_eq (root rand : Array Std.U8 18#usize)
    (fors : Array fors.ForsTreeOpening 16#usize) (layers : Array scheme.LayerSignature 3#usize)
    (paths : Array (Array Std.U8 18#usize) 28#usize) (seed : Array Std.U8 18#usize) (idx : Std.U64)
    (s : core.slice.iter.Iter scheme.LayerSignature) (c : Std.Usize) (x : scheme.LayerSignature)
    (it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter scheme.LayerSignature))
    (key : wots.OtsKey) (o : core.option.Option (Array Std.U8 36#usize × Array Std.U8 18#usize))
    (signed : Array Std.U8 18#usize)
    (hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT scheme.LayerSignature)
        { iter := s, count := c } = ok (core.option.Option.Some (c, x), it'))
    (hk : wots.OtsKey.of_index c idx = ok key)
    (ho : wots.wots_leaf seed key signed x.counter x.wots = ok o) :
    scheme.verify_loop.body root rand fors layers paths seed idx { iter := s, count := c } signed =
      (match o with
        | .None => ok (.done false)
        | .Some p1 => do
          let s ← scheme.LeanSphincsSignature.path ⟨rand, fors, layers, paths⟩ c
          let signed1 ← scheme.tree_fold seed key p1.2 s
          ok (.cont (it', signed1))) := by
  unfold scheme.verify_loop.body
  rw [hnext, Aeneas.Std.bind_ok]
  refine Eq.trans (b := (do
    let key ← wots.OtsKey.of_index c idx
    let o1 ← wots.wots_leaf seed key signed x.counter x.wots
    match o1 with
      | .None => ok (.done false)
      | .Some p1 => do
        let s ← scheme.LeanSphincsSignature.path ⟨rand, fors, layers, paths⟩ c
        let signed1 ← scheme.tree_fold seed key p1.2 s
        ok (.cont (it', signed1)))) rfl ?_
  rw [hk, Aeneas.Std.bind_ok, ho, Aeneas.Std.bind_ok]
  cases o <;> rfl

/-- One turn of `verify`'s loop at layer `l`: the statement's `verifyLayer` on the layer's bytes,
`false` if it reaches nothing, else on to the next layer with what it reaches. -/
theorem layer_body (H : HasherSpec π) (pk : scheme.LeanSphincsPublicKey)
    (sig : scheme.LeanSphincsSignature) (idx : Std.U64) (l : ℕ) (hl : l < 3)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter scheme.LayerSignature))
    (hit : it.iter.val = sig.layers.val.drop l) (hc : it.count.val = l)
    (signed : Array Std.U8 18#usize) :
    ∃ r, scheme.verify_loop.body pk.root sig.randomizer sig.fors sig.layers sig.paths pk.pk_seed
        idx it signed = ok r ∧
      ∀ o, Id.run (verifyLayer (inId π) (bytes pk.pk_seed.val) idx.val l (bytes signed.val)
        (layerBytes sig l)) = o →
      (o = none → r = .done false) ∧
      ∀ v, o = some v → ∃ it' signed', r = .cont (it', signed') ∧
          it'.iter.val = sig.layers.val.drop (l + 1) ∧ it'.count.val = l + 1 ∧
          bytes signed'.val = v := by
  have hlen : sig.layers.val.length = 3 := by simp
  have hdrop : sig.layers.val.drop l = sig.layers.val[l]! :: sig.layers.val.drop (l + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), getElem!_pos sig.layers.val l (by omega)]
  obtain ⟨s, c⟩ := it
  simp only at hit hc
  subst hc
  obtain ⟨it', hnext, hi1, hi2⟩ := Permutation.enumerate_next s _ _ c (hit.trans hdrop) (by scalar_tac)
  obtain ⟨key, hk, hkl, hpos⟩ := Wots.of_index_eq c idx hl
  obtain ⟨o, ho, hov⟩ := wots_leaf_eq H pk.pk_seed key signed (sig.layers.val[c.val]!).counter
    (sig.layers.val[c.val]!).wots
  rw [verify_body_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnext hk ho,
    layerBytes, verifyLayer_run _ _ _ _ _ _ (by simp [bigEndian_length, flat_len]), chunks_flat,
    ← hpos]
  rw [hkl] at hov
  simp only [← hov]
  match o, ho with
  | .None, _ =>
    refine ⟨_, rfl, ?_⟩
    rintro _ rfl
    exact ⟨fun _ => rfl, fun v hv => by cases hv⟩
  | .Some (cw, leaf), _ =>
    obtain ⟨p, hp1, hp2⟩ := path_eq ⟨sig.randomizer, sig.fors, sig.layers, sig.paths⟩ c hl
    have hplen : p.length ≤ 32 := by
      show p.val.length ≤ 32
      rw [hp2, layerPathNodes_length _ _ hl]
      exact Nat.le_trans (Wots.height_le c.val) (by decide)
    obtain ⟨r, hr1, hr2⟩ := tree_fold_eq H pk.pk_seed key leaf p hplen
    refine ⟨.cont (it', r), by simp only [hp1, hr1, Aeneas.Std.bind_ok], ?_⟩
    rw [hkl] at hr2
    rintro _ rfl
    refine ⟨fun h => (by cases h), fun v hv => ?_⟩
    obtain rfl := Option.some.inj hv
    exact ⟨it', r, rfl, hi1, hi2, by rw [hr2, hp2]⟩

/-! ## The loop -/

/-- The loop past the top layer: nothing is left, and the verdict is whether what the layers
reached is `PK.root`. -/
theorem verify_loop_done (pk : scheme.LeanSphincsPublicKey) (sig : scheme.LeanSphincsSignature)
    (idx : Std.U64)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter scheme.LayerSignature))
    (hit : it.iter.val = []) (signed : Array Std.U8 18#usize) :
    scheme.verify_loop it pk.root sig.randomizer sig.fors sig.layers sig.paths pk.pk_seed idx signed =
      ok (decide (signed = pk.root)) := by
  obtain ⟨s, c⟩ := it
  have hb : scheme.verify_loop.body pk.root sig.randomizer sig.fors sig.layers sig.paths pk.pk_seed
      idx { iter := s, count := c } signed = ok (.done (decide (signed = pk.root))) := by
    unfold scheme.verify_loop.body
    rw [Permutation.enumerate_next_nil s c hit, Aeneas.Std.bind_ok]
    simp only [array_eq, Aeneas.Std.bind_ok]
    rfl
  unfold scheme.verify_loop
  rw [loop.eq_def]
  simp only [hb, Aeneas.Std.bind_ok]

/-- **The loop**, with `k` layers left from layer `l`: the statement's layers, then the comparison
with `PK.root`. -/
theorem verify_loop_eq (H : HasherSpec π) (pk : scheme.LeanSphincsPublicKey)
    (sig : scheme.LeanSphincsSignature) (idx : Std.U64) :
    ∀ (k l : ℕ), k + l = 3 →
      ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter scheme.LayerSignature))
        (signed : Array Std.U8 18#usize),
      it.iter.val = sig.layers.val.drop l → it.count.val = l →
      scheme.verify_loop it pk.root sig.randomizer sig.fors sig.layers sig.paths pk.pk_seed idx
          signed =
        ok (match layersFrom π (bytes pk.pk_seed.val) idx.val (layerBytes sig) k l
            (bytes signed.val) with
          | none => false
          | some r => r == bytes pk.root.val) := by
  intro k
  induction k with
  | zero =>
    intro l hl it signed hit hc
    have hnil : it.iter.val = [] := by
      rw [hit]
      exact List.drop_of_length_le (by simp; omega)
    rw [verify_loop_done pk sig idx it hnil signed]
    simp only [layersFrom, beq_eq_decide]
    exact congrArg ok (decide_eq_decide.mpr
      ⟨fun h => congrArg (fun a : Array Std.U8 18#usize => bytes a.val) h,
        fun h => Aeneas.Std.Array.ext _ _ (bytes_inj h)⟩)
  | succ k ih =>
    intro l hl it signed hit hc
    obtain ⟨r, hr, hm⟩ := layer_body H pk sig idx l (by omega) it hit hc signed
    unfold scheme.verify_loop
    rw [loop.eq_def]
    simp only [hr, Aeneas.Std.bind_ok, layersFrom]
    generalize ho : Id.run (verifyLayer (inId π) (bytes pk.pk_seed.val) idx.val l
      (bytes signed.val) (layerBytes sig l)) = o
    have hm' := hm o ho
    clear hm ho
    rcases o with _ | v
    · obtain rfl := hm'.1 rfl
      rfl
    · obtain ⟨it', signed', rfl, hi1, hi2, hv⟩ := hm'.2 v rfl
      have := ih (l + 1) (by omega) it' signed' hi1 hi2
      unfold scheme.verify_loop at this
      simp only [this, hv]

end Verify

/-! ## `verify` -/

open Verify in
/-- **`verify`**: the extracted Rust verifier returns the statement's verdict on the fields its
key and its signature hold. -/
theorem verify_eq_verdict (H : HasherSpec π) (pk : scheme.LeanSphincsPublicKey)
    (m : Array Std.U8 36#usize) (sig : scheme.LeanSphincsSignature) :
    scheme.verify pk m sig = ok (verdict π (bytes pk.pk_seed.val) (bytes pk.root.val)
      (bytes m.val) (bytes sig.randomizer.val) ((sig.fors.val.map forsOpeningBytes).flatten)
      (layerBytes sig)) := by
  obtain ⟨idx, leaves, hmd, hd, -, hleaves⟩ := index_and_leaves_eq H pk.pk_seed pk.root
    sig.randomizer m
  obtain ⟨key, hk, hkl, hpos⟩ := Wots.of_index_eq 0#usize idx (by decide)
  obtain ⟨fk, hf1, hf2⟩ := fors_recover_eq H pk.pk_seed key leaves sig.fors hkl hleaves
  have hloop := verify_loop_eq H pk sig idx 3 0 rfl
    { iter := sig.layers.to_slice, count := 0#usize } fk (by simp) rfl
  unfold scheme.verify
  simp only [hmd, Aeneas.Std.bind_ok]
  simp [hk, hf1, core.array.Array.as_slice, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.default, rust_primitives.slice.array_as_slice,
    rust_primitives.sequence.seq_from_slice, core.iter.adapters.enumerate.Enumerate.new]
  erw [Aeneas.Std.bind_ok]
  refine Eq.trans hloop (congrArg ok ?_)
  rw [verdict, hd, hf2]
  have hp : position idx.val 0 = (key.tree.val, key.leaf.val) := hpos.symm
  simp only [hp]

end LeanSphincsProofs
