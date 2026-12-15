import PcsProofs.Reps
import PcsProofs.Field

/-!
# `ring_switch.rs`: the ring switch's map

The prover's half of ring switching (Annex A): from the map's sixteen challenges, `f` then `g`,
the images `Φ(b_w)` of the 192 coordinates of `E`, and a ring claim's weight `Φ(e)` of an
equality weight `e` as the sum of the images at `e`'s set bits. The statement's prover computes
`Φ` stage by stage (`ringPhi`, `formal/Statement/Prover/Whir.lean`), and the two agree because
`Φ` is additive.

The coordinate `w = 64 j + i` is bit `i` of limb `j` (`unitE`, `bitOf`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.RingSwitch

/-- The coordinate basis element `b_w` of `E`: bit `w mod 64` of limb `w / 64`. -/
def unitE (w : Nat) : E :=
  E.ofLimbs (if w / 64 = 0 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 1 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 2 then K.ofBits (2 ^ (w % 64)) else 0)

/-- Coordinate `w` of a Rust `F192`: bit `w mod 64` of its limb `w / 64`. -/
def bitOf (x : F192) (w : Nat) : Bool :=
  (if w / 64 = 0 then x.c0.val else if w / 64 = 1 then x.c1.val else x.c2.val).testBit (w % 64)

/-- The map's challenges as the statement takes them: `f`, the first eight. -/
def fOf (challenges : Array F192 16#usize) : List E := es (challenges.val.take ringMapWidth)

/-- The map's challenges as the statement takes them: `g`, the last eight. -/
def gOf (challenges : Array F192 16#usize) : List E := es (challenges.val.drop ringMapWidth)

/-- **`apply_map` is the statement's `Φ`** (`ringPhi`). -/
theorem apply_map_spec (value : F192) (challenges : Array F192 16#usize) :
    ∃ r, ring_switch.apply_map value challenges = ok r ∧
      toE r = ringPhi (fOf challenges) (gOf challenges) (toE value) := by
  sorry

/-- **`coordinate_weights` is `Φ` on the coordinate basis.** -/
theorem coordinate_weights_spec (challenges : Array F192 16#usize) :
    ∃ phi, ring_switch.coordinate_weights challenges = ok phi ∧
      es phi.val = (List.range 192).map fun w ↦
        ringPhi (fOf challenges) (gOf challenges) (unitE w) := by
  sorry

/-- **`transpose_s_hat` transposes the bits**: bit `i` of output `w` is coordinate `w` of
input `i`. -/
theorem transpose_s_hat_spec (v : Array F192 64#usize) :
    ∃ u, ring_switch.transpose_s_hat v = ok u ∧
      ∀ i w, i < 64 → w < 192 →
        ((u.val.map fun (x : F64) ↦ x.val).getD w 0).testBit i = ((v.val.map (bitOf · w)).getD i false) := by
  sorry

/-- **`RingWeight::apply` sums the images at the set coordinates.** -/
theorem apply_spec (rw : ring_switch.RingWeight) (value : F192) :
    ∃ r, ring_switch.RingWeight.apply rw value = ok r ∧
      toE r = sumE (((List.range 192).filter (bitOf value)).map fun w ↦
        (es rw.phi.val).getD w 0) := by
  sorry

/-- **`RingWeight::apply` is the scaled `Φ`**, for images that are a scalar times
`coordinate_weights`'. -/
theorem apply_phi_spec (rw : ring_switch.RingWeight) (value : F192) (lam : E) (f g : List E)
    (hphi : es rw.phi.val = (List.range 192).map fun w ↦ lam * ringPhi f g (unitE w)) :
    ∃ r, ring_switch.RingWeight.apply rw value = ok r ∧
      toE r = lam * ringPhi f g (toE value) := by
  sorry

end PcsProofs.RingSwitch
