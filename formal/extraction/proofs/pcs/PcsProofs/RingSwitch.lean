import PcsProofs.RingSwitch.Map
import PcsProofs.RingSwitch.Bits
import PcsProofs.RingSwitch.Phi

/-!
# `ring_switch.rs`: the ring switch's map

The prover's half of ring switching (Annex A): from the map's sixteen challenges, `f` then `g`,
the images `Φ(b_w)` of the 192 coordinates of `E`, and a ring claim's weight `Φ(e)` of an
equality weight `e` as the sum of the images at `e`'s set bits. The statement's prover computes
`Φ` stage by stage (`ringPhi`, `formal/Statement/Prover/Whir.lean`), and the two agree because
`Φ` is additive.

The coordinate `w = 64 j + i` is bit `i` of limb `j` (`unitE`, `bitOf`, in `RingSwitch/Defs.lean`).
The proofs are in this file's directory: `Map.lean` has `apply_map`'s loops, `Bits.lean` the two
walks over the coordinates, `Phi.lean` that `Φ` is additive and an element the sum of its
coordinates.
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

/-- **`apply_map` is the statement's `Φ`** (`ringPhi`). -/
theorem apply_map_spec (value : F192) (challenges : Array F192 16#usize) :
    ∃ r, ring_switch.apply_map value challenges = ok r ∧
      toE r = ringPhi (fOf challenges) (gOf challenges) (toE value) :=
  apply_map_eq value challenges

/-- **`coordinate_weights` is `Φ` on the coordinate basis.** -/
theorem coordinate_weights_spec (challenges : Array F192 16#usize) :
    ∃ phi, ring_switch.coordinate_weights challenges = ok phi ∧
      es phi.val = (List.range 192).map fun w ↦
        ringPhi (fOf challenges) (gOf challenges) (unitE w) :=
  coordinate_weights_eq challenges

/-- **`transpose_s_hat` transposes the bits**: bit `i` of output `w` is coordinate `w` of
input `i`. -/
theorem transpose_s_hat_spec (v : Array F192 64#usize) :
    ∃ u, ring_switch.transpose_s_hat v = ok u ∧
      ∀ i w, i < 64 → w < 192 →
        ((u.val.map fun (x : F64) ↦ x.val).getD w 0).testBit i = ((v.val.map (bitOf · w)).getD i false) := by
  obtain ⟨u, hu, huv⟩ := transpose_eq v
  refine ⟨u, hu, fun i w hi hw ↦ ?_⟩
  have hul : w < u.val.length := by
    have : u.val.length = 192 := u.property
    omega
  have hvl : i < v.val.length := by
    have : v.val.length = 64 := v.property
    omega
  have h := huv i w hi hw
  rw [getElem!_pos u.val w hul, getElem!_pos v.val i hvl, decide_eq_true (Or.inl hi),
    Bool.true_and] at h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem hul, List.getElem?_eq_getElem hvl]
  exact h

/-- **`RingWeight::apply` sums the images at the set coordinates.** -/
theorem apply_spec (rw : ring_switch.RingWeight) (value : F192) :
    ∃ r, ring_switch.RingWeight.apply rw value = ok r ∧
      toE r = sumE (((List.range 192).filter (bitOf value)).map fun w ↦
        (es rw.phi.val).getD w 0) :=
  apply_eq rw value

/-- **`RingWeight::apply` is the scaled `Φ`**, for images that are a scalar times
`coordinate_weights`'. -/
theorem apply_phi_spec (rw : ring_switch.RingWeight) (value : F192) (lam : E) (f g : List E)
    (hphi : es rw.phi.val = (List.range 192).map fun w ↦ lam * ringPhi f g (unitE w)) :
    ∃ r, ring_switch.RingWeight.apply rw value = ok r ∧
      toE r = lam * ringPhi f g (toE value) := by
  obtain ⟨r, hr, hrv⟩ := apply_eq rw value
  refine ⟨r, hr, ?_⟩
  rw [hrv, hphi, ← ringPhi_coords f g lam value]
  refine congrArg sumE (List.map_congr_left fun w hw ↦ ?_)
  have hw' : w < 192 := List.mem_range.1 (List.mem_filter.1 hw).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw']
  rfl

end PcsProofs.RingSwitch
