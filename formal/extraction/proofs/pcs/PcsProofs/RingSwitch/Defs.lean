import PcsProofs.Reps
import PcsProofs.Field

/-!
# The ring switch's map: how its values are read

The coordinate `w = 64 j + i` of `E` is bit `i` of limb `j` (`unitE`, `bitOf`), and the map's
sixteen challenges are the statement's `f`, the first eight, then `g` (`fOf`, `gOf`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters LeanVM.Protocol.Verifier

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

end PcsProofs.RingSwitch
