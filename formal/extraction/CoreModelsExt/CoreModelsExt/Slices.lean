-- Arrays, slices and `Vec`.
module
public import Aeneas
public import CoreModels
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

namespace CoreModels

/-! ## Arrays -/

/-- `<&[T; N]>::try_from(&[T])`: the slice as an array when it has `N` elements. -/
def core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from {T : Type}
    (N : Std.Usize) (s : Slice T) :
    RustM (core.result.Result (Std.Array T N) core.array.TryFromSliceError) :=
  if h : s.val.length = N.val then ok (.Ok (Std.Array.make N s.val h)) else ok (.Err ())

/-- `<&[T; N]>::into_iter`: the iterator over the array as a slice. -/
def core.SharedAArray.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T : Type}
    {N : Std.Usize} (self : Std.Array T N) : RustM (core.slice.iter.Iter T) := do
  let s ← core.array.Array.as_slice self
  core.slice.Slice.iter s

/-- `IntoIterator for &[T; N]`. -/
def core.SharedAArray.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter (T : Type)
    (N : Std.Usize) :
    core.iter.traits.collect.IntoIterator (Std.Array T N) T (core.slice.iter.Iter T) where
  iteratorIteratorInst := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T
  into_iter := core.SharedAArray.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter

/-- `<[[T; N]]>::as_flattened`: the arrays' elements in order. -/
def core.slice.SliceArray.as_flattened {T : Type} {N : Std.Usize} (self : Slice (Array T N)) :
    RustM (Slice T) :=
  let flat := (self.val.map Array.val).flatten
  if h : flat.length ≤ Usize.max then ok (Slice.from flat h) else fail .panic

/-- `Vec::<[T; N]>::into_flattened`: the arrays' elements in order. A `Vec` is its slice here. -/
def alloc.vec.VecArray.into_flattened {T : Type} {N : Std.Usize}
    (self : alloc.vec.Vec (Std.Array T N)) : RustM (alloc.vec.Vec T) :=
  core.slice.SliceArray.as_flattened self

/-- `<[[T; N]]>::as_flattened_mut`, assumed: the arrays' elements in order, and the back
function regrouping the flat slice into the arrays. -/
opaque core.slice.SliceArray.as_flattened_mut {T : Type} {N : Std.Usize}
    (self : Slice (Array T N)) : RustM (Slice T × (Slice T → Slice (Array T N)))

/-! ## Slices and vectors -/

/-- `Default for &[T]`: the empty slice. -/
def core.Shared0Slice.Insts.CoreDefaultDefault (T : Type) : core.default.Default (Slice T) where
  default := ok (Slice.new T)

/-- `<[T]>::split_first_chunk::<N>`: the first `N` elements as an array and the rest of the
slice, or `None` when the slice has fewer than `N` elements. -/
def core.slice.Slice.split_first_chunk {T : Type} (N : Std.Usize) (self : Slice T) :
    RustM (core.option.Option (Std.Array T N × Slice T)) :=
  if h : N.val ≤ self.val.length then
    ok (.Some (Std.Array.make N (self.val.take N.val) (by simp [h]), self.drop N))
  else ok .None

/-- `<[T]>::first_chunk::<N>`: the first `N` elements as an array, or `None` when the slice has
fewer than `N` elements. -/
def core.slice.Slice.first_chunk {T : Type} (N : Std.Usize) (self : Slice T) :
    RustM (core.option.Option (Std.Array T N)) :=
  if h : N.val ≤ self.val.length then
    ok (.Some (Std.Array.make N (self.val.take N.val) (by simp [h])))
  else ok .None

/-- `<[T]>::as_chunks::<N>`: the slice's whole chunks of `N` elements, in order, and the
elements left over, fewer than `N`. Panics when `N` is zero. -/
def core.slice.Slice.as_chunks {T : Type} (N : Std.Usize) (self : Slice T) :
    RustM (Slice (Std.Array T N) × Slice T) :=
  if N.val = 0 then fail .panic
  else
    let count := self.val.length / N.val
    let chunks : List (Std.Array T N) := (List.finRange count).map fun i =>
      Std.Array.make N ((self.val.drop (i.val * N.val)).take N.val) (by
        have := Nat.mul_le_of_le_div N.val (i.val + 1) self.val.length i.isLt
        simp only [List.length_take, List.length_drop]
        rw [Nat.add_mul] at this
        omega)
    have hchunks : chunks.length ≤ Usize.max := by
      have := Nat.div_le_self self.val.length N.val
      have := self.property
      simp only [chunks, List.length_map, List.length_finRange]
      omega
    have hrest : (self.val.drop (count * N.val)).length ≤ Usize.max := by
      have := self.property
      simp only [List.length_drop]
      omega
    ok (Slice.from chunks hchunks, Slice.from (self.val.drop (count * N.val)) hrest)

/-- `<&Vec<T>>::into_iter`: the vector's slice iterator. CoreModels has the method and not the
instance. -/
def alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter (T : Type) :
    core.iter.traits.collect.IntoIterator (alloc.vec.Vec T) T (core.slice.iter.Iter T) where
  iteratorIteratorInst := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T
  into_iter := alloc.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter

/-- The loop of `Vec::extend`: pushes each item the iterator yields, in order, until it ends. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop {T IntoIter : Type}
    (IteratorInst : core.iter.traits.iterator.Iterator IntoIter T) (it : IntoIter)
    (self : alloc.vec.Vec T) : RustM (alloc.vec.Vec T) := do
  let (o, it1) ← IteratorInst.next it
  match o with
  | .None => ok self
  | .Some x =>
    let self1 ← alloc.vec.Vec.push self x
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop IteratorInst it1 self1
partial_fixpoint

/-- `Vec::extend`: the vector with the iterator's items pushed, in order. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T I IntoIter : Type}
    (IntoIteratorInst : core.iter.traits.collect.IntoIterator I T IntoIter)
    (self : alloc.vec.Vec T) (iter : I) : RustM (alloc.vec.Vec T) := do
  let it ← IntoIteratorInst.into_iter iter
  alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend_loop
    IntoIteratorInst.iteratorIteratorInst it self

/-- `Vec::<T>::extend` of an iterator over `&T`, `T: Copy`: the items copied and pushed, in
order. A shared reference is its value here, so it is `extend`. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend {T I IntoIter : Type}
    (_ : core.marker.Copy T)
    (IntoIteratorInst : core.iter.traits.collect.IntoIterator I T IntoIter)
    (self : alloc.vec.Vec T) (iter : I) : RustM (alloc.vec.Vec T) :=
  alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend IntoIteratorInst self iter

/-- `<[T]>::sort_unstable`: the slice sorted ascending by `Ord::cmp`. -/
opaque core.slice.Slice.sort_unstable {T : Type} (OrdInst : core.cmp.Ord T) :
    Slice T → RustM (Slice T)

/-- `Vec::dedup`: each run of consecutive equal elements cut down to its first. -/
opaque alloc.vec.Vec.dedup {T : Type} (PartialEqInst : core.cmp.PartialEq T T) :
    alloc.vec.Vec T → RustM (alloc.vec.Vec T)

end CoreModels
