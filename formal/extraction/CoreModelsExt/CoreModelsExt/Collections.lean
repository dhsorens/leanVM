-- Ordered and hashed maps and sets. `BTreeMap` is its entries in key order; the hashed ones are assumed, their types and operations opaque.
module
public import Aeneas
public import CoreModels
public import CoreModelsExt.Strings
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

namespace CoreModels

/-! Dictionaries exist at every type: the witnesses `opaque` needs, nothing more. -/

/-- Some `Ord` dictionary exists at every type: the witness `opaque` needs, nothing more. -/
local instance {X : Type} : Inhabited (core.cmp.Ord X) :=
  let eq : core.cmp.PartialEq X X := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }
  ⟨{ EqInst := { PartialEqInst := eq }
     PartialOrdInst :=
       { PartialEqInst := eq, partial_cmp := fun _ _ => ok .None, lt := fun _ _ => ok false,
         le := fun _ _ => ok true, gt := fun _ _ => ok false, ge := fun _ _ => ok true }
     cmp := fun _ _ => ok .Equal }⟩

local instance {X : Type} : Inhabited (core.hash.Hash X) := ⟨{ hash := fun _ _ h => ok h }⟩

local instance {X : Type} : Inhabited (core.default.Default X) := ⟨{ default := default }⟩

local instance {X Y : Type} : Inhabited (core.borrow.Borrow X Y) := ⟨{ borrow := fun _ => default }⟩

/-! ## `BTreeMap` -/

/-- `Clone` for the global allocator, the `A: Allocator + Clone` bound of `BTreeMap`'s methods. -/
def alloc.alloc.Global.Insts.CoreAllocAllocatorClone : core.clone.Clone alloc.alloc.Global where
  clone := fun g => ok g
  clone_from := fun _ g => ok g

/-- Two lists compared as Rust compares slices, lexicographically: the first pair of elements
that `cmp` tells apart decides, and of two lists that agree as far as the shorter goes, the
shorter is less. -/
def alloc.vec.Vec.Insts.CoreCmpOrd.cmp_lists {T : Type} (OrdInst : core.cmp.Ord T) :
    List T → List T → RustM core.cmp.Ordering
  | [], [] => ok .Equal
  | [], _ :: _ => ok .Less
  | _ :: _, [] => ok .Greater
  | a :: rest, b :: others => do
    let order ← OrdInst.cmp a b
    match order with
    | .Equal => alloc.vec.Vec.Insts.CoreCmpOrd.cmp_lists OrdInst rest others
    | _ => ok order

/-- Two lists compared by `partial_cmp`, lexicographically as `cmp_lists` does; a pair of
elements that `partial_cmp` does not order leaves the lists unordered. -/
def alloc.vec.Vec.Insts.CoreCmpOrd.partial_cmp_lists {T : Type} (OrdInst : core.cmp.Ord T) :
    List T → List T → RustM (core.option.Option core.cmp.Ordering)
  | [], [] => ok (.Some .Equal)
  | [], _ :: _ => ok (.Some .Less)
  | _ :: _, [] => ok (.Some .Greater)
  | a :: rest, b :: others => do
    let order ← OrdInst.PartialOrdInst.partial_cmp a b
    match order with
    | .Some .Equal => alloc.vec.Vec.Insts.CoreCmpOrd.partial_cmp_lists OrdInst rest others
    | _ => ok order

/-- Whether two lists have as many elements, equal pair by pair under `eq`. -/
def alloc.vec.Vec.Insts.CoreCmpOrd.eq_lists {T : Type} (OrdInst : core.cmp.Ord T) :
    List T → List T → RustM Bool
  | [], [] => ok true
  | [], _ :: _ => ok false
  | _ :: _, [] => ok false
  | a :: rest, b :: others => do
    let equal ← OrdInst.EqInst.PartialEqInst.eq a b
    if equal then alloc.vec.Vec.Insts.CoreCmpOrd.eq_lists OrdInst rest others else ok false

/-- `Ord` for `Vec<T, A>`, lexicographic: the order of `BTreeMap`'s keys. `lt`, `le`, `gt` and
`ge` read `partial_cmp`, as the trait's default methods do. -/
def alloc.vec.Vec.Insts.CoreCmpOrd (_A : Type) {T : Type} (OrdInst : core.cmp.Ord T) :
    core.cmp.Ord (alloc.vec.Vec T) :=
  let eq : core.cmp.PartialEq (alloc.vec.Vec T) (alloc.vec.Vec T) :=
    { eq := fun a b => alloc.vec.Vec.Insts.CoreCmpOrd.eq_lists OrdInst a.val b.val
      ne := fun a b => do
        let equal ← alloc.vec.Vec.Insts.CoreCmpOrd.eq_lists OrdInst a.val b.val
        ok !equal }
  let partial_cmp := fun (a b : alloc.vec.Vec T) =>
    alloc.vec.Vec.Insts.CoreCmpOrd.partial_cmp_lists OrdInst a.val b.val
  { EqInst := { PartialEqInst := eq }
    PartialOrdInst :=
      { PartialEqInst := eq
        partial_cmp := partial_cmp
        lt := fun a b => do
          let order ← partial_cmp a b
          ok (order matches .Some .Less)
        le := fun a b => do
          let order ← partial_cmp a b
          ok (order matches .Some .Less | .Some .Equal)
        gt := fun a b => do
          let order ← partial_cmp a b
          ok (order matches .Some .Greater)
        ge := fun a b => do
          let order ← partial_cmp a b
          ok (order matches .Some .Greater | .Some .Equal) }
    cmp := fun a b => alloc.vec.Vec.Insts.CoreCmpOrd.cmp_lists OrdInst a.val b.val }

/-- `BTreeMap<K, V, A>`: its entries, in ascending order of their keys. The operations below
keep them so, each under the `Ord` it is given, and no two entries have keys that `Ord` calls
equal. They compare a key with the entries in order, not as the standard library's tree does, so
they are the standard library's for an `Ord` whose `cmp` returns. -/
structure alloc.collections.btree.map.BTreeMap (K V A : Type) where
  entries : List (K × V)

/-- `btree_map::Iter`: the entries it has yet to yield, in order. -/
structure alloc.collections.btree.map.Iter (K V : Type) where
  rest : List (K × V)

/-- `btree_map::Entry`, a map seen from one key: the entries below the key, the key, the
entry that holds it if the map has one (`Occupied`, or else `Vacant`), and the entries above. -/
structure alloc.collections.btree.map.entry.Entry (K V A : Type) where
  below : List (K × V)
  key : K
  occupied : Option (K × V)
  above : List (K × V)

/-- The search every keyed operation makes, `key.cmp(k)` against each entry in order: the
entries whose keys are less than `key`, the entry whose key equals it if there is one, and the
entries after. -/
def alloc.collections.btree.map.BTreeMap.split {K V : Type} (OrdInst : core.cmp.Ord K) (key : K) :
    List (K × V) → RustM (List (K × V) × Option (K × V) × List (K × V))
  | [] => ok ([], none, [])
  | (k, v) :: rest => do
    let order ← OrdInst.cmp key k
    match order with
    | .Less => ok ([], none, (k, v) :: rest)
    | .Equal => ok ([], some (k, v), rest)
    | .Greater =>
      let (below, found, above) ← alloc.collections.btree.map.BTreeMap.split OrdInst key rest
      ok ((k, v) :: below, found, above)

/-- `BTreeMap::new`, the empty map. -/
def alloc.collections.btree.map.BTreeMapKVGlobal.new (K V : Type) :
    RustM (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=
  ok { entries := [] }

/-- `BTreeMap::default`, the empty map. -/
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    (K V : Type) : RustM (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=
  ok { entries := [] }

/-- `BTreeMap::from([(K, V); N])`: the pairs' map. Of pairs whose keys are equal the last is
kept, its key with its value, as the standard library keeps it after its stable sort. -/
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreConvertFromArrayPairN.from
    {K V : Type} {N : Std.Usize} (OrdInst : core.cmp.Ord K) (entries : Aeneas.Std.Array (K × V) N) :
    RustM (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) := do
  let sorted ← entries.val.foldlM (init := ([] : List (K × V))) fun sorted (key, value) => do
    let (below, _, above) ← alloc.collections.btree.map.BTreeMap.split OrdInst key sorted
    ok (below ++ (key, value) :: above)
  ok { entries := sorted }

/-- `BTreeMap::clone`: each entry's key and value cloned, in order. -/
def alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone {K V A : Type}
    (CloneK : core.clone.Clone K) (CloneV : core.clone.Clone V) (_CloneA : core.clone.Clone A)
    (self : alloc.collections.btree.map.BTreeMap K V A) :
    RustM (alloc.collections.btree.map.BTreeMap K V A) := do
  let entries ← self.entries.mapM fun (key, value) => do
    let key ← CloneK.clone key
    let value ← CloneV.clone value
    ok (key, value)
  ok { entries }

/-- `BTreeMap::iter`: the entries in ascending order of their keys. -/
def alloc.collections.btree.map.BTreeMap.iter {K V A : Type} (_CloneA : core.clone.Clone A)
    (self : alloc.collections.btree.map.BTreeMap K V A) :
    RustM (alloc.collections.btree.map.Iter K V) :=
  ok { rest := self.entries }

/-- `<&BTreeMap>::into_iter`, which is `iter`. -/
def alloc.SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    {K V A : Type} (_CloneA : core.clone.Clone A) (self : alloc.collections.btree.map.BTreeMap K V A) :
    RustM (alloc.collections.btree.map.Iter K V) :=
  ok { rest := self.entries }

/-- `Iterator::next` of `btree_map::Iter`: the first entry left, if any. -/
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    {K V : Type} (self : alloc.collections.btree.map.Iter K V) :
    RustM (core.option.Option (K × V) × alloc.collections.btree.map.Iter K V) :=
  match self.rest with
  | [] => ok (.None, self)
  | entry :: rest => ok (.Some entry, { rest })

/-- The `Iterator` of `btree_map::Iter`, over its entries in key order. -/
@[reducible]
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    (K V : Type) :
    core.iter.traits.iterator.Iterator (alloc.collections.btree.map.Iter K V) (K × V) where
  next := alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next

/-- `BTreeMap::entry`: the map seen from `key`, and the map an entry gives back, which holds
the entry's own pair, if it has one, between the entries below and above. -/
def alloc.collections.btree.map.BTreeMap.entry {K V A : Type} (_CloneA : core.clone.Clone A)
    (OrdInst : core.cmp.Ord K) (self : alloc.collections.btree.map.BTreeMap K V A) (key : K) :
    RustM (alloc.collections.btree.map.entry.Entry K V A ×
      (alloc.collections.btree.map.entry.Entry K V A → alloc.collections.btree.map.BTreeMap K V A)) := do
  let (below, occupied, above) ← alloc.collections.btree.map.BTreeMap.split OrdInst key self.entries
  ok ({ below, key, occupied, above },
    fun entry => { entries := entry.below ++ entry.occupied.toList ++ entry.above })

/-- `Entry::or_default`: the value of an occupied entry, under the key the map holds; a vacant
one takes the default value under the entry's key. The entry given back holds the value written
through the reference. -/
def alloc.collections.btree.map.entry.Entry.or_default {K V A : Type} (_OrdInst : core.cmp.Ord K)
    (DefaultInst : core.default.Default V) (_CloneA : core.clone.Clone A)
    (self : alloc.collections.btree.map.entry.Entry K V A) :
    RustM (V × (V → alloc.collections.btree.map.entry.Entry K V A)) :=
  match self.occupied with
  | some (key, value) => ok (value, fun value => { self with occupied := some (key, value) })
  | none => do
    let value ← DefaultInst.default
    ok (value, fun value => { self with occupied := some (self.key, value) })

/-! ## Hashing -/

/-- `core::hash::BuildHasher`, a dictionary whose methods are not modelled: the hashed
collections' operations that would call them are opaque. -/
structure core.hash.BuildHasher (Self : Type) where

/-- `Hash` for `String`, its bytes then `0xff`. -/
opaque alloc.string.String.Insts.CoreHashHash : core.hash.Hash alloc.string.String

/-- `Hash` for `str`, its bytes then `0xff`. -/
opaque core.Str.Insts.CoreHashHash : core.hash.Hash Str

/-- `std::hash::RandomState`, the default hasher builder. -/
opaque std.hash.random.RandomState : Type

/-- `RandomState: Default`, freshly seeded keys. -/
opaque std.hash.random.RandomState.Insts.CoreDefaultDefault :
  core.default.Default std.hash.random.RandomState

/-- `RandomState: Clone`. -/
def std.hash.random.RandomState.Insts.CoreCloneClone : core.clone.Clone std.hash.random.RandomState where
  clone := fun s => ok s
  clone_from := fun _ s => ok s

/-- `RandomState: BuildHasher<Hasher = DefaultHasher>`. -/
def std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher :
  core.hash.BuildHasher std.hash.random.RandomState := {}

/-! ## `HashMap` and `HashSet` -/

opaque std.collections.hash.map.HashMap (K V S A : Type) : Type

opaque std.collections.hash.set.HashSet (T S A : Type) : Type

/-- `HashMap::default`, the empty map. -/
opaque std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default {S : Type}
    (K V : Type) (DefaultS : core.default.Default S) :
    RustM (std.collections.hash.map.HashMap K V S alloc.alloc.Global)

/-- `HashMap: Clone`, entry by entry. -/
opaque std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone {K V S A : Type}
    (CloneK : core.clone.Clone K) (CloneV : core.clone.Clone V) (CloneS : core.clone.Clone S)
    (CloneA : core.clone.Clone A) (self : std.collections.hash.map.HashMap K V S A) :
    RustM (std.collections.hash.map.HashMap K V S A)

/-- `HashMap::get`: the value at a key, if any. -/
opaque std.collections.hash.map.HashMap.get {K V S Q : Type} (EqK : core.cmp.Eq K)
    (HashK : core.hash.Hash K) (BuildS : core.hash.BuildHasher S) (BorrowKQ : core.borrow.Borrow K Q)
    (HashQ : core.hash.Hash Q) (EqQ : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S alloc.alloc.Global) (k : Q) :
    RustM (core.option.Option V)

/-- `HashMap::get_mut`: the value at a key, if any, and the map with it written back. -/
opaque std.collections.hash.map.HashMap.get_mut {K V S Q : Type} (EqK : core.cmp.Eq K)
    (HashK : core.hash.Hash K) (BuildS : core.hash.BuildHasher S) (BorrowKQ : core.borrow.Borrow K Q)
    (HashQ : core.hash.Hash Q) (EqQ : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S alloc.alloc.Global) (k : Q) :
    RustM (core.option.Option V ×
      (core.option.Option V → std.collections.hash.map.HashMap K V S alloc.alloc.Global))

/-- `map[k]`: the value at a key, panicking when it is absent. -/
opaque std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index {K V S Q : Type}
    (EqK : core.cmp.Eq K) (HashK : core.hash.Hash K) (BorrowKQ : core.borrow.Borrow K Q)
    (EqQ : core.cmp.Eq Q) (HashQ : core.hash.Hash Q) (BuildS : core.hash.BuildHasher S)
    (self : std.collections.hash.map.HashMap K V S alloc.alloc.Global) (k : Q) : RustM V

end CoreModels
