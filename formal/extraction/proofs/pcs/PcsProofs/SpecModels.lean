import PcsProofs.PoolSpec
import PcsProofs.GrindSpec

/-!
# The trusted specifications are satisfiable

`PoolSpec.lean` and `GrindSpec.lean` are axioms about opaque Rust items, so nothing in the package
shows that they can hold together: a specification that asked too much would prove everything.
This file shows they cannot contradict each other.

Each specification has a predicate here over the type of its item, its statement with the item
made a variable (`MapCollectSpec`, `MapReduceSpec`, `FilledSpec`, `NumThreadsSpec`,
`GrindZeroSpec`, `GrindLeastSpec`). A theorem `..._at_item` gives the predicate at the opaque
item by the specification itself, with no rewriting: the predicate at the item and the
specification's statement are one proposition up to unfolding, so a change to a specification
that its predicate does not follow stops this file from building.

Each item then has a sequential model, a Lean definition of the item's type that uses no opaque
item: the list of the tasks' results in order, their fold from the identity, a list of copies, a
thread count of one, the least passing nonce. Each model is proved to satisfy its predicate, and
`specs_satisfiable` gives the six predicates one assignment of models.

The models are not the Rust: nothing here says the pool or the grind computes them. They show
only that the axioms, taken together, have a model, so that no contradiction follows from them
alone.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PcsProofs.SpecModels

open fiat_shamir_prover
open PcsProofs.Grind (Passes)

/-! ## The predicates -/

/-- `Pool.map_collect_spec`'s statement of an item `mc` of `stable_parallel.map_collect`'s
type. -/
def MapCollectSpec
    (mc : ∀ {T F : Type}, core.ops.function.Fn F Std.Usize T → Std.Usize → F →
      RustM (alloc.vec.Vec T)) : Prop :=
  ∀ {T F : Type} (inst : core.ops.function.Fn F Std.Usize T) (n : Std.Usize) (f : F)
    (g : Nat → T), (∀ i : Std.Usize, i.val < n.val → inst.call f i = ok (g i.val)) →
    ∃ v, mc inst n f = ok v ∧ v.val = (List.range n.val).map g

/-- `Pool.map_reduce_spec`'s statement of an item `mr` of `stable_parallel.map_reduce`'s type. -/
def MapReduceSpec
    (mr : ∀ {T ID M R : Type}, core.ops.function.FnOnce ID Unit T →
      core.ops.function.Fn M Std.Usize T → core.ops.function.Fn R (T × T) T →
      Std.Usize → ID → M → R → RustM T) : Prop :=
  ∀ {T ID M R : Type} (instId : core.ops.function.FnOnce ID Unit T)
    (instM : core.ops.function.Fn M Std.Usize T) (instR : core.ops.function.Fn R (T × T) T)
    (n : Std.Usize) (identity : ID) (map : M) (reduce : R) (e : T) (g : Nat → T)
    (op : T → T → T),
    instId.call_once identity () = ok e →
    (∀ i : Std.Usize, i.val < n.val → instM.call map i = ok (g i.val)) →
    (∀ a b, instR.call reduce (a, b) = ok (op a b)) →
    (∀ a b c, op (op a b) c = op a (op b c)) → (∀ a b, op a b = op b a) →
    (∀ a, op e a = a) →
    mr instId instM instR n identity map reduce =
      ok ((List.range n.val).foldl (fun acc i ↦ op acc (g i)) e)

/-- `Pool.filled_spec`'s statement of an item `fl` of `stable_parallel.filled`'s type. -/
def FilledSpec
    (fl : ∀ {T : Type}, core.marker.Copy T → Std.Usize → T → RustM (alloc.vec.Vec T)) :
    Prop :=
  ∀ {T : Type} (inst : core.marker.Copy T) (n : Std.Usize) (x : T),
    ∃ v, fl inst n x = ok v ∧ v.val = List.replicate n.val x

/-- `Pool.num_threads_spec`'s statement of an item `nt` of `stable_parallel.num_threads`'s
type. -/
def NumThreadsSpec (nt : RustM Std.Usize) : Prop :=
  ∃ n : Std.Usize, nt = ok n ∧ 0 < n.val

/-- `Grind.grind_zero`'s statement of an item `gr` of `FiatShamirState.grind`'s type. -/
def GrindZeroSpec
    (gr : ∀ {F S : Type}, Scalar F → Search S → FiatShamirState F → Std.U32 →
      RustM (Option Std.U64 × FiatShamirState F)) : Prop :=
  ∀ {F S : Type} (sc : Scalar F) (se : Search S) (fs : FiatShamirState F),
    gr sc se fs 0#u32 = ok (none, fs)

/-- `Grind.grind_least`'s statement of an item `gr` of `FiatShamirState.grind`'s type. -/
def GrindLeastSpec
    (gr : ∀ {F S : Type}, Scalar F → Search S → FiatShamirState F → Std.U32 →
      RustM (Option Std.U64 × FiatShamirState F)) : Prop :=
  ∀ {F S : Type} (sc : Scalar F) (se : Search S) (fs : FiatShamirState F) (bits : Std.U32)
    (n : Std.U64), 0 < bits.val ∧ bits.val < 64 → n.val < 2 ^ 63 → Passes sc fs bits n →
    (∀ m : Std.U64, m.val < n.val → ¬ Passes sc fs bits m) →
    gr sc se fs bits = (do
      let z ← sc.from_limbs (Array.make 3#usize [n, 0#u64, 0#u64])
      let fs1 ← FiatShamirState.absorb sc fs z DS_POW_NONCE
      let (c, fs2) ← FiatShamirState.duplex sc fs1
      ok (some n, { fs2 with ground := some c }))

/-! ## Each specification is its predicate at the opaque item

Each proof is the specification with every argument left as it is (`@`), so the elaborator fills
nothing in: the kernel takes the specification's statement for the predicate at the item. -/

theorem mapCollectSpec_at_item : MapCollectSpec stable_parallel.map_collect :=
  @Pool.map_collect_spec

theorem mapReduceSpec_at_item : MapReduceSpec stable_parallel.map_reduce :=
  @Pool.map_reduce_spec

theorem filledSpec_at_item : FilledSpec stable_parallel.filled :=
  @Pool.filled_spec

theorem numThreadsSpec_at_item : NumThreadsSpec stable_parallel.num_threads :=
  @Pool.num_threads_spec

theorem grindZeroSpec_at_item : GrindZeroSpec FiatShamirState.grind :=
  @Grind.grind_zero

theorem grindLeastSpec_at_item : GrindLeastSpec FiatShamirState.grind :=
  @Grind.grind_least

/-! ## The sequential models -/

/-- The index `i` as a `usize`, for `i` in range. -/
def index (i : Nat) : Std.Usize := ⟨BitVec.ofNat _ i⟩

/-- The nonce `k` as a `u64`, for `k` in range. -/
def nonce (k : Nat) : Std.U64 := ⟨BitVec.ofNat _ k⟩

/-- The tasks of the listed indices in order, their results listed. -/
def mapList {T : Type} (task : Std.Usize → RustM T) : List Nat → RustM (List T)
  | [] => ok []
  | i :: l => do
    let x ← task (index i)
    let xs ← mapList task l
    ok (x :: xs)

/-- The tasks of the listed indices in order, each result reduced into the accumulator. -/
def foldList {T : Type} (task : Std.Usize → RustM T) (reduce : T × T → RustM T) :
    List Nat → T → RustM T
  | [], acc => ok acc
  | i :: l, acc => do
    let x ← task (index i)
    let acc ← reduce (acc, x)
    foldList task reduce l acc

/-- `map_collect` on one thread: the tasks `0` to `n - 1` in order. -/
def seqMapCollect {T F : Type} (inst : core.ops.function.Fn F Std.Usize T) (n : Std.Usize)
    (f : F) : RustM (alloc.vec.Vec T) := do
  let l ← mapList (inst.call f) (List.range n.val)
  if h : l.length ≤ Std.Usize.max then ok (Slice.from l h) else fail .panic

/-- `map_reduce` on one thread: the tasks `0` to `n - 1` in order, folded from `identity()`. -/
def seqMapReduce {T ID M R : Type} (instId : core.ops.function.FnOnce ID Unit T)
    (instM : core.ops.function.Fn M Std.Usize T) (instR : core.ops.function.Fn R (T × T) T)
    (n : Std.Usize) (identity : ID) (map : M) (reduce : R) : RustM T := do
  let e ← instId.call_once identity ()
  foldList (instM.call map) (instR.call reduce) (List.range n.val) e

/-- `filled`: `n` copies of `x`. -/
def seqFilled {T : Type} (_ : core.marker.Copy T) (n : Std.Usize) (x : T) :
    RustM (alloc.vec.Vec T) :=
  if h : (List.replicate n.val x).length ≤ Std.Usize.max then
    ok (Slice.from (List.replicate n.val x) h)
  else fail .panic

/-- `num_threads`: one thread. -/
def seqNumThreads : RustM Std.Usize := ok 1#usize

open Classical in
/-- `grind` as a search of the nonces in order: nothing for zero bits, and otherwise the first
nonce that passes, absorbed and permuted as the Rust does. With no passing nonce it fails. -/
noncomputable def seqGrind {F S : Type} (sc : Scalar F) (_ : Search S) (fs : FiatShamirState F)
    (bits : Std.U32) : RustM (Option Std.U64 × FiatShamirState F) :=
  if bits.val = 0 then ok (none, fs)
  else if h : ∃ k, Passes sc fs bits (nonce k) then do
    let n := nonce (Nat.find h)
    let z ← sc.from_limbs (Array.make 3#usize [n, 0#u64, 0#u64])
    let fs1 ← FiatShamirState.absorb sc fs z DS_POW_NONCE
    let (c, fs2) ← FiatShamirState.duplex sc fs1
    ok (some n, { fs2 with ground := some c })
  else fail .panic

/-! ## The models satisfy the predicates -/

theorem index_val (i : Std.Usize) : index i.val = i := by
  cases i
  simp only [index, UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem nonce_val (n : Std.U64) : nonce n.val = n := by
  cases n
  simp only [nonce, UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem val_nonce {k : Nat} (h : k < 2 ^ 64) : (nonce k).val = k := by
  simp only [nonce, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem mapList_eq {T : Type} (task : Std.Usize → RustM T) (n : Std.Usize) (g : Nat → T)
    (h : ∀ i : Std.Usize, i.val < n.val → task i = ok (g i.val)) (l : List Nat)
    (hl : ∀ i ∈ l, i < n.val) : mapList task l = ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : i < n.val := hl i (by simp)
    have hidx : (index i).val = i := by
      simp only [index, UScalar.val, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans hi n.bv.isLt)
    have ht : task (index i) = ok (g i) := by
      have := h (index i) (by rw [hidx]; exact hi)
      rwa [hidx] at this
    simp [mapList, ht, ih fun j hj ↦ hl j (by simp [hj])]

theorem foldList_eq {T : Type} (task : Std.Usize → RustM T) (reduce : T × T → RustM T)
    (n : Std.Usize) (g : Nat → T) (op : T → T → T)
    (h : ∀ i : Std.Usize, i.val < n.val → task i = ok (g i.val))
    (hred : ∀ a b, reduce (a, b) = ok (op a b)) (l : List Nat) (hl : ∀ i ∈ l, i < n.val)
    (acc : T) : foldList task reduce l acc = ok (l.foldl (fun acc i ↦ op acc (g i)) acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih =>
    have hi : i < n.val := hl i (by simp)
    have hidx : (index i).val = i := by
      simp only [index, UScalar.val, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans hi n.bv.isLt)
    have ht : task (index i) = ok (g i) := by
      have := h (index i) (by rw [hidx]; exact hi)
      rwa [hidx] at this
    simp [foldList, ht, hred, ih (fun j hj ↦ hl j (by simp [hj]))]

theorem seqMapCollect_spec : MapCollectSpec seqMapCollect := by
  intro T F inst n f g h
  have hn : n.val ≤ Std.Usize.max := by scalar_tac
  have hl : ((List.range n.val).map g).length ≤ Std.Usize.max := by
    simpa only [List.length_map, List.length_range] using hn
  refine ⟨Slice.from _ hl, ?_, Slice.from_val _ hl⟩
  simp [seqMapCollect, mapList_eq (inst.call f) n g h _ (fun i hi ↦ List.mem_range.mp hi), hn]

theorem seqMapReduce_spec : MapReduceSpec seqMapReduce := by
  intro T ID M R instId instM instR n identity map reduce e g op hid hmap hred _ _ _
  simp [seqMapReduce, hid,
    foldList_eq (instM.call map) (instR.call reduce) n g op hmap hred _
      (fun i hi ↦ List.mem_range.mp hi)]

theorem seqFilled_spec : FilledSpec seqFilled := by
  intro T inst n x
  have hn : n.val ≤ Std.Usize.max := by scalar_tac
  have hl : (List.replicate n.val x).length ≤ Std.Usize.max := by
    simpa only [List.length_replicate] using hn
  exact ⟨Slice.from _ hl, by simp [seqFilled, hn], Slice.from_val _ hl⟩

theorem seqNumThreads_spec : NumThreadsSpec seqNumThreads :=
  ⟨1#usize, rfl, by decide⟩

theorem seqGrind_zero : GrindZeroSpec seqGrind := by
  intro F S sc se fs
  simp [seqGrind]

theorem seqGrind_least : GrindLeastSpec seqGrind := by
  intro F S sc se fs bits n hbits _ hpass hleast
  classical
  have h : ∃ k, Passes sc fs bits (nonce k) := ⟨n.val, by rwa [nonce_val]⟩
  have hle : Nat.find h ≤ n.val := Nat.find_min' h (by rwa [nonce_val])
  have hfind : nonce (Nat.find h) = n := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hv : (nonce (Nat.find h)).val = Nat.find h := val_nonce (lt_trans hlt n.bv.isLt)
      exact absurd (Nat.find_spec h) (hleast _ (by rw [hv]; exact hlt))
    · rw [heq, nonce_val]
  have hne : bits.val ≠ 0 := Nat.pos_iff_ne_zero.mp hbits.1
  simp only [seqGrind, hne, ↓reduceIte, h, ↓reduceDIte, hfind]

/-! ## Together -/

/-- **The trusted specifications have a model**: one assignment of sequential models to the pool's
entry points and the grind satisfies every specification of `PoolSpec.lean` and
`GrindSpec.lean`. -/
theorem specs_satisfiable :
    ∃ (mc : ∀ {T F : Type}, core.ops.function.Fn F Std.Usize T → Std.Usize → F →
        RustM (alloc.vec.Vec T))
      (mr : ∀ {T ID M R : Type}, core.ops.function.FnOnce ID Unit T →
        core.ops.function.Fn M Std.Usize T → core.ops.function.Fn R (T × T) T →
        Std.Usize → ID → M → R → RustM T)
      (fl : ∀ {T : Type}, core.marker.Copy T → Std.Usize → T → RustM (alloc.vec.Vec T))
      (nt : RustM Std.Usize)
      (gr : ∀ {F S : Type}, Scalar F → Search S → FiatShamirState F → Std.U32 →
        RustM (Option Std.U64 × FiatShamirState F)),
      MapCollectSpec mc ∧ MapReduceSpec mr ∧ FilledSpec fl ∧ NumThreadsSpec nt ∧
        GrindZeroSpec gr ∧ GrindLeastSpec gr :=
  ⟨seqMapCollect, seqMapReduce, seqFilled, seqNumThreads, seqGrind, seqMapCollect_spec,
    seqMapReduce_spec, seqFilled_spec, seqNumThreads_spec, seqGrind_zero, seqGrind_least⟩

end PcsProofs.SpecModels
