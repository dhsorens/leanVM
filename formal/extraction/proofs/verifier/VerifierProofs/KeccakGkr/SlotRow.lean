import VerifierProofs.KeccakGkr.Shape
import VerifierProofs.KeccakGkr.Sums

/-!
# A claim's weights on the slices of `q_keccak`

`slot_row` against the statement's `keccakSlotRow`: three loops, over the segments the claim
speaks of, the lanes of a state and the bits of a lane, each adding to a row of `64` weights.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

/-- A row of `64` weights stands for the scalars `g`, slice by slice. -/
def SlotRowIs (row : Array field.E 64#usize) (g : ℕ → E) : Prop :=
  ∀ z < 64, row.val[z]?.map toE = some (g z)

/-- `&mut a[i]` within the array: the entry, and the array with it written. -/
theorem array_index_mut_set {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < a.val.length) :
    ∃ x, Array.index_mut_usize a i = ok (x, a.set i) ∧ a.val[i.val]? = some x := by
  obtain ⟨x, hx, hxv⟩ := Layout.array_index a i h
  refine ⟨x, ?_, hxv⟩
  unfold Array.index_mut_usize
  exact (bind_of_eq hx _).trans rfl

/-- The loop of `slot_row` over a lane's bits: each slice gains the scale times the claim's
weight at its bit of the lane. -/
theorem slot_row_bits (v : Slice field.E) (lane : Std.Usize) (scale : field.E)
    (row : Array field.E 64#usize) (g : ℕ → E) (hv : v.val.length = 1600)
    (hlane : lane.val < 25) (hrow : SlotRowIs row g) :
    ∃ row', keccak.slot_row_loop0_loop0_loop0 { start := 0#usize, «end» := 64#usize } v row lane
        scale = ok row' ∧
      SlotRowIs row' fun z ↦ g z + toE scale * (v.val.map toE).getD (64 * lane.val + z) 0 := by
  unfold keccak.slot_row_loop0_loop0_loop0
  refine Loops.range_loop (β := Array field.E 64#usize) _ 64#usize
    (fun k a ↦ SlotRowIs a fun z ↦
      if z < k then g z + toE scale * (v.val.map toE).getD (64 * lane.val + z) 0 else g z)
    _ ?_ ?_ 0#usize row (by decide) (by
      intro z hz
      rw [hrow z hz]
      rfl)
  · intro k a hk hinv
    refine ⟨a, ?_, ?_⟩
    · unfold keccak.slot_row_loop0_loop0_loop0.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge k 64#usize hk.ge) _).trans rfl
    · intro z hz
      have hzk : z < k.val := by rw [hk]; exact hz
      rw [hinv z hz]
      beta_reduce
      rw [ite_eq_left hzk]
  · intro k a hk hinv
    have hk' : k.val < 64 := hk
    have hal : a.val.length = 64 := by simp
    obtain ⟨k', hk'v, hnext⟩ := Keccak256Proofs.range_next_lt k 64#usize hk
    obtain ⟨e, he, hev⟩ := array_index_mut_set a k (by omega)
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_mul 64#usize lane (by scalar_tac)
    have hiv' : i.val = 64 * lane.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_add i k (by scalar_tac)
    obtain ⟨e1, he1, he1v⟩ := Library.vec_index v i1 (by
      show i1.val < v.val.length
      omega)
    obtain ⟨e2, he2, he2v⟩ := E.mul_spec scale e1
    obtain ⟨e3, he3, he3v⟩ := E.add_assign_spec e e2
    refine ⟨k', a.set k e3, hk'v, ?_, ?_⟩
    · unfold keccak.slot_row_loop0_loop0_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hi _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans
        ((bind_of_eq he3 _).trans rfl))))))
    · intro z hz
      have hold := hinv z hz
      rw [show (a.set k e3).val = a.val.set k.val e3 by simp, List.getElem?_set]
      by_cases hkz : k.val = z
      · subst hkz
        have hge : toE e = g k.val := by
          have h1 := hold
          rw [hev] at h1
          beta_reduce at h1
          rw [ite_eq_right (Nat.lt_irrefl _)] at h1
          exact Option.some.inj h1
        rw [ite_eq_left rfl, ite_eq_left (show k.val < a.val.length by omega), Option.map_some]
        beta_reduce
        rw [ite_eq_left (show k.val < k'.val by omega), he3v, he2v, hge, ← hiv', ← hi1v,
          getD_map_toE _ _ _ he1v]
      · rw [ite_eq_right hkz, hold]
        beta_reduce
        by_cases hlt : z < k.val
        · rw [ite_eq_left hlt, ite_eq_left (show z < k'.val by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬ z < k'.val by omega)]

/-- The loop of `slot_row` over a state's lanes: each slice gains, lane by lane, the segment's
weight times the lane's slot's times the claim's at the slice's bit of the lane. -/
theorem slot_row_lanes (v slots : Slice field.E) (segments : alloc.vec.Vec field.E)
    (first segment : Std.Usize) (row : Array field.E 64#usize) (g : ℕ → E)
    (hv : v.val.length = 1600) (hslots : slots.val.length = 64)
    (hseg : segment.val < segments.val.length) (hfs : first.val + segment.val < 2)
    (hrow : SlotRowIs row g) :
    ∃ row', keccak.slot_row_loop0_loop0 { start := 0#usize, «end» := 25#usize } v first slots
        segments row segment = ok row' ∧
      SlotRowIs row' fun z ↦ g z + sumE ((List.range 25).map fun lane ↦
        (segments.val.map toE).getD segment.val 0 *
          (slots.val.map toE).getD (25 * (first.val + segment.val) + lane) 0 *
          (v.val.map toE).getD (64 * lane + z) 0) := by
  let := Multilinear.E.commRing
  unfold keccak.slot_row_loop0_loop0
  refine Loops.range_loop (β := Array field.E 64#usize) _ 25#usize
    (fun n a ↦ SlotRowIs a fun z ↦ g z + sumE ((List.range n).map fun lane ↦
      (segments.val.map toE).getD segment.val 0 *
        (slots.val.map toE).getD (25 * (first.val + segment.val) + lane) 0 *
        (v.val.map toE).getD (64 * lane + z) 0))
    _ ?_ ?_ 0#usize row (by decide) (by
      intro z hz
      rw [hrow z hz]
      exact congrArg some (add_zero _).symm)
  · intro n a hn hinv
    refine ⟨a, ?_, ?_⟩
    · unfold keccak.slot_row_loop0_loop0.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge n 25#usize hn.ge) _).trans rfl
    · rw [hn] at hinv
      exact hinv
  · intro n a hn hinv
    have hn' : n.val < 25 := hn
    obtain ⟨n', hn'v, hnext⟩ := Keccak256Proofs.range_next_lt n 25#usize hn
    obtain ⟨e, he, hev⟩ := Library.vec_index segments segment hseg
    obtain ⟨i, hi, hiv⟩ := Multilinear.usize_add first segment (by scalar_tac)
    obtain ⟨i1, hi1, hi1v⟩ := Multilinear.usize_mul 25#usize i (by scalar_tac)
    have hi1v' : i1.val = 25 * i.val := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := Multilinear.usize_add i1 n (by scalar_tac)
    obtain ⟨e1, he1, he1v⟩ := Library.slice_index slots i2 (by
      show i2.val < slots.val.length
      omega)
    obtain ⟨scale, hscale, hscalev⟩ := E.mul_spec e e1
    have hlen : (Slice.len v).val = 1600 := by
      rw [Slice.len_val]
      exact hv
    obtain ⟨i4, hi4, hi4v⟩ := Multilinear.usize_mul 64#usize n (by scalar_tac)
    have hi4v' : i4.val = 64 * n.val := hi4v
    obtain ⟨i5, hi5, hi5v⟩ := Multilinear.usize_sub (Slice.len v) i4 (by omega)
    obtain ⟨i6, hi6, hi6v⟩ := Whir.Queries.usize_min i5 64#usize
    have hi66 : i6 = 64#usize := (UScalar.eq_equiv _ _).2 (by
      rw [hi6v, hi5v, hlen, hi4v']
      show min (1600 - 64 * n.val) 64 = 64
      omega)
    subst hi66
    obtain ⟨row1, hrow1, hrow1v⟩ := slot_row_bits v n scale a _ hv hn' hinv
    refine ⟨n', row1, hn'v, ?_, ?_⟩
    · unfold keccak.slot_row_loop0_loop0.body
      rw [STATE_LANES_eq]
      exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hi _).trans
        ((bind_of_eq hi1 _).trans ((bind_of_eq hi2 _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hscale _).trans ((bind_of_eq (Library.vec_len v) _).trans
        ((bind_of_eq hi4 _).trans ((bind_of_eq hi5 _).trans ((bind_of_eq hi6 _).trans
        ((bind_of_eq hrow1 _).trans rfl)))))))))))
    · intro z hz
      rw [hrow1v z hz]
      beta_reduce
      rw [hn'v, sumE_map_range_succ, hscalev, getD_map_toE _ _ _ hev,
        ← hiv, ← hi1v', ← hi2v, getD_map_toE _ _ _ he1v]
      exact congrArg some (by ring)

/-- The loop of `slot_row` over the segments: the statement's sum, slice by slice. -/
theorem slot_row_segments (v slots : Slice field.E) (segments : alloc.vec.Vec field.E)
    (first count : Std.Usize) (row : Array field.E 64#usize) (hv : v.val.length = 1600)
    (hslots : slots.val.length = 64) (hsegments : segments.val.length = 2)
    (hcount : first.val + count.val ≤ 2) (hrow : SlotRowIs row fun _ ↦ 0) :
    ∃ row', keccak.slot_row_loop0 { start := 0#usize, «end» := count } v first slots segments
        row = ok row' ∧
      SlotRowIs row' fun z ↦ sumE ((List.range count.val).flatMap fun segment ↦
        (List.range 25).map fun lane ↦ (segments.val.map toE).getD segment 0 *
          (slots.val.map toE).getD (25 * (first.val + segment) + lane) 0 *
          (v.val.map toE).getD (64 * lane + z) 0) := by
  have hlen : (Slice.len v).val = 1600 := by
    rw [Slice.len_val]
    exact hv
  have hdc : core.num.Usize.div_ceil (Slice.len v) 64#usize = ok 25#usize := by
    refine usize_ok_of_val _ ?_
    unfold core.num.Usize.div_ceil
    step*
  unfold keccak.slot_row_loop0
  refine Loops.range_loop (β := Array field.E 64#usize) _ count
    (fun n a ↦ SlotRowIs a fun z ↦ sumE ((List.range n).flatMap fun segment ↦
      (List.range 25).map fun lane ↦ (segments.val.map toE).getD segment 0 *
        (slots.val.map toE).getD (25 * (first.val + segment) + lane) 0 *
        (v.val.map toE).getD (64 * lane + z) 0))
    _ ?_ ?_ 0#usize row (by scalar_tac) hrow
  · intro n a hn hinv
    refine ⟨a, ?_, ?_⟩
    · unfold keccak.slot_row_loop0.body
      exact (bind_of_eq (Keccak256Proofs.range_next_ge n count hn.ge) _).trans rfl
    · rw [hn] at hinv
      exact hinv
  · intro n a hn hinv
    have hn' : n.val < count.val := hn
    obtain ⟨n', hn'v, hnext⟩ := Keccak256Proofs.range_next_lt n count hn
    obtain ⟨row1, hrow1, hrow1v⟩ := slot_row_lanes v slots segments first n a _ hv hslots
      (by omega) (by omega) hinv
    refine ⟨n', row1, hn'v, ?_, ?_⟩
    · unfold keccak.slot_row_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len v) _).trans
        ((bind_of_eq hdc _).trans ((bind_of_eq hrow1 _).trans rfl)))
    · intro z hz
      have hr : List.range (n.val + 1) = List.range n.val ++ [n.val] := List.range_succ
      rw [hrow1v z hz]
      beta_reduce
      rw [hn'v, hr, List.flatMap_append, Bus.sumE_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **`slot_row`**: the statement's `keccakSlotRow`. The claim's point is a pack then a segment
and it weighs every bit position, the segments it speaks of are among the `keccakSegments`, and
the slot table is `q_keccak`'s (`2^qkeccakSlotBits` entries): the Rust indexes each. The reduction
(`verify_keccak_run`) discharges them, from the shape the layers keep. -/
theorem slot_row_spec (shape : keccak.KeccakShape) (logSteps : ℕ) (claim : keccak.Claim)
    (first count : Std.Usize) (slots : Slice field.E) (hshape : ShapeRep shape logSteps)
    (hpack : 4 ≤ logSteps) (hpoint : claim.point.length = logSteps - 4 + keccakSegmentBits)
    (hweights : claim.weights.length = keccakBits)
    (hcount : first.val + count.val ≤ keccakSegments) (hslots : slots.length = 64) :
    ∃ row : Array field.E 64#usize, keccak.slot_row shape claim first count slots = ok row ∧
      row.val.map toE =
        keccakSlotRow logSteps (toClaim claim) first.val count.val (slots.val.map toE) := by
  have hpl : claim.point.val.length = logSteps - 4 + 1 := hpoint
  obtain ⟨i, hi, hiv⟩ := pack_bits_spec hshape hpack
  obtain ⟨s, hs, hsv⟩ := vec_index_from claim.point i (by
    show i.val ≤ claim.point.val.length
    omega)
  have hsl : s.val.length = 1 := by
    rw [hsv, List.length_drop, hpl, hiv]
    omega
  obtain ⟨segments, hseg, hsegv⟩ := Multilinear.eq_kernel_spec s (by
    have : (2 : ℕ) ^ s.val.length = 2 := by rw [hsl]; rfl
    exact this.trans_le (by scalar_tac))
  have hsegl : segments.val.length = 2 := by
    have := congrArg List.length hsegv
    rw [List.length_map, Bus.eqKernel_length, List.length_map, hsl] at this
    exact this
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨row, hrow, hrowv⟩ := Keccak256Proofs.array_repeat 64#usize field.E.Insts.CoreCloneClone
    (fun _ ↦ rfl) zero
  obtain ⟨row', hrow', hrow'v⟩ := slot_row_segments claim.weights slots segments first count row
    hweights hslots hsegl hcount (by
      intro z hz
      rw [hrowv, List.getElem?_replicate, ite_eq_left (show z < (64#usize).val from hz),
        Option.map_some, hzerov])
  refine ⟨row', ?_, ?_⟩
  · unfold keccak.slot_row
    exact (bind_of_eq hi _).trans ((bind_of_eq hs _).trans ((bind_of_eq hseg _).trans
      ((bind_of_eq hzero _).trans ((bind_of_eq hrow _).trans hrow'))))
  · refine List.ext_getElem? fun z ↦ ?_
    by_cases hz : z < 64
    · rw [List.getElem?_map, hrow'v z hz, hsegv, hsv, hiv, List.map_drop]
      simp only [keccakSlotRow, toClaim, toEs, List.getElem?_map, List.getElem?_range hz,
        Option.map_some, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
        List.getElem?_toArray]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by
        simp [keccakSlotRow]; omega)]

end VerifierProofs.KeccakGkr
