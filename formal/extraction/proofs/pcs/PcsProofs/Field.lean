import PcsProofs.Field.Dot
import VerifierProofs.FieldExtra
import VerifierProofs.Whir.Subspace
import VerifierProofs.KeccakGkr.Sums

/-!
# `stable_primitives::field`: the prover's `K` and `E`

The operations of `F64` and `F192` the WHIR prover reaches, each the statement's on the values
the arguments stand for (`toK`, `toE`). The stable prover's fields are not the verifier's code:
`F64`'s product is a carry-less product and a reduction of their own
(`crates/stable_prover/primitives/src/field/gf2_64.rs`), so these are proved here and not taken
from `VerifierProofs/Field.lean`, whose lemmas on carry-less products apply.

The proofs are in this file's directory. `Field/Base.lean` has `mul_wide` and `reduce` as the
verifier's `clmul` and `reduce`, and what an unreduced value stands for (`redU`), with each
unreduced product as a bit-level term. `Field/Acc.lean` has the sums of unreduced values
(`F192Unreduced`'s XOR, `Acc8`), and `Field/Dot.lean` has `dot`, which runs on them eight
products at a time. The lane types have no theorem of their own here beyond those `dot` needs.

Beside the operations the layer theorems name, `F64::inv`, `F64::square`, `F192::square`,
`F192::inv` and `F192::unit` are stated here for the NTT and the ring switch.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_primitives.field

namespace PcsProofs.Field

/-! ## `F64` -/

/-- `F64`'s sum is `K`'s. -/
theorem f64_add_spec (a b : F64) :
    ∃ c, gf2_64.F64.Insts.CoreOpsArithAddF64F64.add a b = ok c ∧ toK c = toK a + toK b :=
  ⟨_, f64_add_eq a b, rfl⟩

/-- `F64`'s product is `K`'s. -/
theorem f64_mul_spec (a b : F64) :
    ∃ c, gf2_64.F64.Insts.CoreOpsArithMulF64F64.mul a b = ok c ∧ toK c = toK a * toK b :=
  ⟨_, f64_mul_eq a b, toK_reduce_clmul a b⟩

/-- `F64::square` is `K`'s square. -/
theorem f64_square_spec (a : F64) :
    ∃ c, gf2_64.F64.square a = ok c ∧ toK c = toK a * toK a :=
  f64_mul_spec a a

/-- `F64::inv` is `K`'s inverse, zero mapping to zero: the verifier's `K::inv`. -/
theorem f64_inv_spec (a : F64) : ∃ c, gf2_64.F64.inv a = ok c ∧ toK c = (toK a)⁻¹ := by
  obtain ⟨c, hc, hcv⟩ := VerifierProofs.K.inv_spec a
  refine ⟨c, ?_, hcv⟩
  unfold gf2_64.F64.inv
  rw [hc, Aeneas.Std.bind_ok]

/-! ## `F192` -/

/-- `F192::ZERO` is `0`. -/
theorem zero_spec : ∃ c, gf2_64x3.F192.ZERO = ok c ∧ toE c = 0 :=
  ⟨_, zero_eq, rfl⟩

/-- `F192::ONE` is `1`. -/
theorem one_spec : ∃ c, gf2_64x3.F192.ONE = ok c ∧ toE c = 1 :=
  ⟨_, one_eq, rfl⟩

/-- `F192`'s sum is `E`'s. -/
theorem add_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithAddF192F192.add a b = ok c ∧ toE c = toE a + toE b :=
  ⟨_, add_eq a b, toE_xor a b⟩

/-- `F192`'s `+=` is `E`'s sum. -/
theorem add_assign_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithAddAssignF192.add_assign a b = ok c ∧
      toE c = toE a + toE b :=
  add_spec a b

/-- `F192`'s product is `E`'s. -/
theorem mul_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithMulF192F192.mul a b = ok c ∧ toE c = toE a * toE b :=
  f192_mul a b

/-- `F192`'s `*=` is `E`'s product. -/
theorem mul_assign_spec (a b : F192) :
    ∃ c, gf2_64x3.F192.Insts.CoreOpsArithMulAssignF192.mul_assign a b = ok c ∧
      toE c = toE a * toE b :=
  mul_spec a b

/-- `mul_base` is the product with a `K` word embedded. -/
theorem mul_base_spec (a : F192) (k : F64) :
    ∃ c, gf2_64x3.F192.mul_base a k = ok c ∧ toE c = toE a * ofK (toK k) := by
  obtain ⟨c, hc, hcv⟩ := unreduced_reduce_spec (mulBaseU a k)
  refine ⟨c, ?_, by rw [hcv, redU_mulBaseU]⟩
  unfold gf2_64x3.F192.mul_base
  rw [mul_base_unreduced_eq, Aeneas.Std.bind_ok, hc]

/-- `F192::square` is `E`'s square. -/
theorem square_spec (a : F192) :
    ∃ c, gf2_64x3.F192.square a = ok c ∧ toE c = toE a * toE a := by
  obtain ⟨c, hc, hcv⟩ := unreduced_reduce_spec (sqU a)
  exact ⟨c, by rw [square_eq, hc], by rw [hcv, redU_sqU]⟩

/-- `F192::inv` is `E`'s inverse, zero mapping to zero: the verifier's `E::inv`. -/
theorem inv_spec (a : F192) : ∃ c, gf2_64x3.F192.inv a = ok c ∧ toE c = (toE a)⁻¹ := by
  obtain ⟨e, he, hev⟩ := VerifierProofs.E.inv_spec ⟨a.c0, a.c1, a.c2⟩
  exact ⟨⟨e.c0, e.c1, e.c2⟩, (Keccak256Proofs.bind_of_eq (show
    stable_primitives.verifier.field.E.Insts.CoreConvertFromF192.from a = ok ⟨a.c0, a.c1, a.c2⟩ from rfl) _).trans
      ((Keccak256Proofs.bind_of_eq he _).trans rfl), hev⟩

/-- `F192::from(F64)` is the embedding `ofK`. -/
theorem from_f64_spec (k : F64) :
    ∃ c, gf2_64x3.F192.Insts.CoreConvertFromF64.from k = ok c ∧ toE c = ofK (toK k) :=
  ⟨⟨k, 0#u64, 0#u64⟩, rfl, rfl⟩

/-- `to_limbs`, as the transcript's scalar: the three limbs in order. -/
theorem to_limbs_spec (a : F192) :
    scalar.to_limbs a = ok (Array.make 3#usize [a.c0, a.c1, a.c2]) := rfl

/-- `from_limbs`, as the transcript's scalar: the element of those limbs. -/
theorem from_limbs_spec (c0 c1 c2 : Std.U64) :
    scalar.from_limbs (Array.make 3#usize [c0, c1, c2]) = ok ⟨c0, c1, c2⟩ := by
  show gf2_64x3.F192.from_limbs _ = _
  unfold gf2_64x3.F192.from_limbs
  rw [index3_0, Aeneas.Std.bind_ok, index3_1, Aeneas.Std.bind_ok, index3_2, Aeneas.Std.bind_ok]

/-- `F192::unit(i)` is the coordinate basis element `b_i` of `E`: bit `i mod 64` of limb
`i / 64`, for `i < 192`. -/
theorem unit_spec (i : Std.Usize) (h : i.val < 192) :
    ∃ c, gf2_64x3.F192.unit i = ok c ∧
      toE c = E.ofLimbs (if i.val / 64 = 0 then K.ofBits (2 ^ (i.val % 64)) else 0)
        (if i.val / 64 = 1 then K.ofBits (2 ^ (i.val % 64)) else 0)
        (if i.val / 64 = 2 then K.ofBits (2 ^ (i.val % 64)) else 0) := by
  obtain ⟨l, hl, hlv⟩ := Keccak256Proofs.array_repeat 3#usize core.U64.Insts.CoreCloneClone
    (fun _ ↦ rfl) 0#u64
  obtain ⟨x, y, z, rfl⟩ := array3_eq l
  obtain ⟨rfl, rfl, rfl⟩ : x = 0#u64 ∧ y = 0#u64 ∧ z = 0#u64 := by
    simpa [List.replicate] using hlv
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_mod i 64#usize (by decide)
  obtain ⟨q, hq, hqv⟩ := VerifierProofs.KeccakGkr.usize_div i 64#usize (by decide)
  have hrv' : r.val = i.val % 64 := hrv
  have hqv' : q.val = i.val / 64 := hqv
  obtain ⟨b, hb, hbv⟩ := VerifierProofs.Whir.u64_shl_one r (by omega)
  have hbK : toK b = K.ofBits (2 ^ (i.val % 64)) := by
    show K.ofLane (UInt64.ofBitVec b.bv) = _
    rw [← VerifierProofs.Field.ofBits_toNat, ← hrv', ← hbv]
    rfl
  unfold gf2_64x3.F192.unit
  rw [hl, Aeneas.Std.bind_ok, hr, Aeneas.Std.bind_ok, hq, Aeneas.Std.bind_ok, hb,
    Aeneas.Std.bind_ok]
  have hcases : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · obtain rfl : q = 0#usize := (UScalar.eq_equiv _ _).2 h0
    refine ⟨⟨b, 0#u64, 0#u64⟩, ?_, ?_⟩
    · simp [Array.update]
      exact from_limbs_spec _ _ _
    · rw [toE_limbs, hbK, ← hqv', h0]
      rfl
  · obtain rfl : q = 1#usize := (UScalar.eq_equiv _ _).2 h0
    refine ⟨⟨0#u64, b, 0#u64⟩, ?_, ?_⟩
    · simp [Array.update]
      exact from_limbs_spec _ _ _
    · rw [toE_limbs, hbK, ← hqv', h0]
      rfl
  · obtain rfl : q = 2#usize := (UScalar.eq_equiv _ _).2 h0
    refine ⟨⟨0#u64, 0#u64, b⟩, ?_, ?_⟩
    · simp [Array.update]
      exact from_limbs_spec _ _ _
    · rw [toE_limbs, hbK, ← hqv', h0]
      rfl

/-! ## `powers` and `dot` -/

private theorem powersFrom_snoc (acc base : E) (n : ℕ) (l : List E) :
    l ++ powersFrom acc base (n + 1) = (l ++ [acc]) ++ powersFrom (acc * base) base n := by
  simp [powersFrom]

/-- `powers x n` is the statement's `powers`: `1, x, …, x^(n-1)`. -/
theorem powers_spec (x : F192) (n : Std.Usize) :
    ∃ v, powers x n = ok v ∧ es v.val = Verifier.powers (toE x) n.val := by
  unfold stable_primitives.field.powers stable_primitives.field.powers_loop
  rust_steps [VerifierProofs.Whir.with_capacity_ok F192 n, one_eq]
  refine VerifierProofs.Loops.range_loop _ n
    (fun i acc ↦ acc.1.length = i ∧
      es acc.1.val ++ powersFrom (toE acc.2) (toE x) (n.val - i) =
        powersFrom 1 (toE x) n.val) _ ?_ ?_ 0#usize (Slice.new F192, ⟨1#u64, 0#u64, 0#u64⟩)
    (by simp) ⟨by simp, by simp [es]; rfl⟩
  · rintro i ⟨v, p⟩ hi ⟨-, hinv⟩
    refine ⟨v, ?_, ?_⟩
    · simp only [stable_primitives.field.powers_loop.body,
        Keccak256Proofs.range_next_ge i n hi.ge, Aeneas.Std.bind_ok]
      rfl
    · simpa [hi, powersFrom, Verifier.powers] using hinv
  · rintro i ⟨v, p⟩ hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i n hi
    obtain ⟨v', hv', hv'v⟩ := VerifierProofs.Loops.vec_push v p (by
      have := n.hBounds
      have : v.length = i.val := hlen
      scalar_tac)
    obtain ⟨p', hp', hp'v⟩ := mul_assign_spec p x
    refine ⟨i', (v', p'), hi', ?_, by simpa [hv'v, hi'] using hlen, ?_⟩
    · simp only [stable_primitives.field.powers_loop.body, hnext, Aeneas.Std.bind_ok, hv', hp']
      rfl
    · rw [← hinv, show n.val - i.val = (n.val - i'.val) + 1 by omega, powersFrom_snoc,
        hv'v, hp'v]
      simp [es]

/-- `dot` is the statement's `dot`, on slices as long as each other. -/
theorem dot_spec (a b : Slice F192) (h : a.length = b.length) :
    ∃ c, dot a b = ok c ∧ toE c = Verifier.dot (es a.val) (es b.val) :=
  dot_eq a b h

end PcsProofs.Field
