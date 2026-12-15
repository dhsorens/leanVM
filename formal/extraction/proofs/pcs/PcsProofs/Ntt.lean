import PcsProofs.Reps
import PcsProofs.Field
import PcsProofs.PoolSpec

/-!
# `ntt.rs`: the additive NTT

The encoder of the binary Reed-Solomon code in the novel basis, against the statement's
transform (`formal/Statement/Prover/Ntt.lean`): `ntt (nttTwiddles (κ + R) κ) κ R msg`, the
message of `2^κ` entries repeated `2^R` times and then the stages `κ - 1, …, 0`.

The Rust numbers its layers from the top, layer `l` of a transform on `2^dim` points being the
statement's stage `dim - l - 1`; an encode at the rate exponent `R` runs the layers `R..dim`.
Its schedule (several layers a pass, blocks depth first, tasks on the pool) is for the cache
only: butterflies of one layer commute and a layer reads only the one before, so every entry
point is specified by what it returns, lane by lane.

* `standard dim` tabulates the normalized subspace polynomials on the basis (`NttIs`).
* `twiddle layer block` is the statement's twiddle of the block `block` at the stage
  `dim - layer - 1`.
* `butterfly` is a stage's map on a pair of runs: `(u, v) ↦ (u + t·v, u + t·v + v)`.
* `encode_rows`, the codeword of a row-major message: lane `l` of row `p` is entry `p` of the
  transform of the message's lane `l`.
* `encode_lane_major`, the codeword of a lane-major message: lane `t` of row `p` is entry `p`
  of the transform of the message's block `n_lanes - 1 - t`.

The encodes hand each finished block of rows to a closure with the run of an output slice at the
same place. The theorems are about the codeword they return, for any closure that returns.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)
open stable_pcs

namespace PcsProofs.Ntt

/-- **`standard` tabulates the normalized subspace polynomials.** -/
theorem standard_spec (dim : Std.Usize) (h : dim.val ≤ 63) :
    ∃ n, ntt.AdditiveNttF64.standard dim = ok n ∧ n.dim = dim ∧ NttIs n := by
  sorry

/-- **`twiddle layer block` is the statement's twiddle** of the block `block` at the stage
`dim - layer - 1`: `Ŵ_i(x_{block·2^(i+1)})`. -/
theorem twiddle_spec (n : ntt.AdditiveNttF64) (hn : NttIs n) (layer block : Std.Usize)
    (hlayer : layer.val < n.dim.val) (hblock : block.val < 2 ^ layer.val) :
    ∃ t, ntt.AdditiveNttF64.twiddle n layer block = ok t ∧
      toK t = hatAt (n.dim.val - layer.val - 1) (block.val * 2 ^ (n.dim.val - layer.val)) := by
  sorry

/-- **`butterfly` is a stage's map on a pair of runs**: `(u, v) ↦ (u + t·v, u + t·v + v)`,
entry by entry. -/
theorem butterfly_spec (u v : Slice F64) (t : F64) (h : u.length = v.length) :
    ∃ u' v', ntt.butterfly u v t = ok (u', v') ∧
      ks u'.val = List.zipWith (fun a b ↦ a + toK t * b) (ks u.val) (ks v.val) ∧
      ks v'.val = List.zipWith (fun a b ↦ a + toK t * b + b) (ks u.val) (ks v.val) := by
  sorry

/-- **`encode_rows` returns the codeword of a row-major message**: for `2^κ` rows of `num_ntts`
lanes at the rate exponent `R`, lane `l` of row `p` is entry `p` of the statement's transform of
the message's lane `l`. -/
theorem encode_rows_spec {O T1 : Type}
    (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit) (n : ntt.AdditiveNttF64)
    (hn : NttIs n) (message : Slice F64) (num_ntts log_inv_rate : Std.Usize) (out : Slice O)
    (done : T1) (κ : Nat) (hdim : n.dim.val = κ + log_inv_rate.val) (hlanes : 0 < num_ntts.val)
    (hmsg : message.length = 2 ^ κ * num_ntts.val) (hout : out.length = 2 ^ n.dim.val)
    (hfit : 2 ^ n.dim.val * num_ntts.val ≤ Usize.max)
    (hdone : ∀ rows run, ∃ u, inst.call done (rows, run) = ok u) :
    ∃ codeword out', ntt.AdditiveNttF64.encode_rows inst n message num_ntts log_inv_rate out done =
        ok (codeword, out') ∧
      codeword.length = 2 ^ n.dim.val * num_ntts.val ∧
      ∀ p l, p < 2 ^ n.dim.val → l < num_ntts.val →
        (tableK codeword.val).getD (p * num_ntts.val + l) 0 =
          (LeanVM.Prover.ntt (nttTwiddles n.dim.val κ) κ log_inv_rate.val
            (Array.ofFn (n := 2 ^ κ) fun v ↦
              (tableK message.val).getD (v.val * num_ntts.val + l) 0)).getD p 0 := by
  sorry

/-- **`encode_lane_major` returns the codeword of a lane-major message**: for `n_lanes` blocks
of `2^κ` words at the rate exponent `R`, lane `t` of row `p` is entry `p` of the statement's
transform of the block `n_lanes - 1 - t`. -/
theorem encode_lane_major_spec {O T1 : Type}
    (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit) (n : ntt.AdditiveNttF64)
    (hn : NttIs n) (message : Slice F64) (n_lanes log_inv_rate : Std.Usize) (out : Slice O)
    (done : T1) (κ : Nat) (hdim : n.dim.val = κ + log_inv_rate.val) (hlanes : 0 < n_lanes.val)
    (hmsg : message.length = n_lanes.val * 2 ^ κ) (hout : out.length = 2 ^ n.dim.val)
    (hfit : 2 ^ n.dim.val * n_lanes.val ≤ Usize.max)
    (hdone : ∀ rows run, ∃ u, inst.call done (rows, run) = ok u) :
    ∃ codeword out', ntt.AdditiveNttF64.encode_lane_major inst n message n_lanes log_inv_rate out
        done = ok (codeword, out') ∧
      codeword.length = 2 ^ n.dim.val * n_lanes.val ∧
      ∀ p t, p < 2 ^ n.dim.val → t < n_lanes.val →
        (tableK codeword.val).getD (p * n_lanes.val + t) 0 =
          (LeanVM.Prover.ntt (nttTwiddles n.dim.val κ) κ log_inv_rate.val
            (Array.ofFn (n := 2 ^ κ) fun v ↦
              (tableK message.val).getD (v.val + 2 ^ κ * (n_lanes.val - 1 - t)) 0)).getD p 0 := by
  sorry

end PcsProofs.Ntt
