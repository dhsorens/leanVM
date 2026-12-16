import PcsProofs.Ntt.Written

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
same place, through `ntt.sink`, which the extraction leaves opaque. The theorems are about the
codeword they return, for any closure whose `sink` returns (`hsink`). The split of the layers
between the pool's tasks follows `num_threads`, and the codeword is the same for every count the
pool reports whose fourfold fits a `usize` (`hthreads`). `hfit` asks that the codeword's bytes fit
a `usize`, as any buffer of the Rust does.

The proofs are in `PcsProofs/Ntt/`: `Stage` (the statement's stages, point by point), `Lib`
(slices, loops, scalars), `Table` (`standard` and `twiddle`), `Butterfly`, `Layers` (`layer` and
`layers` on whole blocks), `Transform` (the blocks of the split), `Written` (the buffer).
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
    ∃ n, ntt.AdditiveNttF64.standard dim = ok n ∧ n.dim = dim ∧ NttIs n :=
  standard_eq dim h

/-- **`twiddle layer block` is the statement's twiddle** of the block `block` at the stage
`dim - layer - 1`: `Ŵ_i(x_{block·2^(i+1)})`. It shifts `block` by every bit position below
`layer`, so `layer` is at most the width of a `usize` (`hbits`). -/
theorem twiddle_spec (n : ntt.AdditiveNttF64) (hn : NttIs n) (layer block : Std.Usize)
    (hlayer : layer.val < n.dim.val) (hblock : block.val < 2 ^ layer.val)
    (hbits : layer.val ≤ System.Platform.numBits) :
    ∃ t, ntt.AdditiveNttF64.twiddle n layer block = ok t ∧
      toK t = hatAt (n.dim.val - layer.val - 1) (block.val * 2 ^ (n.dim.val - layer.val)) :=
  twiddle_eq n hn layer block hlayer hblock hbits

/-- **`butterfly` is a stage's map on a pair of runs**: `(u, v) ↦ (u + t·v, u + t·v + v)`,
entry by entry. -/
theorem butterfly_spec (u v : Slice F64) (t : F64) (h : u.length = v.length) :
    ∃ u' v', ntt.butterfly u v t = ok (u', v') ∧
      ks u'.val = List.zipWith (fun a b ↦ a + toK t * b) (ks u.val) (ks v.val) ∧
      ks v'.val = List.zipWith (fun a b ↦ a + toK t * b + b) (ks u.val) (ks v.val) := by
  have h' : u.val.length = v.val.length := h
  obtain ⟨⟨u', v'⟩, hb, hul, hvl, hk⟩ := butterfly_done u v t h'
  dsimp only at hul hvl hk
  refine ⟨u', v', hb, ?_, ?_⟩
  · refine ks_eq_of_kAt _ _ (by simp [ks, hul, h']) fun k hk' ↦ ?_
    have hku : k < u.val.length := by omega
    rw [(hk k hku).1, ite_eq_left hku, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      ← getD_ks u.val, ← getD_ks v.val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < (ks u.val).length by simpa [ks] using hku),
      List.getElem?_eq_getElem (show k < (ks v.val).length by simp [ks]; omega)]
    rfl
  · refine ks_eq_of_kAt _ _ (by simp [ks, hvl, h']) fun k hk' ↦ ?_
    have hku : k < u.val.length := by omega
    rw [(hk k hku).2, ite_eq_left hku, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      ← getD_ks u.val, ← getD_ks v.val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < (ks u.val).length by simpa [ks] using hku),
      List.getElem?_eq_getElem (show k < (ks v.val).length by simp [ks]; omega)]
    rfl

/-- A buffer of at most an eighth of a `usize` has room for a last item and a row past it. -/
theorem room (len lanes : ℕ) (hl : lanes ≤ len) (h : 8 * len ≤ Usize.max) :
    len + 4096 + lanes ≤ Usize.max := by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The position of a word in a row-major message repeated. -/
theorem row_mod (κ num q l : ℕ) (hl : l < num) :
    (q * num + l) % (2 ^ κ * num) = q % 2 ^ κ * num + l := by
  have hpos : 0 < 2 ^ κ := Nat.two_pow_pos κ
  have hlt : q % 2 ^ κ * num + l < 2 ^ κ * num := by
    have := Nat.mul_le_mul_right num (show q % 2 ^ κ + 1 ≤ 2 ^ κ from Nat.mod_lt _ hpos)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hq : q * num + l = q % 2 ^ κ * num + l + q / 2 ^ κ * (2 ^ κ * num) := by
    have := Nat.div_add_mod' q (2 ^ κ)
    calc q * num + l = (q / 2 ^ κ * 2 ^ κ + q % 2 ^ κ) * num + l := by rw [this]
      _ = _ := by ring
  rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- **`encode_rows` returns the codeword of a row-major message**: for `2^κ` rows of `num_ntts`
lanes at the rate exponent `R`, lane `l` of row `p` is entry `p` of the statement's transform of
the message's lane `l`. -/
theorem encode_rows_spec {O T1 : Type}
    (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit) (n : ntt.AdditiveNttF64)
    (hn : NttIs n) (message : Slice F64) (num_ntts log_inv_rate : Std.Usize) (out : Slice O)
    (done : T1) (κ : Nat) (hdim : n.dim.val = κ + log_inv_rate.val) (hlanes : 0 < num_ntts.val)
    (hmsg : message.length = 2 ^ κ * num_ntts.val) (hout : out.length = 2 ^ n.dim.val)
    (hfit : 8 * (2 ^ n.dim.val * num_ntts.val) ≤ Usize.max)
    (hsink : ∀ rows run, ∃ run', ntt.sink inst done rows run = ok run')
    (hthreads : ∃ t, stable_parallel.num_threads = ok t ∧ 4 * t.val ≤ Usize.max) :
    ∃ codeword out', ntt.AdditiveNttF64.encode_rows inst n message num_ntts log_inv_rate out done =
        ok (codeword, out') ∧
      codeword.length = 2 ^ n.dim.val * num_ntts.val ∧
      ∀ p l, p < 2 ^ n.dim.val → l < num_ntts.val →
        (tableK codeword.val).getD (p * num_ntts.val + l) 0 =
          (LeanVM.Prover.ntt (nttTwiddles n.dim.val κ) κ log_inv_rate.val
            (Array.ofFn (n := 2 ^ κ) fun v ↦
              (tableK message.val).getD (v.val * num_ntts.val + l) 0)).getD p 0 := by
  have hmsg' : message.val.length = 2 ^ κ * num_ntts.val := hmsg
  have hpos : 0 < 2 ^ κ := Nat.two_pow_pos κ
  have hdpos : 0 < 2 ^ n.dim.val := Nat.two_pow_pos _
  have hlen : 2 ^ κ * num_ntts.val * 2 ^ log_inv_rate.val = 2 ^ n.dim.val * num_ntts.val := by
    rw [hdim, Nat.pow_add]; ring
  have hle : num_ntts.val ≤ 2 ^ n.dim.val * num_ntts.val := Nat.le_mul_of_pos_left _ hdpos
  have hroom := room _ _ hle hfit
  have hbits := pow_fit n.dim.val (by
    have := Nat.le_mul_of_pos_right (2 ^ n.dim.val) hlanes
    omega)
  obtain ⟨i1, hi1, hi1v⟩ := usize_shl (Slice.len message) log_inv_rate (by
    show message.val.length * _ ≤ _; rw [hmsg', hlen]; omega) (by omega)
  have hi1v' : i1.val = 2 ^ n.dim.val * num_ntts.val := by
    rw [hi1v]; show message.val.length * _ = _; rw [hmsg', hlen]
  obtain ⟨data, hdata, hdl, hdk⟩ := cyclic_fill inst message i1
    (by rw [hmsg']; exact Nat.mul_pos hpos hlanes) (by omega)
  obtain ⟨⟨s1, out1⟩, htr, -, hH⟩ := transform_holds inst n hn data num_ntts log_inv_rate out
    done κ (fun l q ↦ kAt message.val (q % 2 ^ κ * num_ntts.val + l)) hsink hthreads
    (by omega) hlanes hout ⟨by rw [hdl, hi1v'], fun q l hq hl ↦ by
      have hw : q * num_ntts.val + l < i1.val := by
        have := Nat.mul_le_mul_right num_ntts.val (show q + 1 ≤ 2 ^ n.dim.val from hq)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      show kAt data.val (q * num_ntts.val + l) =
        kAt message.val ((0 + q) % 2 ^ κ * num_ntts.val + l)
      rw [Nat.zero_add, kAt_def, kAt_def, hdk _ hw, hmsg', row_mod κ _ q l hl]⟩
  dsimp only at hH
  refine ⟨s1, out1, ?_, hH.1, fun p l hp hl ↦ ?_⟩
  · unfold ntt.AdditiveNttF64.encode_rows
    rsteps [VerifierProofs.Library.slice_len message, hi1, hdata,
      VerifierProofs.Bus.vec_deref_mut data, htr]
    rfl
  · have hp' : p < 2 ^ (κ + log_inv_rate.val) := by rw [← hdim]; exact hp
    have h1 := hH.2 p l hp hl
    rw [Nat.zero_add] at h1
    rw [hdim, ntt_getD κ log_inv_rate.val _ p hp']
    refine h1.trans (congrArg (fun g ↦ stagesDown κ κ g p) (funext fun q ↦ ?_))
    rw [getD_ofFn _ _ (Nat.mod_lt q hpos)]
    rfl

/-- **`encode_lane_major` returns the codeword of a lane-major message**: for `n_lanes` blocks
of `2^κ` words at the rate exponent `R`, lane `t` of row `p` is entry `p` of the statement's
transform of the block `n_lanes - 1 - t`. -/
theorem encode_lane_major_spec {O T1 : Type}
    (inst : core.ops.function.Fn T1 ((Slice F64) × (Slice O)) Unit) (n : ntt.AdditiveNttF64)
    (hn : NttIs n) (message : Slice F64) (n_lanes log_inv_rate : Std.Usize) (out : Slice O)
    (done : T1) (κ : Nat) (hdim : n.dim.val = κ + log_inv_rate.val) (hlanes : 0 < n_lanes.val)
    (hmsg : message.length = n_lanes.val * 2 ^ κ) (hout : out.length = 2 ^ n.dim.val)
    (hfit : 8 * (2 ^ n.dim.val * n_lanes.val) ≤ Usize.max)
    (hsink : ∀ rows run, ∃ run', ntt.sink inst done rows run = ok run')
    (hthreads : ∃ t, stable_parallel.num_threads = ok t ∧ 4 * t.val ≤ Usize.max) :
    ∃ codeword out', ntt.AdditiveNttF64.encode_lane_major inst n message n_lanes log_inv_rate out
        done = ok (codeword, out') ∧
      codeword.length = 2 ^ n.dim.val * n_lanes.val ∧
      ∀ p t, p < 2 ^ n.dim.val → t < n_lanes.val →
        (tableK codeword.val).getD (p * n_lanes.val + t) 0 =
          (LeanVM.Prover.ntt (nttTwiddles n.dim.val κ) κ log_inv_rate.val
            (Array.ofFn (n := 2 ^ κ) fun v ↦
              (tableK message.val).getD (v.val + 2 ^ κ * (n_lanes.val - 1 - t)) 0)).getD p 0 := by
  have hmsg' : message.val.length = n_lanes.val * 2 ^ κ := hmsg
  have hml : (Slice.len message).val = n_lanes.val * 2 ^ κ := hmsg
  have hpos : 0 < 2 ^ κ := Nat.two_pow_pos κ
  have hdpos : 0 < 2 ^ n.dim.val := Nat.two_pow_pos _
  have hlen : n_lanes.val * 2 ^ κ * 2 ^ log_inv_rate.val = 2 ^ n.dim.val * n_lanes.val := by
    rw [hdim, Nat.pow_add]; ring
  have hle : n_lanes.val ≤ 2 ^ n.dim.val * n_lanes.val := Nat.le_mul_of_pos_left _ hdpos
  have hroom := room _ _ hle hfit
  have hbits := pow_fit n.dim.val (by
    have := Nat.le_mul_of_pos_right (2 ^ n.dim.val) hlanes
    omega)
  obtain ⟨rows, hrows, hrowsv⟩ := VerifierProofs.KeccakGkr.usize_div (Slice.len message) n_lanes
    hlanes
  have hrowsv' : rows.val = 2 ^ κ := by rw [hrowsv, hml, Nat.mul_div_cancel_left _ hlanes]
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_mul n_lanes rows (by
    have := message.property
    rw [hrowsv', ← hmsg']; exact this)
  have heq : Slice.len message = i1 := by
    have : i1.val = n_lanes.val * 2 ^ κ := by rw [hi1v, hrowsv']
    scalar_tac
  have hm1 := massert_true (Slice.len message = i1) heq
  have hpow := is_power_of_two_pow rows κ hrowsv'
  have hm2 := massert_true (true = true) rfl
  obtain ⟨i2, hi2, hi2v⟩ := usize_shl (Slice.len message) log_inv_rate (by
    rw [hml, hlen]; omega) (by omega)
  have hi2v' : i2.val = 2 ^ n.dim.val * n_lanes.val := by rw [hi2v, hml, hlen]
  obtain ⟨data, hdata, hdl, hdk⟩ := lane_fill inst message n_lanes rows i2 κ hrowsv' hlanes
    (by rw [hmsg', hrowsv']) (by omega)
  obtain ⟨⟨s1, out1⟩, htr, -, hH⟩ := transform_holds inst n hn data n_lanes log_inv_rate out
    done κ (fun t q ↦ kAt message.val (q % 2 ^ κ + 2 ^ κ * (n_lanes.val - 1 - t))) hsink hthreads
    (by omega) hlanes hout ⟨by rw [hdl, hi2v'], fun q t hq ht ↦ by
      have hw : q * n_lanes.val + t < i2.val := by
        have := Nat.mul_le_mul_right n_lanes.val (show q + 1 ≤ 2 ^ n.dim.val from hq)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      show kAt data.val (q * n_lanes.val + t) =
        kAt message.val ((0 + q) % 2 ^ κ + 2 ^ κ * (n_lanes.val - 1 - t))
      rw [Nat.zero_add, kAt_def, kAt_def, hdk _ hw, laneIdx, Nat.zero_add,
        Nat.add_comm (q * n_lanes.val) t, Nat.add_mul_mod_self_right,
        Nat.add_mul_div_right _ _ hlanes, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.zero_add,
        hrowsv', Nat.add_comm ((n_lanes.val - 1 - t) * 2 ^ κ),
        Nat.mul_comm (n_lanes.val - 1 - t)]⟩
  dsimp only at hH
  refine ⟨s1, out1, ?_, hH.1, fun p t hp ht ↦ ?_⟩
  · unfold ntt.AdditiveNttF64.encode_lane_major
    rsteps [VerifierProofs.Library.slice_len message, hrows, hi1, hm1, hpow, hm2, hi2, hdata,
      VerifierProofs.Bus.vec_deref_mut data, htr]
    rfl
  · have hp' : p < 2 ^ (κ + log_inv_rate.val) := by rw [← hdim]; exact hp
    have h1 := hH.2 p t hp ht
    rw [Nat.zero_add] at h1
    rw [hdim, ntt_getD κ log_inv_rate.val _ p hp']
    refine h1.trans (congrArg (fun g ↦ stagesDown κ κ g p) (funext fun q ↦ ?_))
    rw [getD_ofFn _ _ (Nat.mod_lt q hpos)]
    rfl

end PcsProofs.Ntt
