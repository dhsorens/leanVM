import VerifierProofs.KeccakGkr.Weights
import VerifierProofs.Bus

/-!
# The `KECCAK` table's claims

`keccak_claims` (of `lib.rs`) runs the statement's `keccakClaims`: the table's claims on its
output and input words, batched by an equality table over `keccakWordBits` challenges, become the
reduction's claim on the output's bits and its claim on the input words.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.KeccakGkr

theorem KECCAK_WORD_BITS_eq : KECCAK_WORD_BITS = 7#usize := by unfold KECCAK_WORD_BITS; rfl

theorem KECCAK_INPUT_BASE_eq : KECCAK_INPUT_BASE = 48#usize := by
  unfold KECCAK_INPUT_BASE; rfl

/-- `INPUT_WORDS`: the statement's `keccakInputWords`. -/
theorem INPUT_WORDS_val : keccak.INPUT_WORDS = ok 21#usize := by
  have h58 : 40#usize + 18#usize = ok 58#usize := usize_ok_of_val _ (by step*)
  have hat : keccak.VALUE_AT = ok (Array.make 2#usize [40#usize, 58#usize]) := by
    unfold keccak.VALUE_AT keccak.VALUE_BYTES
    exact (bind_of_eq h58 _).trans rfl
  have i1 : Array.index_usize (Array.make 2#usize [40#usize, 58#usize]) 1#usize = ok 58#usize :=
    Keccak256Proofs.array_index_eq _ _ (by decide)
  have i0 : Array.index_usize (Array.make 2#usize [40#usize, 58#usize]) 0#usize = ok 40#usize :=
    Keccak256Proofs.array_index_eq _ _ (by decide)
  have h76 : 58#usize + 18#usize = ok 76#usize := usize_ok_of_val _ (by step*)
  have h56 : 40#usize + 16#usize = ok 56#usize := usize_ok_of_val _ (by step*)
  have h9 : 76#usize / 8#usize = ok 9#usize := usize_ok_of_val _ (by step*)
  have h72 : 9#usize * 8#usize = ok 72#usize := usize_ok_of_val _ (by step*)
  have h66 : 58#usize + 8#usize = ok 66#usize := usize_ok_of_val _ (by step*)
  have h74 : 58#usize + 16#usize = ok 74#usize := usize_ok_of_val _ (by step*)
  have hwords : ∃ a, keccak.VALUE_WORDS = ok a := by
    unfold keccak.VALUE_WORDS keccak.VALUE_BYTES
    exact ⟨_, (bind_of_eq hat _).trans ((bind_of_eq i1 _).trans ((bind_of_eq h76 _).trans
      ((bind_of_eq i0 _).trans ((bind_of_eq i1 _).trans ((bind_of_eq h56 _).trans
      ((bind_of_eq h9 _).trans ((bind_of_eq h72 _).trans ((bind_of_eq h66 _).trans
      ((bind_of_eq h74 _).trans rfl)))))))))⟩
  obtain ⟨a, ha⟩ := hwords
  have h18 : 13#usize + a.to_slice.len = ok 18#usize := by
    refine usize_ok_of_val _ ?_
    have h5 : a.to_slice.len.val = 5 := by simp
    step*
  have h21 : 18#usize + 3#usize = ok 21#usize := usize_ok_of_val _ (by step*)
  unfold keccak.INPUT_WORDS keccak.IW_FILL_LO layout.KECCAK_FLAGS
  exact (bind_of_eq ((bind_of_eq ha _).trans ((bind_of_eq (v := a.to_slice) rfl _).trans
    ((bind_of_eq (Library.slice_len _) _).trans h18))) _).trans h21

/-- The statement's claims as their challenges, then the pure step. -/
theorem keccakClaims_eq (out input : List E) :
    keccakClaims out input =
      (VerifierProgram.sampleChallenges keccakWordBits >>= fun challenges ↦
        .ret ((keccakOutputWeights ((eqKernel challenges).take keccakOutputWords),
            dot ((eqKernel challenges).take keccakOutputWords) out),
          (((eqKernel challenges).drop keccakInputBase).take keccakInputWords,
            dot (((eqKernel challenges).drop keccakInputBase).take keccakInputWords) input))) :=
  rfl

/-- **`keccak_claims`** runs the statement's `keccakClaims`, and its two claims have the shape
`verify_keccak` checks. See `VerifierProofs.KeccakGkr.keccak_claims_spec` (`KeccakGkr.lean`),
which this proves. -/
theorem keccak_claims_run (roots : List (Digest256 × Nat × Nat × Nat))
    (t : transcript.Transcript) (out input : Slice field.E) (h : Transcript.WF t)
    (hout : out.length = keccakOutputWords) (hinput : input.length = keccakInputWords) :
    ∃ r t', keccak_claims t out input = ok (r, t') ∧ Transcript.WF t' ∧
      t'.checked = t.checked ∧ t'.sponge.ground = none ∧
      r.1.1.length = keccakBits ∧ r.2.1.length = keccakInputWords ∧
      runV (keccakClaims (out.val.map toE) (input.val.map toE)) (toVState roots t) =
        some ((toWeighted r.1, toWeighted r.2), toVState roots t') := by
  obtain ⟨v, t2, hv, hwf2, hc2, -, hg2, hrun⟩ := Transcript.samples_spec roots t 7#usize h
  have hrun : runV (VerifierProgram.sampleChallenges keccakWordBits) (toVState roots t) =
      some (toEs v, toVState roots t2) := hrun
  have hvl : v.val.length = 7 := by
    simpa [toEs, keccakWordBits] using Whir.runV_sampleChallenges_length _ hrun
  obtain ⟨weights, hweights, hweightsv⟩ := Multilinear.eq_kernel_spec v (by
    have : (2 : ℕ) ^ v.val.length = 128 := by rw [hvl]; rfl
    exact this.trans_le (by scalar_tac))
  have hwl : weights.val.length = 128 := by
    have := congrArg List.length hweightsv
    rw [List.length_map, Bus.eqKernel_length, List.length_map, hvl] at this
    exact this
  obtain ⟨w_out, hw_out, hw_outv⟩ := Bus.vec_index_to weights 35#usize (by
    show 35 ≤ weights.val.length; omega)
  obtain ⟨s1, hs1, hs1v⟩ := vec_index_from weights 48#usize (by
    show 48 ≤ weights.val.length; omega)
  obtain ⟨w_in, hw_in, hw_inv⟩ := Whir.slice_index_to s1 21#usize (by
    show 21 ≤ s1.val.length
    rw [hs1v, List.length_drop, hwl]; decide)
  obtain ⟨v1, hv1, hv1l, hv1v⟩ := output_weights_spec w_out
  obtain ⟨e, he, hev⟩ := Multilinear.dot_spec w_out out (by
    show w_out.val.length = out.val.length
    rw [hw_outv, List.length_take, hwl, show out.val.length = 35 from hout]; rfl)
  obtain ⟨v2, hv2, hv2v⟩ := Library.to_vec field.E.Insts.CoreCloneClone (fun _ ↦ rfl) w_in
  obtain ⟨e1, he1, he1v⟩ := Multilinear.dot_spec w_in input (by
    show w_in.val.length = input.val.length
    rw [hw_inv, List.length_take, hs1v, List.length_drop, hwl,
      show input.val.length = 21 from hinput]; rfl)
  refine ⟨((v1, e), (v2, e1)), t2, ?_, hwf2, hc2, hg2 (by decide), hv1l, ?_, ?_⟩
  · unfold keccak_claims
    rw [KECCAK_WORD_BITS_eq, KECCAK_INPUT_BASE_eq]
    exact (bind_of_eq hv _).trans ((bind_of_eq (Library.vec_deref v) _).trans
      ((bind_of_eq hweights _).trans ((bind_of_eq OUTPUT_WORDS_eq _).trans
      ((bind_of_eq hw_out _).trans ((bind_of_eq hs1 _).trans
      ((bind_of_eq INPUT_WORDS_val _).trans ((bind_of_eq hw_in _).trans
      ((bind_of_eq hv1 _).trans ((bind_of_eq he _).trans ((bind_of_eq hv2 _).trans
      ((bind_of_eq he1 _).trans rfl)))))))))))
  · show v2.val.length = 21
    rw [hv2v, hw_inv, List.length_take, hs1v, List.length_drop, hwl]; rfl
  · rw [keccakClaims_eq, Whir.runV_some_bind hrun, runV_ret]
    have hW : eqKernel (toEs v) = weights.val.map toE := hweightsv.symm
    have hO : (eqKernel (toEs v)).take keccakOutputWords = w_out.val.map toE := by
      rw [hW, hw_outv, List.map_take]; rfl
    have hI : ((eqKernel (toEs v)).drop keccakInputBase).take keccakInputWords =
        w_in.val.map toE := by
      rw [hW, hw_inv, hs1v, List.map_take, List.map_drop]; rfl
    rw [hO, hI]
    simp only [toWeighted, toEs, hv1v.symm, hev, he1v, hv2v]

end VerifierProofs.KeccakGkr
