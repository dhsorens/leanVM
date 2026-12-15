import VerifierProofs.Bytecode.Defs
import VerifierProofs.Bytecode.EvalLoops
import VerifierProofs.Bytecode.NewIv
import VerifierProofs.Bytecode.NewBlocks

/-!
# The bytecode: `crates/verifier/src/bytecode.rs`

A Rust `Bytecode` stands for the statement's list of words `wordsOf` of it, and keeps
`Bytecode.WF` (`VerifierProofs/Bytecode/Defs.lean`).

* `Bytecode::evaluate` is the statement's `multilinearEval` of the words at the point
  (`Bytecode.evaluate_spec`), so the walk's last check is the statement's `computedBytecodeValue`.
* `Bytecode::new` builds a well-formed `Bytecode` standing for the words it is given
  (`Bytecode.new_spec`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM.Parameters
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs

/-- **`Bytecode::evaluate`** is the statement's `multilinearEval` of the bytecode's words: `Ok`
with that value exactly when the point has as many coordinates as the words' log-count, and
`MultilinearSize` otherwise. The Rust shifts a `usize` by the point's length, so the length is
below the `usize`'s width. -/
theorem Bytecode.evaluate_spec (b : bytecode.Bytecode) (hb : Bytecode.WF b) (point : Slice field.E)
    (hpoint : point.length < 64 → 2 ^ point.length ≤ Usize.max) :
    ∃ r, bytecode.Bytecode.evaluate b point = ok r ∧
      if point.length < 64 ∧ b.len.val = 2 ^ point.length then
        ∃ e, r = .Ok e ∧ toE e = multilinearEval ((wordsOf b).map ofK) (point.val.map toE)
      else r = .Err .MultilinearSize := by
  unfold bytecode.Bytecode.evaluate
  rust_steps [Library.slice_len point, Bytecode.size_check b point hpoint]
  by_cases hsize : point.length < 64 ∧ b.len.val = 2 ^ point.length
  · obtain ⟨hlt, hlen⟩ := hsize
    have hfits : 2 ^ point.val.length ≤ Usize.max := hpoint hlt
    -- the point, cut at the block's coordinates
    have hcut : (if (Slice.len point).val ≤ bytecode.BLOCK_LOG.val then Slice.len point
        else bytecode.BLOCK_LOG).val = min point.val.length blockLog := by
      rw [← Bytecode.BLOCK_LOG_val]
      split_ifs with h <;> simp at h ⊢ <;> omega
    obtain ⟨low, high, hsplit, hlow, hhigh⟩ := RingSwitch.split_at point _ (by
      rw [hcut]; exact Nat.min_le_left _ _)
    rw [hcut] at hlow hhigh
    obtain ⟨low_weights, hlw, hlwv⟩ := Multilinear.eq_kernel_spec low (by
      refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hfits
      show low.val.length ≤ _
      rw [hlow, List.length_take]; omega)
    obtain ⟨high_weights, hhw, hhwv⟩ := Multilinear.eq_kernel_spec high (by
      refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hfits
      show high.val.length ≤ _
      rw [hhigh, List.length_drop]; omega)
    have hlowl : low_weights.val.length = 2 ^ min point.val.length blockLog := by
      have := congrArg List.length hlwv
      rw [List.length_map, Bytecode.eqKernel_length, List.length_map, hlow, List.length_take]
        at this
      rw [this]; congr 1; omega
    have hhighl : high_weights.val.length =
        2 ^ (point.val.length - min point.val.length blockLog) := by
      have := congrArg List.length hhwv
      rwa [List.length_map, Bytecode.eqKernel_length, List.length_map, hhigh, List.length_drop]
        at this
    obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
    have hcount : (if (Slice.len b.blocks).val ≤ (Slice.len high_weights).val then
        Slice.len b.blocks else Slice.len high_weights).val =
        min b.blocks.length high_weights.length := by
      split_ifs with h <;> simp [Slice.length] at h ⊢ <;> omega
    obtain ⟨value, hvalue, hvaluev⟩ := Bytecode.evaluate_loop_spec b.blocks low_weights
      high_weights _ hcount (by
        intro block hblock entry hentry i hi
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hblock
        obtain ⟨hi14, hilen⟩ := hb.positions j block hj entry hentry i hi
        show i < low_weights.val.length
        rw [hlowl]
        have hlen' : b.len.val = 2 ^ point.val.length := hlen
        by_cases hn : point.val.length < blockLog
        · rw [Nat.min_eq_left hn.le]; omega
        · rw [Nat.min_eq_right (by omega)]; exact hi14) zero hzerov
    refine ⟨.Ok value, ?_, ?_⟩
    · exact (bind_of_eq (Multilinear.require_true _ _ (decide_eq_true ⟨hlt, hlen⟩)) _).trans
        ((bind_of_eq (Multilinear.branch_ok ()) _).trans
        ((bind_of_eq (Keccak256Proofs.Hasher.usize_min _ _) _).trans ((bind_of_eq hsplit _).trans
        ((bind_of_eq hlw _).trans ((bind_of_eq hhw _).trans ((bind_of_eq hzero _).trans
        ((bind_of_eq (Library.vec_len b.blocks) _).trans
        ((bind_of_eq (Library.vec_len high_weights) _).trans
        ((bind_of_eq (Keccak256Proofs.Hasher.usize_min _ _) _).trans
        ((bind_of_eq hvalue _).trans rfl))))))))))
    · rw [ite_eq_left ⟨hlt, hlen⟩]
      refine ⟨value, rfl, ?_⟩
      rw [hvaluev, hcount, Bytecode.multilinearEval_wordsOf b hb _ (by simpa using hlen), hlwv,
        hhwv, hlow, hhigh]
      simp only [Slice.length, hhighl, List.length_map, List.map_take, List.map_drop]
      rfl
  · refine ⟨.Err .MultilinearSize, ?_, by rw [ite_eq_right hsize]⟩
    exact (bind_of_eq (Multilinear.require_false _ _ (decide_eq_false hsize)) _).trans
      ((bind_of_eq (Multilinear.branch_err _) _).trans (Multilinear.from_residual_err _ _))

/-- **`Bytecode::new`** returns, and what it accepts is a well-formed `Bytecode` that stands for
the words it was given. The Rust builds the IV's preimage, nine bytes of tag and eight for each
word, in a `Vec`: its length fits a `usize`, which holds of every Rust slice of words (a slice
is at most `isize::MAX` bytes) and which the extraction's `Slice` does not record. -/
theorem Bytecode.new_spec (words : Slice Std.U64) (h : 9 + 8 * words.length ≤ Usize.max) :
    ∃ r, bytecode.Bytecode.new words = ok r ∧
      ∀ b, r = .Ok b → Bytecode.WF b ∧ wordsOf b = words.val.map toK := by
  obtain ⟨valid, hvalid⟩ := Bytecode.is_valid_encoding_total words
  unfold bytecode.Bytecode.new
  cases valid with
  | false =>
    exact ⟨.Err .BytecodeShape, (bind_of_eq hvalid _).trans
      ((bind_of_eq (Multilinear.require_false _ _ rfl) _).trans
      ((bind_of_eq (Multilinear.branch_err _) _).trans (Multilinear.from_residual_err _ _))),
      fun b hb ↦ by cases hb⟩
  | true =>
    obtain ⟨s, v, v1, d, hs, hv, hv1, hd, hdv⟩ := Bytecode.iv_spec words h
    have hfit : words.val.length + 2 ^ 14 ≤ Usize.max := by
      have hmax : 4294967295 ≤ Usize.max := by scalar_tac
      have h' : 9 + 8 * words.val.length ≤ Usize.max := h
      omega
    obtain ⟨blocks, hblocks, hcover, hcut⟩ := WP.spec_imp_exists (Bytecode.blocks_of_spec words hfit)
    rust_steps [hvalid, Multilinear.require_true _ VerifierError.BytecodeShape rfl,
      Multilinear.branch_ok (), hs, hv, hv1, Library.vec_deref v1, hd, Library.slice_len words,
      hblocks]
    refine ⟨_, rfl, fun b hb ↦ ?_⟩
    obtain rfl : { len := words.len, fiat_shamir_iv := d, blocks := blocks } = b := by
      injection hb
    obtain ⟨hw, hnodup, hpos⟩ := Bytecode.wordsOf_of_cut
      { len := words.len, fiat_shamir_iv := d, blocks := blocks } words.val (by simp) hcover hcut
    exact ⟨⟨by rw [hw]; exact hdv, hnodup, hpos⟩, hw⟩

end VerifierProofs
