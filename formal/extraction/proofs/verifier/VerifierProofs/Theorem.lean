import VerifierProofs.Walk

/-!
# The Rust verifier is the statement's verifier

`verify_execution` (`crates/verifier/src/lib.rs`), as extracted, returns on every proof and
accepts exactly the proofs the statement's verifier `verifyWith` over Keccak-f[1600] accepts
(`formal/Statement/Verifier/Lib.lean`), on the values its arguments stand for: the bytecode's
words (`wordsOf`, `toK`), the public input's digest (`toDigest`), the proof's bytes (`bytes`).

`verify_execution_eq` is about any well-formed `Bytecode` (`Bytecode.WF`), `verify_execution_new`
about the one `Bytecode::new` returns for a list of words.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Keccak256Proofs (bytes)
open verifier

namespace VerifierProofs

/-- The statement's verifier over Keccak-f[1600] accepts exactly when its run from the seed state
returns with every byte read. -/
theorem verifyWith_iff_accepts (words : List K) (publicInput : LeanVM.Protocol.Digest256)
    (proof : Proof) :
    Id.run (verifyWith (m := Id) keccakF1600 words publicInput proof) = true ↔
      Walk.Accepts (runV (verifyExecution computedBytecodeValue words publicInput)
        ⟨⟨keccakF1600 (seedInput (fiatShamirIv words) publicInput), [], none⟩, proof, [], {}⟩) := by
  have hrun : Id.run (verifyWith (m := Id) keccakF1600 words publicInput proof) =
      match runV (verifyExecution computedBytecodeValue words publicInput)
        ⟨⟨keccakF1600 (seedInput (fiatShamirIv words) publicInput), [], none⟩, proof, [], {}⟩ with
      | some (_, s) => s.proof.isEmpty
      | none => false := rfl
  rw [hrun]
  generalize runV (verifyExecution computedBytecodeValue words publicInput) _ = o
  rcases o with _ | ⟨⟨⟩, s⟩ <;> simp [Walk.Accepts]

/-- **The extracted `verify_execution` is the statement's verifier.** For a well-formed Rust
`Bytecode`, any public input and any proof bytes, it returns (no panic, no overflow, no index out
of range), and what it returns is `Ok` exactly when the statement's `verifyWith` over
Keccak-f[1600] accepts the bytecode's words, the public input's digest and the proof's bytes.

`Bytecode.WF` is what `Bytecode::new` establishes (`Bytecode.new_spec`); the crate builds a
`Bytecode` no other way. -/
theorem verify_execution_eq (b : bytecode.Bytecode) (hb : Bytecode.WF b)
    (public_input : Array Std.U8 32#usize) (proof : Slice Std.U8) :
    ∃ r, verify_execution b public_input proof = ok r ∧
      ((∃ summary, r = .Ok summary) ↔
        Id.run (verifyWith (m := Id) keccakF1600 (wordsOf b) (toDigest public_input)
          (bytes proof.val)) = true) := by
  obtain ⟨r, hr, hiff⟩ := Walk.walk_spec b hb public_input proof
  exact ⟨r, hr, hiff.trans (verifyWith_iff_accepts _ _ _).symm⟩

/-- **`Bytecode::new`, then `verify_execution`, is the statement's verifier on the words.** A
`Bytecode` that `Bytecode::new` returns for a list of words makes `verify_execution` return, on
every public input and proof, `Ok` exactly when the statement's `verifyWith` over Keccak-f[1600]
accepts those words, the public input's digest and the proof's bytes.

`Bytecode::new` itself returns under `h`: the IV's preimage, nine bytes of tag then eight per
word, fits a `usize`. A Rust `&[u64]` occupies eight bytes per word and at most `isize::MAX`
bytes, so `h` holds of every slice a program holds; the extraction's `Slice` records only that
its length fits a `usize`. Where `Bytecode::new` rejects the words (they are not the encoding of a
program) there is no `Bytecode`, and nothing is said. -/
theorem verify_execution_new (words : Slice Std.U64) (h : 9 + 8 * words.length ≤ Usize.max)
    (public_input : Array Std.U8 32#usize) (proof : Slice Std.U8) :
    ∃ r, bytecode.Bytecode.new words = ok r ∧
      ∀ b, r = .Ok b → ∃ r', verify_execution b public_input proof = ok r' ∧
        ((∃ summary, r' = .Ok summary) ↔
          Id.run (verifyWith (m := Id) keccakF1600 (words.val.map toK) (toDigest public_input)
            (bytes proof.val)) = true) := by
  obtain ⟨r, hr, hnew⟩ := Bytecode.new_spec words h
  refine ⟨r, hr, fun b hb ↦ ?_⟩
  obtain ⟨hwf, hwords⟩ := hnew b hb
  rw [← hwords]
  exact verify_execution_eq b hwf public_input proof

/-- `Bytecode.WF` holds of some `Bytecode`, so `verify_execution_eq` is not vacuous: the bytecode
of no word, with the IV hashed from the tag alone. -/
theorem exists_wf_bytecode : ∃ b, Bytecode.WF b := by
  obtain ⟨_, _, _, d, -, -, -, -, hd⟩ := Bytecode.iv_spec (Slice.new Std.U64) (by
    simp only [Slice.length, Slice.new_val, List.length_nil]; scalar_tac)
  refine ⟨⟨0#usize, d, Slice.new _⟩, hd, ?_, ?_⟩
  · intro block hblock
    cases hblock
  · intro j block hblock
    simp at hblock

end VerifierProofs
