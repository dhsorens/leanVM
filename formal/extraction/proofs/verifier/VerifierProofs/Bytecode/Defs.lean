import VerifierProofs.Hash
import VerifierProofs.Multilinear

/-!
# How a Rust `Bytecode` stands for the statement's bytecode

A Rust `Bytecode` (`crates/verifier/src/bytecode.rs`) does not hold its words: it holds their
count, the Fiat-Shamir IV hashed from them, and, for each block of `2^14` consecutive words, every
distinct nonzero word with the positions where it occurs. The statement's bytecode is the list of
words (`formal/Statement/Verifier/Lib.lean`).

`wordsOf` reads the words back out of the blocks, and `Bytecode.WF` says the rest of the record is
derived from them: what `Bytecode::new` establishes and `Bytecode::evaluate` and the walk rely
on.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open LeanVM.Parameters
open LeanVM.Protocol.Verifier
open verifier

namespace VerifierProofs

/-- The positions a block's entry lists. -/
def entryPositions (entry : field.K × alloc.vec.Vec Std.U16) : List ℕ := entry.2.val.map (·.val)

/-- The word a block holds at a position: the word of the first entry listing it, zero where no
entry does. -/
def blockWord (block : List (field.K × alloc.vec.Vec Std.U16)) (position : ℕ) : K :=
  ((block.find? fun entry ↦ decide (position ∈ entryPositions entry)).map fun entry ↦
    toK entry.1).getD 0

/-- The log-size of a block of `Bytecode::evaluate`, the Rust `BLOCK_LOG`. -/
def blockLog : ℕ := 14

/-- **The statement's bytecode a Rust `Bytecode` stands for**: its `len` words, the word at
position `p` the one block `p / 2^14` holds at `p % 2^14`, zero past the blocks. -/
def wordsOf (b : bytecode.Bytecode) : List K :=
  (List.range b.len.val).map fun p ↦
    (b.blocks.val[p / 2 ^ blockLog]?.map fun block ↦ blockWord block.val (p % 2 ^ blockLog)).getD 0

/-- **What a Rust `Bytecode` keeps, from `Bytecode::new` on**: the IV is the statement's
`fiatShamirIv` of its words; and in each block no position is listed twice, and each listed
position is within the block and, counted from the block's start, within the words. -/
structure Bytecode.WF (b : bytecode.Bytecode) : Prop where
  iv : toDigest b.fiat_shamir_iv = fiatShamirIv (wordsOf b)
  nodup : ∀ block ∈ b.blocks.val, (block.val.flatMap entryPositions).Nodup
  positions : ∀ (j : ℕ) block, b.blocks.val[j]? = some block → ∀ entry ∈ block.val,
    ∀ i ∈ entryPositions entry, i < 2 ^ blockLog ∧ 2 ^ blockLog * j + i < b.len.val

@[simp] theorem wordsOf_length (b : bytecode.Bytecode) : (wordsOf b).length = b.len.val := by
  simp [wordsOf]

end VerifierProofs
