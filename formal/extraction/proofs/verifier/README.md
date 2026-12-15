# The Rust verifier's `verify_execution`, proved from its extraction

The Rust `verify_execution` of `crates/verifier`, as hax extracts it, is the statement's verifier `verifyWith` over Keccak-f[1600] (`formal/Statement/Verifier/Lib.lean`), the function the soundness statement is about:

```lean
theorem verify_execution_eq (b : bytecode.Bytecode) (hb : Bytecode.WF b)
    (public_input : Array Std.U8 32#usize) (proof : Slice Std.U8) :
    ∃ r, verify_execution b public_input proof = ok r ∧
      ((∃ summary, r = .Ok summary) ↔
        Id.run (verifyWith (m := Id) keccakF1600 (wordsOf b) (toDigest public_input)
          (bytes proof.val)) = true)
```

It says two things. `verify_execution` returns on every public input and every proof (no panic, no overflow, no index out of range). And what it returns is `Ok` exactly when the statement's verifier accepts the values the arguments stand for, so a proof the statement rejects is rejected by the Rust, and a proof the statement accepts is accepted.

Its one hypothesis, `Bytecode.WF b`, is what `Bytecode::new` establishes, and the crate builds a `Bytecode` no other way. Through `Bytecode::new` the theorem is on the words themselves:

```lean
theorem Bytecode.new_spec (words : Slice Std.U64) (h : 9 + 8 * words.length ≤ Usize.max) :
    ∃ r, bytecode.Bytecode.new words = ok r ∧
      ∀ b, r = .Ok b → Bytecode.WF b ∧ wordsOf b = words.val.map toK

theorem verify_execution_new (words : Slice Std.U64) (h : 9 + 8 * words.length ≤ Usize.max)
    (public_input : Array Std.U8 32#usize) (proof : Slice Std.U8) :
    ∃ r, bytecode.Bytecode.new words = ok r ∧
      ∀ b, r = .Ok b → ∃ r', verify_execution b public_input proof = ok r' ∧
        ((∃ summary, r' = .Ok summary) ↔
          Id.run (verifyWith (m := Id) keccakF1600 (words.val.map toK) (toDigest public_input)
            (bytes proof.val)) = true)
```

The hypothesis `h` is about the model, not the program. `Bytecode::new` builds the Fiat-Shamir IV's preimage in a `Vec<u8>`, nine bytes of tag then eight per word, and the model of a `Vec` fails past `usize::MAX` entries. A Rust `&[u64]` occupies eight bytes per word and at most `isize::MAX` bytes, so `h` holds of every slice a program holds; the extraction's `Slice` records only that its length fits a `usize`, and `usize` may be 32 bits wide there. Nothing about the proof or the public input is assumed.

```sh
formal/extraction/hax.sh extract                       # the extraction is generated, not committed
(cd formal/extraction/proofs/verifier && lake build)
```

`Axioms.lean` prints the three theorems' axioms, and `axioms` is what it must print: `lake env lean Axioms.lean > axioms` after a theorem is added or renamed, never to accept another axiom.

## How Rust values are read

The maps are definitions to be read, not proved. Each is a total function.

- A `u64` word of the bytecode is the statement's `K` with the same 64 bits (`toK`, `Defs.lean`), and a Rust `E`, three `u64` limbs, the statement's `E` limb by limb (`toE`).
- The public input `[u8; 32]` is the statement's digest of four words, word `i` its bytes `8 i` to `8 i + 7`, little endian (`toDigest`, `Hash.lean`).
- The proof `&[u8]` is its bytes (`bytes`, of `Keccak256Proofs`: a Rust `u8` read as a `UInt8`).
- A Rust `Bytecode` does not hold its words. It holds their count, the IV hashed from them, and for each block of `2^14` consecutive words every distinct nonzero word with the positions where it occurs. `wordsOf` (`Bytecode/Defs.lean`) reads the words back: the word at a position is the one its block lists there, zero where none is listed. `Bytecode.WF` says the rest is derived from them: the IV is the statement's `fiatShamirIv` of the words, no block lists a position twice, and every listed position is within its block and within the words.

`exists_wf_bytecode` (`Theorem.lean`) gives a `Bytecode` that satisfies `Bytecode.WF`, so `verify_execution_eq` is about something.

Inside the proofs, a Rust `Transcript` stands for the statement's verifier state (`toVState`, `Transcript/Defs.lean`), and each layer's file says how its own values are read.

## Layout

One file per Rust module, bottom up, each with its helpers in the directory of its name.

| file | what it proves |
| --- | --- |
| `Defs.lean` | how a Rust `K` and `E` stand for the statement's |
| `Field.lean`, `FieldExtra.lean` | `field.rs`: the operations of `K` and `E`, their bytes, `powers` |
| `Hash.lean` | `hash.rs`: the verifier's Keccak-f[1600] and Keccak-256, a digest's words and halves |
| `Merkle.lean` | `merkle.rs`: `hash_pair`, `hash_leaf` |
| `Multilinear.lean` | `multilinear.rs`: `multilinear_eval`, `eq_kernel`, `dot`, the placements |
| `RingSwitch.lean` | `ring_switch.rs`: the ring switch's target and weight |
| `Transcript.lean` | `transcript.rs`: every operation of the transcript against the statement's run of the matching verifier program, the end of the proof |
| `Whir.lean` | `whir.rs`: the ladder, the queries, the opening |
| `StackOpening.lean` | `read_ood`, `ColumnClaim::on_stack`, `verify_stacked_opening` |
| `Bus.lean` | `bus.rs`: `verify_bus_balance`, `table_sumcheck` |
| `KeccakGkr.lean` | `keccak.rs`: `keccak_claims`, `verify_keccak` |
| `Layout.lean` | `layout.rs`: `build_layout`, the tables and their forms |
| `Bytecode.lean` | `bytecode.rs`: `Bytecode::evaluate` as the statement's `multilinearEval` of the words, `Bytecode::new` |
| `Walk.lean` | `lib.rs`: `walk`, checked, step by step against the statement's `verifyExecution` and `runProof` |
| `Theorem.lean` | the composition: `verify_execution_eq`, `verify_execution_new` |

`Walk.lean` is where the layers meet. Every theorem below it carries the preconditions its Rust function needs (a length, a range, a layout that fits the arithmetic, a claim's column within the placements, the stack's root being the one commitment read before the opening), and `walk_spec` discharges each from what `walk` itself checks and from `build_layout`'s theorem, so none reaches the end theorem. `Walk/Steps.lean` has the statement's side of each step, `Walk/Loops.lean` and `Walk/Library.lean` the loops and library calls of `lib.rs`, `Walk/LayoutFacts.lean` what a layout `buildLayout` returns satisfies, `Walk/Run.lean` the shape of what the statement's steps return.

## What it rests on

`#print axioms` of the three theorems gives `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no `bv_decide`, no option set.

- **The patches.** The theorems are about the patched Rust (`crates/verifier/proofs/verifier/patches/pre`), not the committed Rust, and the verifier is patched throughout: loops by index where the source has iterator chains, a claim's weight as data where the source has a closure, the tables' columns by number, `Bytecode::new` without a `BTreeMap`. Nothing in Lean relates the two. What does is tests, which `hax.sh test` runs on the patched source: each patch ships a test of every item it rewrites or adds against the code it replaced, copied into the test, and its heading records the deliberate breaks each test was seen to fail on. That is agreement on the inputs tried, not a proof.
- **The toolchain and its models.** Charon, Aeneas (here a fork, pinned in `lakefile.toml`), the hax Lean library's models of `core` and `alloc`, and `CoreModelsExt`, the hand-written models of the standard-library items that library lacks. A model that differs from the Rust library makes the theorem about something else than the binary.
- **The statement.** The right-hand side is `formal/Statement/Verifier/`, which this package reads and does not change. The permutation is `keccakF1600`, and the verifier's own Keccak-f[1600] in `hash.rs` is proved to be it (`Hash.lean`).
- **The shared lemmas.** `../keccak256` (`Keccak256Proofs`): the Rust library models' equations and Keccak-f[1600].

## What is not covered

- **`replay_unchecked`**, which is `walk` with `checked = false`: it accepts invalid proofs by design, and nothing here is about it.
- **`verify_keccak_batch`**, the Keccak reduction's entry point for benchmarks and tests.
- **The `Summary`.** The theorem says when the result is `Ok`, not what the `Summary` in it holds, nor which `VerifierError` a rejection carries.
- **A bytecode `Bytecode::new` rejects.** `Bytecode::new` returns an error on words that are not the encoding of a program. The statement's verifier has no such check, so on such words the Rust is the stricter of the two, and no theorem here relates them. Only that the encoding check returns is proved, not what it decides.
- **The compiled code.** The theorems are about the extracted source's meaning. `crates/verifier` has no `core::arch` and no `cfg(target_arch)`, but what a compiler makes of it, vectorized or not, is outside them.
- **The other two verifiers.** The recursion guest and the provers are not part of this package.
- **Width.** Nothing assumes `usize` is 64 bits. `h` above is the one place where a 32-bit `usize` in the model asks for more than the Rust's own checks give.
