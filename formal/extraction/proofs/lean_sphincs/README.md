# leanSPHINCS's `verify` and byte parsers, proved from their extraction

The Rust `verify` of `crates/lean_sphincs`, as hax extracts it, is leanSPHINCS verification as the statement defines it (`formal/Statement/LeanSphincs.lean`), the function the end statement's unforgeability is about:

```lean
theorem verify_eq_verifyWithKeccak (pk : lean_sphincs.scheme.LeanSphincsPublicKey)
    (m : Array Std.U8 32#usize) (sig : lean_sphincs.scheme.LeanSphincsSignature) :
    lean_sphincs.scheme.verify pk m sig =
      ok (verifyWithKeccak (toPublicKey pk) (toMessage m) (toSignature sig))
```

It says two things: `verify` returns on every input (no panic, no overflow, no index out of range), and what it returns is the statement's verdict on the values its arguments stand for. It has no hypothesis: every function on the path is extracted with its body, down to the Keccak-f[1600] permutation.

Along the way the statement's own Keccak is checked against another specification: `keccak256_eq_reference` (`../keccak256`, `KeccakSpec.lean`) shows its Keccak-256 is the FIPS 202 sponge KECCAK[512] with Keccak's original padding, as [hash-specs](https://github.com/Verified-zkEVM/hash-specs) defines it on bits.

```sh
formal/extraction/hax.sh extract                       # the extraction is generated, not committed
(cd formal/extraction/proofs/lean_sphincs && lake build)
```

`hax.sh check` builds it after the extractions, scans it for escapes and compares the theorems' axioms with the three below (`Axioms.lean` prints them, `axioms` is what it must print: `lake env lean Axioms.lean > axioms` after a theorem is added or renamed, never to accept another axiom).

## On bytes

`verify` takes parsed structs, and the statement's verification takes bytes: its `PublicKey` and `Signature` are byte vectors, which `PublicKey.fields` and `Signature.fields` read field by field. So a Rust key or signature stands for the bytes its fields lay out (`toPublicKey`, `toSignature`, `Defs.lean`), and raw bytes stand for themselves (`publicKeyOfBytes`, `signatureOfBytes`: the same bytes, Rust's `u8`s read as `UInt8`s). The crate's parsers of a public key and of a signature, as extracted, return structs that stand for the bytes they were given, so the extracted verifier on raw bytes is the statement's verification of those bytes (`LeanSphincsProofs/Bytes.lean`):

```lean
theorem publicKey_from_bytes (b : Array Std.U8 32#usize) :
    ∃ pk, lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b

theorem signature_from_bytes (b : Array Std.U8 7740#usize) :
    ∃ sig, lean_sphincs.scheme.LeanSphincsSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b

theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 32#usize) (m : Array Std.U8 32#usize)
    (sig : Array Std.U8 7740#usize) :
    (do let pk' ← lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes pk
        let sig' ← lean_sphincs.scheme.LeanSphincsSignature.from_bytes sig
        lean_sphincs.scheme.verify pk' m sig') =
      ok (Sphincs.verifyWithKeccak (publicKeyOfBytes pk) (toMessage m) (signatureOfBytes sig))
```

No hypothesis: the parsers return on every input of their length. The signature's parser ends with a `debug_assert_eq!`, a hard assertion in the extraction, which is shown to hold.

## Layout

| file | what it proves |
| --- | --- |
| `Defs.lean` | how a Rust key and signature, and raw bytes, stand for the statement's, and each function's theorem as a `Prop` |
| `Common.lean` | `to_be_bytes` as the statement's big-endian bytes; `th` at an address |
| `Hash.lean` | `th`, the addresses and their words |
| `Digest.lean` | `h_msg`, `digest_fields`, `message_digest` |
| `Wots.lean` | `OtsKey::of_index`, `chain`, `codeword`, `encode`, `wots_leaf` |
| `Trees.lean` | `tree_root`, `fors_root` |
| `TreeFold.lean` | `tree_fold` with a visitor whose calls return is `tree_root` |
| `ForsFold.lean` | `fors_recover` with a visitor whose calls return is `fors_root` |
| `Verify.lean` | `path_range`, the loop over the layers, `verify` on the fields, given the theorems above |
| `Fields.lean` | the statement reads a Rust key's and signature's fields back out of their bytes |
| `Theorem.lean` | the composition |
| `Bytes.lean` | `at`, `layer_offset`, `path_layer`, both `from_bytes`; `verify` on bytes |

What is not about leanSPHINCS is in `../keccak256` (`Keccak256Proofs`), which this package and `../lean_xmss` require: how Rust's bytes stand for the statement's (`toDigest`, `toMessage`), `HasherSpec` and its proof down to the permutation (`Hasher.lean`, `Sponge.lean`, `Permutation.lean`, `KeccakSpec.lean`, `Keccak.lean`), the Merkle fold `path_root` (`Path.lean`), and the Rust library models as equations (`Common.lean`, `Library.lean`, `Bytes.lean`).

## What it rests on

`#print axioms` of `verify_eq_verifyWithKeccak` and of each theorem on bytes gives `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no `bv_decide`, no option set, and no hypothesis.

- **The patches.** The theorem is about the patched Rust (`crates/{lean_sphincs,keccak256}/proofs/*/patches/pre`), not the committed Rust. Nothing in Lean relates the two. What does is tests, which `hax.sh test` runs on the patched source: each patch ships a test of every item it rewrites or adds against the code it replaced, copied into the test (the indexed loops against the iterator forms; `path_root`, `tree_root` and `fors_root` against the folds with a counting visitor; `verify` against the source's `verify` on a real signature and on tampered ones), and its heading records the deliberate break of the rewrite each test was seen to fail on. That is agreement on the inputs tried, not a proof. One of the patches' claims is also proved, on the extraction: `scheme::tree_fold`, with any visitor whose calls return, is `scheme::tree_root`, as computations (`tree_fold_eq_tree_root_of_inv`, `TreeFold.lean`, from `Keccak256Proofs.path_fold_eq_path_root_of_inv`), and `fors::fors_recover` is `fors::fors_root` (`fors_recover_eq_fors_root_of_inv`, `ForsFold.lean`, from `Keccak256Proofs.path_fold_mut_bind_eq_of_inv`); each pair differs, as extracted, in the visitor alone. It leaves assumed that the closure `|_| ()` the source's `verify` passes is such a visitor: the extraction does not contain it, as Aeneas mistranslates it, and `tree_fold_noVisit` and `fors_recover_noVisit` are the theorems at a model of it written by hand (`Keccak256Proofs.NoVisit`). The `fors_recover` extracted is itself patched (the fourth patch: a loop over the trees for `array::from_fn`, and `keccak256::path_fold_mut` on the visitor for `path_fold` on `&mut visit`), and that it is the source's is a test, `fors_recover_by_a_loop_matches_the_source`, on the key and on every pair shown. `verify` against the source's stays a test. The third patch is for the signature's parser: `LeanSphincsSignature::from_bytes`, whose closures take every field off a cursor one of them moves and write the path nodes into an array outside them, which Aeneas does not translate, reads each field at its offset instead, and is tested against the source's on bytes no two 16-byte windows of which are equal and whose 4-byte counters are found nowhere else in either byte order. The public key's parser is extracted as written.
- **Which permutation.** `keccak256` has one `permute` for x86-64 and one for every other architecture, and on a CPU with AVX-512 a third, in AVX-512 intrinsics, for a single state. The extraction is of the second, on every host. The first is extracted beside it, with its loop over the round constants by index, and proved to be the same computation at `u64` (`Keccak256Proofs.keccak_f_two_states_eq_keccak_f`); the AVX-512 one is not covered.
- **The toolchain and its models.** Charon, Aeneas (here a fork, pinned in `lakefile.toml`, for Lean v4.36.0), the hax Lean library's models of `core`, and `CoreModelsExt`.
- **How Rust values are read.** `toPublicKey`, `toSignature` (`Defs.lean`) and `toMessage` (`Keccak256Proofs.Defs`) are definitions to be read, not proved: a message is the statement's `Message` of its bytes, a key the 32 bytes `seed || root` (`publicKeyBytes`), a signature the 7740 bytes `signatureBytes` gives, the randomizer, the 24 FORS openings, then the three layers from the bottom, each its counter in 4 bytes big endian, its chain values and its own path nodes. That is the layout the crate's `to_bytes` writes, which nothing here proves: the encoders (`to_bytes`, serde) are not covered, and nothing here says `to_bytes` writes what `from_bytes` reads. What is proved is that these are the bytes the statement reads the Rust fields out of: `(toPublicKey pk).fields` and `(toSignature sig).fields` are the Rust fields, every `[u8; 16]` read as the `BitVec 128` whose little-endian bytes it is (`toPublicKeyFields`, `toSignatureFields`; `toPublicKey_fields`, `toSignature_fields`, `Fields.lean`). The maps are total and `toDigest` is injective.
- **The caller of the parsers.** The theorems on bytes are about `from_bytes` on arrays of the right length. Whatever cuts those arrays out of a longer input is not covered.
- **hash-specs**, as a pivot only: the Rust permutation and the statement's are each proved equal to its Keccak-f on lanes, so its definitions do not enter what the theorem says.

## To do: EthLib's specification

The theorem's right-hand side is leanVM's own statement, `formal/Statement/LeanSphincs.lean`. Upstream's [#945](https://github.com/leanEthereum/leanVM/pull/945) replaces it by [EthLib](https://github.com/ethereum/EthLib)'s, as [#918](https://github.com/leanEthereum/leanVM/pull/918) does for leanXMSS and [#944](https://github.com/leanEthereum/leanVM/pull/944) for Keccak. Once the statement here is EthLib's, this theorem is about EthLib's verifier, and the proofs are to be repaired against it (`.claude/skills/sync-fork`).

EthLib has the specification already: `EthLib.Cryptography.Sphincs.Verify.verifyWith`, over a hash on bytes. Read side by side with the statement, it is the same scheme: the parameters, the address layout, the message digest, the chain, tree and FORS conventions, and the sizes agree. What differs is how values are written (bytes for little-endian bit vectors, `Vector` for functions on `Fin`, a hash on bytes for a permutation with the sponge around it) and which Keccak-f definition is underneath. Until upstream moves, stating this theorem against EthLib directly would take a bridge between the two specifications, which is the work upstream's follow-up will do. Lean, Mathlib and hash-specs are at the versions EthLib uses; that it builds beside Aeneas and hax in this package is untested.

## What the proofs found

No disagreement between the Rust and the statement: byte and bit orders, the address layout, the digest's fields, the codeword and its sum, the chains, the folds and the layer paths all match. What the work did turn up is about the approach:

1. **The verified `verify` is not the shipped `verify`.** Every loop on its path is patched: `path_range`, `of_index`, `codeword`'s sum and `h_msg` are rewritten to indexed loops, and `tree_fold` and `fors_recover` are replaced by `tree_root` and `fors_root`, new functions that drop the visitor. The second is not a mechanical rewrite. The link to the committed Rust is the tests the patches ship, each rewrite against its original.
2. **`debug_assert!` is extracted as a hard assertion.** `chain` panics in the model when `start + steps >= CHAIN_LEN`; a release build has no such check. The proof shows it cannot fire from `verify`, so nothing is lost here, but a function proved "total" in the model can be stricter than the binary, and one that is not total in the model may still run in release.
3. **What was opaque was so for want of a model, not for difficulty.** `absorb` and `digest_of` needed a two-line indexed-loop patch each, and the permutation's rounds extract as written once the vector lane types are left out. Two things around them did need a patch: the choice of `permute` under `cfg(target_arch)`, and two trait methods with default bodies Aeneas rejects, which make the whole trait instance untranslatable unless they move to a trait of their own.
4. **A hand-written model is on the path.** `Ord::min` in `Hasher::update` resolves to `core.cmp.Ord.min` in `CoreModelsExt/Core.lean`. It is right for this use, and it is trusted.
5. **A library model differs in shape from the Rust.** `u64::rotate_left` is modelled as `(x << m) ^ (x >> (64 - m))`, an XOR where the definition has an OR, with `m = 0` a case of its own; the two agree because the halves share no bit. And `to_le_bytes` is a closure over the byte index where `to_be_bytes` is a primitive.
6. **The statement's Keccak agrees with FIPS 202's.** No difference in rotation offsets, π, round constants, padding (the one byte `0x81` at 135 remaining bytes included) or output.
7. **Library models are heavier than the Rust.** `array::repeat` builds a sequence and removes its head `N` times, `copy_from_slice` is a `mapM` of `clone`, `as_flattened` fails past `usize::MAX` bytes, constants are computations that have to be proved to return. Each had to be given an equation before use (`Common.lean`); none was found wrong.
8. **The mutable-borrow return of `update` matters.** `Hasher::update` returns `&mut Self`, which Aeneas gives as a value and a back-function. The proofs need that function to be the identity, which it is in the extraction; an assumption placed on an opaque `update` would have to say so.
9. **Reduction is a hazard.** A hypothesis whose type is a `match` on the statement's verifier makes Lean's linters and `omega` try to evaluate Keccak. The proofs keep such terms generalized. Rewriting under a `usize` literal's bound proof silently does nothing in places, hence the `erw`s.
10. **Two hypotheses of `Defs.lean` are unused.** `k.layer.val < 2 ^ 32` in `KeyAdrsSpec` and `TreeAdrsSpec`: the Rust's `as u32` truncates and so does the statement's address.
11. **`wots_leaf`'s codeword is unconstrained.** `WotsLeafSpec` speaks of the leaf alone, which is all `verify` uses.
12. **Width.** Nothing depends on `usize` being 64 bits; the proofs use `2^32 <= usize::MAX + 1` at most.
13. **The parser and the statement agree on every byte.** The key is `PK.seed`'s 16 bytes then `PK.root`'s. The signature is the randomizer in bytes 0 to 15, then the 24 FORS openings of 176 bytes, each a secret and 10 path nodes, then the three layers from the bottom, at bytes 4240, 5396 and 6552, each a counter of 4 bytes, 64 chain values, and the layer's 8, 8 or 10 path nodes. Every 16-byte value is read little endian and the counter big endian, `u32::from_be_bytes` in the Rust and `ofBigEndianBytes` in the statement.
14. **One array of path nodes, three paths.** The Rust keeps the 26 path nodes of the three layers in one array, layer `l`'s from `path_range(l).start`, and `toLayerSignature` reads layer `l`'s node `z` at `bitsBelowLayer l + z`. The parser fills node `8 l + z` from byte `1028 + 16 z` of layer `l`'s bytes, where the statement reads layer `l`'s node `z`; the two indexings agree because `bitsBelowLayer l = 8 l` is the sum of the heights below, which holds for the heights 8, 8, 10 and would not for a bottom layer of another height.
15. **`debug_assert_eq!` holds**, so the extraction's hard assertion never fires. The source asserts that its cursor ends at `SIG_SIZE`; the patched parser has no cursor and asserts `layer_offset(LAYERS) == SIG_SIZE`, the offset after the last layer, which is 7740. The patch's tests run in release, where the assertion is compiled out; what it asserts is checked by a line of the test.
16. **The layers' offsets are sums on both sides.** The statement's `layerSignatureOffset` adds the byte counts of the layers below, and the Rust's `layer_offset` does the same from the end of the FORS openings; they give the three offsets above.
