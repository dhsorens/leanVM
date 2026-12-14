# leanXMSS's `verify` and byte parsers, proved from their extraction

The Rust `verify` of `crates/lean_xmss`, as hax extracts it, is leanXMSS verification as the statement defines it (`formal/Statement/LeanXmss.lean`), the function the end statement's unforgeability is about:

```lean
theorem verify_eq_verifyWithKeccak (pk : lean_xmss.scheme.LeanXmssPublicKey)
    (m : Array Std.U8 36#usize) (sig : lean_xmss.scheme.LeanXmssSignature) :
    lean_xmss.scheme.verify pk m sig =
      ok (verifyWithKeccak (toPublicKey pk) (toMessage m) (toSignature sig))
```

It says two things: `verify` returns on every input (no panic, no overflow, no index out of range), and what it returns is the statement's verdict on the values its arguments stand for. It has no hypothesis: every function on the path is extracted with its body, down to the Keccak-f[1600] permutation.

```sh
formal/extraction/hax.sh extract                       # the extraction is generated, not committed
(cd formal/extraction/proofs/lean_xmss && lake build)
```

`hax.sh check` builds it after the extractions, scans it for escapes and compares the theorems' axioms with the three below (`Axioms.lean` prints them, `axioms` is what it must print: `lake env lean Axioms.lean > axioms` after a theorem is added or renamed, never to accept another axiom).

## On bytes

`verify` takes parsed structs, and the statement's verification takes bytes: its `PublicKey` and `Signature` are byte vectors, which `PublicKey.fields` and `Signature.fields` read field by field. So a Rust key or signature stands for the bytes its fields lay out (`toPublicKey`, `toSignature`, below), and raw bytes stand for themselves (`publicKeyOfBytes`, `signatureOfBytes`: the same bytes, Rust's `u8`s read as `UInt8`s). The crate's parsers of a public key and of a signature, as extracted, return structs that stand for the bytes they were given, so the extracted verifier on raw bytes is the statement's verification of those bytes (`LeanXmssProofs/Bytes.lean`):

```lean
theorem publicKey_from_bytes (b : Array Std.U8 36#usize) :
    ∃ pk, lean_xmss.scheme.LeanXmssPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b

theorem signature_from_bytes (b : Array Std.U8 1894#usize) :
    ∃ sig, lean_xmss.scheme.LeanXmssSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b

theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 36#usize) (m : Array Std.U8 36#usize)
    (sig : Array Std.U8 1894#usize) :
    (do let pk' ← lean_xmss.scheme.LeanXmssPublicKey.from_bytes pk
        let sig' ← lean_xmss.scheme.LeanXmssSignature.from_bytes sig
        lean_xmss.scheme.verify pk' m sig') =
      ok (LeanXmss.verifyWithKeccak (publicKeyOfBytes pk) (toMessage m) (signatureOfBytes sig))
```

No hypothesis: the parsers return on every input of their length. The signature's parser ends with `debug_assert!(rest.is_empty())`, a hard assertion in the extraction, which is shown to hold.

## Layout

| file | what it proves |
| --- | --- |
| `Defs.lean` | how a Rust key and signature, and raw bytes, stand for the statement's |
| `Common.lean` | `u32::to_be_bytes` as the statement's `bigEndian 4`, `u64::from_le_bytes`, an array's iterator, a loop with an invariant |
| `Hash.lean` | `hash::adrs`, and `keccak256::th` and `th_digests` at a domain's address as the statement's hash at that domain |
| `Codeword.lean` | `u64::count_ones`, a loop in the library's model, the digit sum two of them give, and the statement's digit sum as that of a number's base-4 digits |
| `Wots.lean` | `chain_adrs`, `chain_step`, `chain`, `chain_ends`, `is_codeword`, `value_lanes`, `digits`, `codeword`, `digest_input`, `message_digest`, `wots_pk`, `wots_leaf` |
| `Verify.lean` | the statement reads a Rust key's and signature's fields back out of their bytes; `node`, `tree_fold`, `verify`, given the hasher |
| `Theorem.lean` | the composition, with the hasher proved |
| `Bytes.lean` | `take`, `at`, both `from_bytes`; `verify` on bytes |
| `Injective.lean` | `toPublicKey` and `toSignature` are injective |

The hasher and the one-shot `keccak256::hash`, the permutation under them, the tweakable hash `keccak256::th` with its address `adrs` and the framing `frame`, the Merkle fold `keccak256::path_fold` and the Rust library models both schemes' proofs step through are in `../keccak256` (`Keccak256Proofs`), which this package and `../lean_sphincs` require. The lemmas here are stated over any permutation `π` the hasher computes Keccak-256 over (`HasherSpec π`); `Theorem.lean` gives them the one proved, `hasherSpec_of_sponge spongeSpec`.

## How Rust values are read

`toPublicKey`, `toMessage` and `toSignature` are definitions to be read, not proved (`Defs.lean`; `toMessage` is in `Keccak256Proofs.Defs`):

- a message `[u8; 36]` is the statement's `Message` of those bytes;
- the public key is the 36 bytes `merkle_root || public_param` (`publicKeyBytes`);
- the signature is the 1894 bytes `leaf_index || randomizer || chain_values || path` (`signatureBytes`): the `u32` in 4 bytes little endian, then every 18-byte array as it is, in order.

That is the layout the crate's `to_bytes` writes, which nothing here proves: `to_bytes` is not extracted. What is proved is that these are the bytes the statement reads the Rust fields out of. With a `[u8; 18]` (a digest, the public parameter, a randomizer) read as the `BitVec 144` whose `littleEndianBytes 18` are its bytes (`toDigest`), and the `u32` as the statement's `LeafIndex` of the same value, `(toPublicKey pk).fields` is the root and the parameter, and `(toSignature sig).fields` is the leaf index, the randomizer, `chain_values[i]` as `chainValues i` and `path[z]` as `authenticationPath z` (`toPublicKey_fields`, `toSignature_fields`, `Verify.lean`).

The maps are total, and injective (`toDigest_inj`, `toMessage_inj`, `toPublicKey_inj`, `toSignature_inj`): distinct Rust inputs are distinct statement inputs.

## What it rests on

`#print axioms verify_eq_verifyWithKeccak` gives `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no `bv_decide`, no option set, and no hypothesis.

- **The patches.** The theorem is about the patched Rust (`crates/{lean_xmss,keccak256}/proofs/*/patches/pre`), not the committed Rust. Nothing in Lean relates the two. What does is tests, which `hax.sh test` runs on the patched source: the patch ships a test of each item it rewrites or adds against the code it replaced (`chain_ends` against the batched form; `from_bytes` against the source's), and its heading records the deliberate break of the rewrite each was seen to fail on. That is agreement on the inputs tried, not a proof. leanXMSS has two patches. The first gives every build the portable `chain_ends`. The second is for the signature's parser: `LeanXmssSignature::from_bytes`, whose closures pop every field off one `&mut &[u8]` cursor, which Aeneas does not translate, reads each field after the leaf index at its offset instead. `verify`, `wots_leaf` and `tree_fold` are extracted as written. The patches of `keccak256` (`path_fold` and `hash_from_state` by index among them) are that package's (`../keccak256/README.md`).
- **Models written by hand.** `take` is `split_first_chunk().unwrap()` and `value_lanes` reads each lane with `first_chunk().unwrap()`, and the hax Lean library has neither. Their models are in `CoreModelsExt/Slices.lean`: the first `N` elements (and the rest), `None` on a shorter slice. They are trusted as the library's own models are, and nothing tests them against Rust.
- **Which permutation.** As for leanSPHINCS: the extraction is of `keccak256`'s portable `permute`, on every host. The x86-64 body is proved to be the same computation at `u64`, with its loop over the round constants by index (`Keccak256Proofs.keccak_f_two_states_eq_keccak_f`); the AVX-512 one is not covered.
- **The toolchain and its models.** Charon, Aeneas (here a fork, pinned in `lakefile.toml`, for Lean v4.36.0), the hax Lean library's models of `core`, and `CoreModelsExt`.
- **hash-specs**, as a pivot only, inside `Keccak256Proofs`.

## What is not covered

- **The `verify` a `std` build runs.** With the `std` feature, `chain_ends` walks the chains in batches through `th_many` and `keccak256::hash_many`, whose body is per-host SIMD. The patch gives every build the `no_std` form, a `from_fn` of `chain` per chain. That the two agree is the claim of a test, not a theorem: the patch keeps the batched form for tests only, as `chain_ends_batched`, and `chain_ends_matches_the_batched_one` compares the two with every digit value on every chain and on a real signature's codeword (`hax.sh test` runs `cargo test -p lean_xmss` on the patched source).
- **Everything but verification and parsing**: key generation, signing (`wots_sign`, the randomizer grinding and its batched digests), the tree and its cache, and the encoders (`to_bytes`, serde). Nothing here says `to_bytes` writes what `from_bytes` reads, nor that it writes the bytes `toPublicKey` and `toSignature` give.
- **The caller of the parsers.** The theorems are about `from_bytes` on arrays of the right length. Whatever cuts those arrays out of a longer input is not covered.

## To do: EthLib's specification

The theorem's right-hand side is leanVM's own statement, `formal/Statement/LeanXmss.lean`. Upstream's [#918](https://github.com/leanEthereum/leanVM/pull/918) replaces that statement by [EthLib](https://github.com/ethereum/EthLib)'s. When the fork takes it, this theorem is to be restated against EthLib's verifier and the proofs repaired (`.claude/skills/sync-fork`). `../lean_sphincs/README.md` says how EthLib's specifications differ in shape: bytes for little-endian bit vectors, `Vector` for functions on `Fin`, a hash on bytes for a permutation with the sponge around it.

## What the proofs found

No disagreement between the Rust and the statement: the addresses, the digest's input and its framing, the digest's digits and their sum, the chains and their step addresses, the leaf, the path fold with its node indices, and the byte layout of a key and of a signature all match. What the work did turn up:

1. **The proof of `verify` needs one patch of this crate, and only to choose a form.** `verify` is `wots_leaf(..).is_some_and(..)`, `chain` is `(start..start + steps).fold(..)` with a closure, `chain_ends`, `value_lanes` and `digits` are `from_fn`s of closures, `codeword` goes through `bool::then`, `digest_input` is a `for` over an array of slices, and `tree_fold` passes a closure to `keccak256::path_fold`. All are proved as extracted. What the first patch changes is which `chain_ends` is extracted: the batched one is opaque.
2. **`debug_assert!` is extracted as a hard assertion**: in `chain` (`start + steps < CHAIN_LEN`) and at the end of the signature's parser. A release build has neither. The proof shows neither can fire.
3. **The codeword test and the digits read the digest differently, and agree.** `is_codeword` never reads a digit: it loads the digest's first 18 bytes into three little-endian `u64` lanes and adds, per lane, the ones at the even bit positions to twice those at the odd ones. That is the sum of the lanes' base-4 digits in little-endian order. The statement sums the digits `digestDigits` reads, each byte's most significant digit first, which is the same digits in another order within each byte (`digitSum_digestDigits`). The digits themselves, which pick the chain positions, are read by `digits` in the statement's order (`digit_of_byte`).
4. **`count_ones` has a body.** The hax library models `u64::count_ones` as a loop over a `Range<u32>`: 64 shifts and masks. Its `next` had no specification for `u32` (`range_next_spec_u32`, here), and `is_codeword` calls it twice on each lane. `LOW = u64::MAX / 3` is a checked division in the model, and is `0b0101…01`.
5. **The third lane is shifted, and nothing is lost.** `is_codeword` counts `c << 48`, which keeps the lane's low two bytes, the digest's last two, and drops the rest. `is_codeword` is specified for any three lanes: the digits of the first two and of the third's low two bytes. `value_lanes` fills the rest with zeros, which the proof does not need.
6. **The digest is truncated by its readers, not by a call.** `message_digest` returns all 32 bytes of Keccak-256 and `codeword` reads the first 18 (`value_lanes` copies them, `digits` indexes bytes below 18). The statement truncates first. The two are related through the number the first 18 bytes spell (`digestOf`).
7. **The digest's input is one copy loop.** `digest_input` writes `R`, `P`, the root, `FRAME`, the message and `BE32(e)` into 122 bytes one after the other, and the statement's `digestInput` is those bytes: `FRAME` is `keccak256::frame` of the 26-byte context, the statement's `[0, 26] ++ context`, and `u32::to_be_bytes` its `bigEndian 4`.
8. **Casts that could truncate do not.** `e as usize` needs `usize` of 32 bits or more; `i as u32` and `j as u32` in `chain_adrs` are a chain below 72 and a step below 3; `j as u32` in the node closure is exact because a node's index is at most its key's, a `u32`; `level as u32` is at most 32. Nothing depends on `usize` being 64 bits.
9. **The statement's totalizations are never reached.** `walkChain` gives `0` past the last step and `treeFold` reads a sibling `0` past the height. `verify` walks `3 - x_i` steps from `x_i ≤ 3` and folds exactly 32 levels, so neither default is part of what is proved equal.
10. **Constants are computations.** `CHAIN_LEN`, `V`, `LOW` and `FRAME` are extracted as `RustM` values (a shift, a division that could fail, a call with an assertion) and have to be proved to return before use.
11. **The parser and the statement agree on every byte.** The key is the root's 18 bytes then the public parameter's. The signature is the leaf index in bytes 0 to 3, little endian, the randomizer from byte 4, the 72 chain values from byte 22 and the 32 path nodes from byte 1318, each of 18 bytes, read little endian. Four bytes spell a number below `2^32`, so every leaf index a signature can carry is one of the tree's.
12. **`debug_assert!(rest.is_empty())` holds**, so the extraction's hard assertion never fires: after the leaf index, the cursor is moved once by the `18 + 72 * 18 + 32 * 18` bytes of the other fields, which is all `1894 - 4` that are left.
13. **A statement that matches on the verifier is a hazard.** As in leanSPHINCS's proofs: a goal whose type has a `match` on the statement's leaf, or a 32-level fold, makes elaboration try to evaluate Keccak. `Verify.lean` names the verdict (`verdict`) and keeps the leaf and the fold generalized.
