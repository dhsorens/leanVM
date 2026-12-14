# leanSPHINCS's `verify` and byte parsers, proved from their extraction

The Rust `verify` of `crates/lean_sphincs`, as hax extracts it, is leanSPHINCS verification as the statement defines it (`formal/Statement/LeanSphincs.lean`), the function the end statement's unforgeability is about:

```lean
theorem verify_eq_verifyWithKeccak (pk : lean_sphincs.scheme.LeanSphincsPublicKey)
    (m : Array Std.U8 36#usize) (sig : lean_sphincs.scheme.LeanSphincsSignature) :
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

The statement is on byte strings: a hash value is its 18 bytes, and its `PublicKey` and `Signature` are byte vectors, which `Sphincs.verifyBytes` cuts into fields. `verify` takes parsed structs. So a Rust key or signature stands for the bytes its fields lay out (`toPublicKey`, `toSignature`, below), and raw bytes stand for themselves (`publicKeyOfBytes`, `signatureOfBytes`: the same bytes, Rust's `u8`s read as `UInt8`s). The crate's parsers of a public key and of a signature, as extracted, return structs that stand for the bytes they were given, so the extracted verifier on raw bytes is the statement's verification of those bytes (`LeanSphincsProofs/Bytes.lean`):

```lean
theorem publicKey_from_bytes (b : Array Std.U8 36#usize) :
    ∃ pk, lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes b = ok pk ∧
      toPublicKey pk = publicKeyOfBytes b

theorem signature_from_bytes (b : Array Std.U8 5646#usize) :
    ∃ sig, lean_sphincs.scheme.LeanSphincsSignature.from_bytes b = ok sig ∧
      toSignature sig = signatureOfBytes b

theorem verify_bytes_eq_verifyWithKeccak (pk : Array Std.U8 36#usize) (m : Array Std.U8 36#usize)
    (sig : Array Std.U8 5646#usize) :
    (do let pk' ← lean_sphincs.scheme.LeanSphincsPublicKey.from_bytes pk
        let sig' ← lean_sphincs.scheme.LeanSphincsSignature.from_bytes sig
        lean_sphincs.scheme.verify pk' m sig') =
      ok (Sphincs.verifyWithKeccak (publicKeyOfBytes pk) (toMessage m) (signatureOfBytes sig))
```

No hypothesis: the parsers return on every input of their length. The signature's parser ends with a `debug_assert_eq!`, a hard assertion in the extraction, which is shown to hold.

## Layout

| file | what it proves |
| --- | --- |
| `Defs.lean` | how a Rust key and signature, and raw bytes, stand for the statement's |
| `Common.lean` | the statement's big-endian `toNat` and `bigEndian 4` against `u32::to_be_bytes`, `from_be_bytes` and a number's bits; the layers' heights; a range of an array; `chunks` of values laid end to end |
| `Hash.lean` | `keccak256::th` and `th_digests` as the statement's `tweakableHash` on bytes, a one-time key's address |
| `Digest.lean` | `digest_input`, `message_digest`, `digest_fields`, `index_and_leaves` as the statement's `messageDigest` |
| `Wots.lean` | `OtsKey::of_index` as `position`; `chain_step`, `chain`; `encoding_input`, `encoding`, `digits`, `codeword`, `chain_ends`, `wots_pk`; `wots_leaf` as `wotsPublicKeyFromSignature` |
| `Trees.lean` | `keccak256::path_fold` as the statement's `climb` on bytes; `tree_fold` with `treeNode`; `fors_adrs`, `fors_leaf`, `fors_node`, `fors_pk`; `fors_recover` as `forsPublicKeyFromSignature` |
| `Verify.lean` | `path_range`, `LeanSphincsSignature::path`, one turn of the loop as `verifyLayer`, the loop, `verify` as the statement's verdict on the Rust fields |
| `Fields.lean` | `verifyBytes` cuts those fields out of the bytes the Rust key and signature stand for |
| `Theorem.lean` | the composition, with the hasher proved |
| `Bytes.lean` | `at`, `layer_offset`, `path_layer`, both `from_bytes`; `verify` on bytes |

The hasher and the one-shot `keccak256::hash`, the permutation under them, the tweakable hash `keccak256::th` with its address `adrs` and the framing `frame`, the Merkle fold's loop and the Rust library models both schemes' proofs step through are in `../keccak256` (`Keccak256Proofs`), which this package and `../lean_xmss` require. The lemmas here are stated over any permutation `π` the hasher computes Keccak-256 over (`HasherSpec π`), with the statement's algorithms run in `Id`; `Theorem.lean` gives them the one proved, `hasherSpec_of_sponge spongeSpec`.

## How Rust values are read

`toPublicKey`, `toMessage` and `toSignature` are definitions to be read, not proved (`Defs.lean`; `toMessage` is in `Keccak256Proofs.Defs`). A `[u8; N]` is its `N` bytes, in order.

- A message `[u8; 36]` is the statement's `Message` of those bytes.
- The public key is the 36 bytes `pk_seed || root` (`publicKeyBytes`).
- The signature is the 5646 bytes `signatureBytes` gives: the randomizer; the 16 FORS openings, each its secret then its 10 path nodes (`forsOpeningBytes`); then the three layers from the bottom, each its counter in 4 bytes big endian, its 36 chain values, and its own path nodes (`layerBytes`).

The Rust keeps the path nodes of the three layers in one array, `paths`, layer `l`'s after those of the layers below (`path_range`), and `layerPathNodes` reads them there: 5, 5 and 18 nodes.

That is the layout the crate's `to_bytes` writes, which nothing here proves: the encoders (`to_bytes`, serde) are not extracted, and nothing here says `to_bytes` writes what `from_bytes` reads. What is proved is that these are the bytes the statement cuts the Rust fields out of (`verifyBytes_eq_verdict`, `Fields.lean`), and that `from_bytes` returns a struct that stands for the bytes it was given. The maps are total.

## What it rests on

`#print axioms` of `verify_eq_verifyWithKeccak` and of each theorem on bytes gives `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no `bv_decide`, no option set, and no hypothesis.

- **The patches.** The theorem is about the patched Rust (`crates/{lean_sphincs,keccak256}/proofs/*/patches/pre`), not the committed Rust. Nothing in Lean relates the two. What does is tests, which `hax.sh test` runs on the patched source: each patch ships a test of every item it rewrites or adds against the code it replaced, copied into the test, and its heading records the deliberate break of the rewrite each test was seen to fail on. That is agreement on the inputs tried, not a proof. On `verify`'s path leanSPHINCS has one patch, `01-sums-by-index`: the sums of `path_range`, `OtsKey::of_index` and `codeword` are loops by index, the hax Lean library having no `Iterator::sum`. `verify` itself, `wots_leaf`, `tree_fold` and `fors_recover` are extracted as written, with `keccak256::path_fold`'s loop by index (`keccak256`'s first patch). `02-read-a-signature-by-offsets` is for the signature's parser: `LeanSphincsSignature::from_bytes`, whose closures take every field off a cursor one of them moves and write the path nodes into an array outside them, which Aeneas does not translate, reads each field at its offset instead, through `at`, `layer_offset` and `path_layer`, which the patch adds. The public key's parser is extracted as written. `03-the-top-path-by-index` touches signing alone.
- **Which permutation.** `keccak256` has one `permute` for x86-64 and one for every other architecture, and on a CPU with AVX-512 a third, in AVX-512 intrinsics, for a single state. The extraction is of the second, on every host. The first is extracted beside it, with its loop over the round constants by index, and proved to be the same computation at `u64` (`Keccak256Proofs.keccak_f_two_states_eq_keccak_f`); the AVX-512 one is not covered.
- **The toolchain and its models.** Charon, Aeneas (here a fork, pinned in `lakefile.toml`, for Lean v4.36.0), the hax Lean library's models of `core`, and `CoreModelsExt`.
- **The caller of the parsers.** The theorems on bytes are about `from_bytes` on arrays of the right length. Whatever cuts those arrays out of a longer input is not covered.
- **hash-specs**, as a pivot only: the Rust permutation and the statement's are each proved equal to its Keccak-f on lanes, so its definitions do not enter what the theorem says.

## To do: EthLib's specification

The theorem's right-hand side is leanVM's own statement, `formal/Statement/LeanSphincs.lean`. Upstream's [#945](https://github.com/leanEthereum/leanVM/pull/945) replaces it by [EthLib](https://github.com/ethereum/EthLib)'s, as [#918](https://github.com/leanEthereum/leanVM/pull/918) does for leanXMSS and [#944](https://github.com/leanEthereum/leanVM/pull/944) for Keccak. Once the statement here is EthLib's, this theorem is about EthLib's verifier, and the proofs are to be repaired against it (`.claude/skills/sync-fork`).

EthLib has the specification already: `EthLib.Cryptography.Sphincs.Verify.verifyWith`, over a hash on bytes. Read side by side with the statement, it is the same scheme: the parameters, the address layout, the message digest, the chain, tree and FORS conventions, and the sizes agree. What differs is how values are written (bytes for little-endian bit vectors, `Vector` for functions on `Fin`, a hash on bytes for a permutation with the sponge around it) and which Keccak-f definition is underneath. Until upstream moves, stating this theorem against EthLib directly would take a bridge between the two specifications, which is the work upstream's follow-up will do. Lean, Mathlib and hash-specs are at the versions EthLib uses; that it builds beside Aeneas and hax in this package is untested.

## What the proofs found

No disagreement between the Rust and the statement: byte and bit orders, the address layout, the digest's fields, the encoding's input, the digits and their sum, the chains, the folds, the FORS node indices and the layers' offsets all match. What the work did turn up is about the approach:

1. **`debug_assert!` is extracted as a hard assertion.** `chain` panics in the model when `start + steps >= CHAIN_LEN`, and `fors_adrs` when the key is not of the bottom layer, the height is past a FORS tree's, or the node's index does not fit its height; a release build has no such check. The proofs show none can fire from `verify`: a digit is below 16, the FORS key is `OtsKey::of_index(0, idx)`, and a FORS leaf index is 10 bits of the digest. A function proved total in the model can be stricter than the binary, and one that is not total in the model may still run in release.
2. **A FORS node's index is an OR in the Rust and a sum in the statement.** `fors_adrs` writes `(c << (a - z)) | i`, the statement `c 2^(a - z) + i`; the two agree because `i < 2^(a - z)`, which the Rust asserts and the proof derives from the leaf index being below `2^a`.
3. **The digits are nibbles of the hash, the most significant first.** `digits` reads digit `i` as `encoding[i / 2] >> (4 - 4 (i % 2)) & 15`; the statement divides the hash's big-endian number by `2^(256 - 4 (i + 1))`. They agree on all 36 digits, which the first 18 bytes of the hash hold.
4. **One array of path nodes, three paths.** The parser fills node `n` of `paths` from the bytes of the layer `path_layer(n)` gives, and `verify` reads layer `l`'s path at `path_range(l)`; the statement cuts each layer's path out of that layer's bytes. The two agree because the ranges follow one another from 0 and each is as long as its layer is high.
5. **The parser's assertion holds.** The patched parser asserts `layer_offset(LAYERS) == SIG_SIZE`, the offset after the last layer, which is the signature's length.
6. **A library model differs in shape from the Rust.** `u64::rotate_left` is modelled as `(x << m) ^ (x >> (64 - m))`, an XOR where the definition has an OR, with `m = 0` a case of its own; the two agree because the halves share no bit.
7. **Library models are heavier than the Rust.** `array::repeat` builds a sequence and removes its head `N` times, `copy_from_slice` is a `mapM` of `clone`, `as_flattened` fails past `usize::MAX` bytes, constants are computations that have to be proved to return. Each had to be given an equation before use (`Keccak256Proofs`); none was found wrong.
8. **Reduction is a hazard.** A hypothesis whose type is a `match` on the statement's verifier makes Lean's linters and `omega` try to evaluate Keccak. The proofs keep such terms generalized. Rewriting under a `usize` literal's bound proof silently does nothing in places, hence the `erw`s.
9. **Width.** Nothing depends on `usize` being 64 bits; the proofs use `2^32 <= usize::MAX + 1` at most.
