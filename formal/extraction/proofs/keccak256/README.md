# `keccak256::Hasher`, proved from its extraction, and what the scheme proofs share

The proofs about `crates/lean_sphincs` (`../lean_sphincs`) and `crates/lean_xmss` (`../lean_xmss`) both end at the same hasher, `keccak256::Hasher`, and step through the same Rust library models. This package holds that common part, so that each is proved once:

```lean
theorem spongeSpec : SpongeSpec keccakF1600
def hasherSpec_of_sponge {π : KeccakState → KeccakState} (S : SpongeSpec π) : HasherSpec π
theorem keccak256_eq_reference (data : List UInt8) :
    Hash.bytesToBitsLSB (digestBytes (LeanVM.Protocol.KeccakHash.keccak256 data)) =
      Hash.Keccak.Reference.keccak256 (Hash.bytesToBitsLSB data)
```

`spongeSpec` says that `keccak256::absorb` and `keccak256::digest_of`, as extracted, are Keccak's sponge step and digest over the statement's Keccak-f[1600] (`formal/Statement/Keccak.lean`), the permutation `keccak_f` included. `hasherSpec_of_sponge` turns it into what the scheme proofs ask of the hasher (`HasherSpec`, `Defs.lean`): `new`, `update` and `finalize` compute Keccak-256 of the bytes absorbed, and the one-shot `keccak256::hash` computes Keccak-256 of its argument (the field `hash`, from `Hasher.hash_eq`). `keccak256_eq_reference` checks the statement's own Keccak-256 against another specification: it is the FIPS 202 sponge KECCAK[512] with Keccak's original padding, as [hash-specs](https://github.com/Verified-zkEVM/hash-specs) defines it on bits.

```sh
formal/extraction/hax.sh extract                       # the extraction is generated, not committed
(cd formal/extraction/proofs/keccak256 && lake build)
```

`hax.sh check` builds it with the scheme packages, scans it for escapes and compares the axioms of these results, of the theorems of `TwoStates.lean` and `Th.lean`, and of `path_fold_spec`, with the `axioms` file: `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| file | what it holds |
| --- | --- |
| `Defs.lean` | Rust's bytes as the statement's (`bytes`, `toDigest`, `toMessage`), and `HasherSpec` |
| `Common.lean` | the library models the extractions call, as equations; bytes read as numbers; the `bv_bits` macro |
| `Library.lean` | more library models: slices of arrays and writing them back, `fill`, `clone`, loops over a range, folds, `from_fn` |
| `Bytes.lean` | `truncate`, digests as numbers, `==` on byte arrays, and that `toDigest` and `toMessage` are injective |
| `Bind.lean` | a computation's first step replaced by the value it returns (`bind_of_eq`) |
| `Path.lean` | `keccak256::path_fold` with any node function is the statement's `foldPath` (`path_fold_spec`) |
| `Th.lean` | the tweakable hash `th` and `th_digests` (`th_spec`, `th_digests_spec`), the address `adrs` as the statement's `address` (`adrs_spec`), the framing `frame` of a context (`frame_spec`) |
| `Hasher.lean` | `keccak256::Hasher` and the one-shot `keccak256::hash` compute Keccak-256, given `absorb` and `digest_of` (`SpongeSpec`) |
| `Sponge.lean` | `absorb` and `digest_of`, given what `keccak_f` computes |
| `Permutation.lean` | `keccak_f`, the 24 rounds on `u64` lanes, is hash-specs' Keccak-f[1600] on lanes |
| `TwoStates.lean` | `keccak_f_two_states`, x86-64's form of the 24 rounds, is Keccak-f[1600] on lanes too, and so is `keccak_f` |
| `KeccakSpec.lean` | the statement's Keccak-f[1600] and Keccak-256 are hash-specs', and so FIPS 202's |
| `Keccak.lean` | the three composed: `spongeSpec` |

Everything is in the namespace `Keccak256Proofs`, which the scheme packages open.

## What it rests on

As the scheme packages' READMEs say of their theorems: the patches of `crates/keccak256/proofs/keccak256/patches/pre` (the theorem is about the patched Rust), the choice of `permute` (the portable one, on every host; x86-64's two-state one is proved to be the same computation at `u64`, below, and the AVX-512 one is not covered), the toolchain and its models of `core`, and hash-specs as a pivot only.

What links the patched Rust to the committed Rust is tests, not Lean. Each patch ships a test of what it rewrites or adds against the code it replaced, copied into the test (`path_fold`, `absorb`, `digest_of`, `theta`, `permute` and `hash_from_state` against their iterator forms, `permute_two_states` by index against the source's by `as_chunks`), and its heading records the deliberate break of the rewrite that test was seen to fail on. For the choice of `permute`, x86-64's two-state form stays in the patched source, and `the_permutation_matches_the_source_on_every_backend` compares the in-place form with it, on `u64` and on the vector lane types of the CPU it runs on. That is agreement on the states tried. The AVX-512 single-state permutation (`single_avx512`) is compared with nothing here.

The Merkle fold is the source's own. `path_fold` takes a leaf, an index, a path and a node function, and `Path.lean` proves it is the statement's `foldPath` for any node function whose calls return what a function of the statement returns:

```lean
theorem path_fold_spec (inst : core.ops.function.Fn T1 (Std.Usize × Std.Usize × Array (Array Std.U8 18#usize) 2#usize)
      (Array Std.U8 18#usize)) (nd : T1) (nodeS : ℕ → ℕ → HashInput → Digest)
    (leaf : Array Std.U8 18#usize) (e : Std.Usize) (path : Slice (Array Std.U8 18#usize))
    (hcall : ∀ (z j : Std.Usize) (ch : Array (Array Std.U8 18#usize) 2#usize), 1 ≤ z.val →
      z.val ≤ path.length → j.val ≤ e.val → ∃ r, inst.call nd (z, j, ch) = ok r ∧
        toDigest r = nodeS (z.val - 1) j.val (bytes ((ch.val.map Array.val).flatten)))
    (hlen : path.length ≤ 32) :
    ∃ r, keccak256.path_fold inst leaf e path nd = ok r ∧
      toDigest r = foldId nodeS e.val (fun z => toDigest path.val[z]!) path.length (toDigest leaf)
```

What both schemes hash through is in `Th.lean`. `th_spec` and `th_digests_spec` say that `th` is the truncated Keccak-256 of `P ‖ A ‖ x`, from `HasherSpec`. `adrs_spec` and `frame_spec` need no hasher:

```lean
theorem adrs_spec (layer : Std.Usize) (tree : Std.U64) (typ : Std.U8) (keypair word2 word3 : Std.U32) :
    ∃ a, keccak256.adrs layer tree typ keypair word2 word3 = ok a ∧
      bytes a.val = address layer.val tree.val typ.val keypair.val word2.val word3.val

theorem frame_spec (F : Std.Usize) (context : Slice Std.U8) (hF : F.val = context.length + 2)
    (hc : context.length < 256) :
    ∃ a, keccak256.frame F context = ok a ∧
      bytes a.val = [0, UInt8.ofNat context.length] ++ bytes context.val
```

`adrs` returns on every argument, and its layer is cut to its low byte, as the statement's `bigEndian 1` cuts it. `frame` is stated where its two assertions hold: an array two bytes longer than a context of fewer than 256 bytes.

The choice of `permute` is a theorem, at `u64`. Patch 06 makes x86-64's form, `lanes::permute_two_states`, ordinary code with its loop over the round constants by index, and adds `keccak_f_two_states`, which is what `keccak_f` is in an x86-64 build without AVX-512. `TwoStates.lean` proves:

```lean
theorem keccak_f_two_states_spec (a : Array Std.U64 25#usize) :
    ∃ a', keccak256.keccak_f_two_states a = ok a' ∧ lanesOf a' = Hash.Keccak.Fast.keccakF (lanesOf a)

theorem keccak_f_two_states_eq_keccak_f (a : Array Std.U64 25#usize) :
    keccak256.keccak_f_two_states a = keccak256.keccak_f a
```

A round into the other state is the round in place, because a whole round writes all 25 lanes and reads the state it is given only to build its rows (`roundInto_eq`). What stays a test is the loop header (`the_two_state_permutation_matches_the_source_on_every_backend`), and everything about the vector lane types, `permute_first_row` and the AVX-512 single-state permutation, none of which is extracted.
