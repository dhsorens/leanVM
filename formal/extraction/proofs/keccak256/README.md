# `keccak256::Hasher`, proved from its extraction, and what the scheme proofs share

The proofs about `crates/lean_sphincs` (`../lean_sphincs`) and `crates/lean_xmss` (`../lean_xmss`) both end at the same hasher, `keccak256::Hasher`, and step through the same Rust library models. This package holds that common part, so that each is proved once:

```lean
theorem spongeSpec : SpongeSpec keccakF1600
def hasherSpec_of_sponge {π : KeccakState → KeccakState} (S : SpongeSpec π) : HasherSpec π
theorem keccak256_eq_reference (data : List UInt8) :
    Hash.bytesToBitsLSB (digestBytes (LeanVM.Protocol.KeccakHash.keccak256 data)) =
      Hash.Keccak.Reference.keccak256 (Hash.bytesToBitsLSB data)
```

`spongeSpec` says that `keccak256::absorb` and `keccak256::digest_of`, as extracted, are Keccak's sponge step and digest over the statement's Keccak-f[1600] (`formal/Statement/Keccak.lean`), the permutation `keccak_f` included. `hasherSpec_of_sponge` turns it into what the scheme proofs ask of the hasher (`HasherSpec`, `Defs.lean`): `new`, `update` and `finalize` compute Keccak-256 of the bytes absorbed. `keccak256_eq_reference` checks the statement's own Keccak-256 against another specification: it is the FIPS 202 sponge KECCAK[512] with Keccak's original padding, as [hash-specs](https://github.com/Verified-zkEVM/hash-specs) defines it on bits.

```sh
formal/extraction/hax.sh extract                       # the extraction is generated, not committed
(cd formal/extraction/proofs/keccak256 && lake build)
```

`hax.sh check` builds it with the scheme packages, scans it for escapes and compares the axioms of the three results, and of the theorems of `PathFold.lean` and `TwoStates.lean`, with the `axioms` file: `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| file | what it holds |
| --- | --- |
| `Defs.lean` | Rust's bytes as the statement's (`bytes`, `toDigest`, `toMessage`), and `HasherSpec` |
| `Common.lean` | the library models the extractions call, as equations; bytes read as numbers; the `bv_bits` macro |
| `Library.lean` | more library models: slices of arrays and writing them back, `fill`, `clone`, loops over a range, folds, `from_fn` |
| `Bytes.lean` | `truncate`, digests as numbers, `==` on byte arrays, and that `toDigest` and `toMessage` are injective |
| `Path.lean` | `keccak256::path_root` with any node function is the statement's `foldPath` |
| `PathFold.lean` | `keccak256::path_fold` with a visitor whose calls return is `keccak256::path_root`, and so is the root of `keccak256::path_fold_mut`; `NoVisit`, a model of the closure `\|_\| {}` |
| `Hasher.lean` | `keccak256::Hasher` computes Keccak-256, given `absorb` and `digest_of` (`SpongeSpec`) |
| `Sponge.lean` | `absorb` and `digest_of`, given what `keccak_f` computes |
| `Permutation.lean` | `keccak_f`, the 24 rounds on `u64` lanes, is hash-specs' Keccak-f[1600] on lanes |
| `TwoStates.lean` | `keccak_f_two_states`, x86-64's form of the 24 rounds, is Keccak-f[1600] on lanes too, and so is `keccak_f` |
| `KeccakSpec.lean` | the statement's Keccak-f[1600] and Keccak-256 are hash-specs', and so FIPS 202's |
| `Keccak.lean` | the three composed: `spongeSpec` |

Everything is in the namespace `Keccak256Proofs`, which the scheme packages open.

## What it rests on

As the scheme packages' READMEs say of their theorems: the patches of `crates/keccak256/proofs/keccak256/patches/pre` (the theorem is about the patched Rust), the choice of `permute` (the portable one, on every host; x86-64's two-state one is proved to be the same computation at `u64`, below, and the AVX-512 one is not covered), the toolchain and its models of `core`, and hash-specs as a pivot only.

What links the patched Rust to the committed Rust is tests, not Lean. Each of the six patches ships a test of what it rewrites or adds against the code it replaced, copied into the test (`path_fold`, `absorb`, `digest_of`, `theta` and `permute` against their iterator forms, `path_root` against `path_fold` with a counting visitor, `path_fold_mut` against `path_fold` given its visitor by `&mut`, `permute_two_states` by index against the source's by `as_chunks`), and its heading records the deliberate break of the rewrite that test was seen to fail on. For the choice of `permute`, x86-64's two-state form stays in the patched source, and `the_permutation_matches_the_source_on_every_backend` compares the in-place form with it, on `u64` and on the vector lane types of the CPU it runs on. That is agreement on the states tried. The AVX-512 single-state permutation (`single_avx512`) is compared with nothing here.

One patch's claim is also a theorem. Patch 02 adds `path_root`, `path_fold` without its visitor, on the claim that a fold whose visitor does nothing computes what the fold with no visitor does. `path_fold` is extracted with its body, generic in the visitor, and `PathFold.lean` proves it:

```lean
def VisitorReturns (inst : core.ops.function.FnMut T A Unit) (inv : T → Prop) : Prop :=
  ∀ (s : T) (a : A), inv s → ∃ s', inst.call_mut s a = ok ((), s') ∧ inv s'

theorem path_fold_eq_path_root_of_inv (vinst : core.ops.function.FnMut T1 (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize) (Array Std.U8 N))
    (inv : T1 → Prop) (hv : VisitorReturns vinst inv) (leaf : Array Std.U8 N) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (visit : T1) (node : T2) (hinv : inv visit) :
    keccak256.path_fold vinst ninst leaf e path visit node = keccak256.path_root ninst leaf e path node
```

The equation is between computations, so the two return the same root or fail the same way, for any `node`, index, path and leaf. The visitor may change its state; all that is asked is that its calls return. `path_fold` returns the root alone, so the theorem says nothing of the visitor's last state. `path_fold_eq_path_root` is the case with no invariant, and `path_fold_noVisit` the case of `NoVisit`.

What remains assumed is that the closure `|_| {}` the source's `verify`s pass is such a visitor. The extraction does not contain it: Aeneas gives it a mistyped `call_mut`, which is why the patch exists. `NoVisit` is a model of it written by hand (no state, `call_mut` returns `()` and the state), and nothing checks it against Rust.

Patch 05 adds `path_fold_mut`, `path_fold` with its visitor taken by `&mut`, so that leanSPHINCS's `fors_recover`, which folds every tree under one visitor, has a body in the extraction. It returns the root and the visitor's last state, which depends on the visitor, so its theorem is about what follows it:

```lean
theorem path_fold_mut_bind_eq_of_inv (vinst : core.ops.function.FnMut V (Array (Array Std.U8 N) 2#usize) Unit)
    (ninst : core.ops.function.Fn T2 (Std.Usize × Std.Usize × Array (Array Std.U8 N) 2#usize) (Array Std.U8 N))
    (inv : V → Prop) (hv : VisitorReturns vinst inv) (leaf : Array Std.U8 N) (e : Std.Usize)
    (path : Slice (Array Std.U8 N)) (visit : V) (node : T2) (hinv : inv visit)
    (k₁ : Array Std.U8 N × V → RustM δ) (k₂ : Array Std.U8 N → RustM δ)
    (hk : ∀ (r : Array Std.U8 N) (v' : V), inv v' → k₁ (r, v') = k₂ r) :
    Std.bind (keccak256.path_fold_mut vinst ninst leaf e path visit node) k₁ =
      Std.bind (keccak256.path_root ninst leaf e path node) k₂
```

`path_fold_mut_root_eq_path_root_of_inv` is the case that drops the state, and `path_fold_mut_noVisit` the case of `NoVisit`. Nothing in Lean relates `path_fold_mut` to `path_fold` on `&mut visit`, which is not translated: that is the patch's test.

The choice of `permute` is a theorem too, at `u64`. Patch 06 makes x86-64's form, `lanes::permute_two_states`, ordinary code with its loop over the round constants by index, and adds `keccak_f_two_states`, which is what `keccak_f` is in an x86-64 build without AVX-512. `TwoStates.lean` proves:

```lean
theorem keccak_f_two_states_spec (a : Array Std.U64 25#usize) :
    ∃ a', keccak256.keccak_f_two_states a = ok a' ∧ lanesOf a' = Hash.Keccak.Fast.keccakF (lanesOf a)

theorem keccak_f_two_states_eq_keccak_f (a : Array Std.U64 25#usize) :
    keccak256.keccak_f_two_states a = keccak256.keccak_f a
```

A round into the other state is the round in place, because a whole round writes all 25 lanes and reads the state it is given only to build its rows (`roundInto_eq`). What stays a test is the loop header (`the_two_state_permutation_matches_the_source_on_every_backend`), and everything about the vector lane types, `permute_first_row` and the AVX-512 single-state permutation, none of which is extracted.
