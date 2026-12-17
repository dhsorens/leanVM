# The WHIR prover's path: what is opaque, and the cheapest fix

The aim is a theorem that the extracted stable WHIR prover returns what the honest prover of `formal/Statement/Prover/Whir.lean` computes (with `Ntt.lean` and `Mle.lean`). The path is the stacked opening's entry points, `stable_pcs::commit` and `stable_pcs::open` (`stack_open.rs`), and everything they reach in `stable_pcs`, `stable_primitives`, `fiat_shamir_prover` and `stable_parallel`. This note lists every item on that path that is opaque or excluded, with what stops it and the cheapest fix. The authoritative lists are the four `hax.toml` files; `report.sh` prints the counts.

Effort: **S** is under half a day, **M** one or two days, **L** several days. A fix is one of: a model in `CoreModelsExt`, a rule in `mechanical.py`, a patch in `patches/pre`, the sequential model of the pool, or none while an Aeneas limitation stands.

## The gaps, by how much of the path each holds

Five constructs account for almost every entry. They are ordered by the number of items each one frees.

1. **A closure that takes a `&mut` argument.** Aeneas translates `|i, out: &mut [T]| ..` to a function that returns `out` written back. The hax Lean library's `Fn`, `FnMut` and `FnOnce` fix the output type, so the instance Aeneas generates is rejected (`Type mismatch`, `CoreOpsFunctionFn..Mut..Tuple.call`). Every `parallel::chunks_mut` call is one, and so is each encode's `done(rows, out)`. No model fixes it: the rejected instance is generated code. The fix is a patch at the call site, the closure's body inlined into an indexed loop over the chunks. The same rewrite recurs in `stable_keccak_gkr` and `stable_lean_vm_core`, so once two or three are written by hand it is a candidate for a `mechanical.py` rule on `parallel::chunks_mut(&mut x, n, |i, c| { .. })`.
2. **Mutable iterators.** The hax Lean library has no `Iterator for IterMut` (its write-back does not fit `next`), and no `chunks_exact_mut`, `chunks_mut` or `as_chunks_mut`. Aeneas also rejects a `Vec<&mut [F64]>` (nested mutable borrows), which the NTT's multi-layer passes build. The fix is a patch to indexed loops; for the NTT it is a rewrite of the layer schedule, not of single loops.
3. **Iterator chains with closures.** `map`, `chain`, `flat_map`, `position`, `find`, `from_fn`, `sum`, `product` and `collect` over closures that capture: Aeneas reports an internal error or `unreachable`, or Lean has no model (`Iterator::sum`, `flat_map`). `filter`, `find`, `copied`, `cloned` and `unzip` are excluded outright. The fix is a patch to a loop, as the verifier's patches do.
4. **The pool.** `parallel`'s entry points are axioms. A call whose closure takes no `&mut` argument translates today (`dot_par`, `collect_chunks`, `eq_table`, `mle_eval_par` have bodies over the `map_collect` and `map_reduce` axioms), so what is missing is their meaning. The cheapest sound form is a patch in `stable_parallel`'s scenario that gives `map_collect`, `map_reduce`, `filled` and `chunks_mut` their sequential bodies (a loop over `0..n_tasks`, the fold of `map` under `reduce`), which is the contract each documents. `num_threads` stays an axiom: it shapes the task split and must not reach a result, which the proof then has to show for `Terms::project` and `AdditiveNttF64::transform`.
5. **A function item used as a closure, and a `return` inside a loop.** `zip_rows(.., forward, forward)`, `map_or(0, Vec::len)`, `.map(F192x8::splat)`: Aeneas has no arrow types and no `Fn` instance for a function of another crate. `whir::open` returns from inside its level loop, which Aeneas does not translate. Each is a small patch.

## `stable_pcs`

`with a body` means the item is translated and Lean accepts it. Reported is what Aeneas or Lean says with the entry taken off the scenario.

### `stack_open.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `commit` | with a body | | | |
| `open` | Aeneas: could not match the contexts | `[point_claims, &[ood]].concat()`, `iter().all(..)`, `array::from_fn(\|_\| ps.sample())` (a closure capturing `&mut`), the `zip..map..collect` that builds `rings`, `unwrap_or_else(\|e\| panic!(..))` | patch: loops by index, the sixteen samples in a loop | M |
| `RingSwitchOpen::qkeccak_vars` | Aeneas: unimplemented | `map_or(0, Vec::len)`, a function item as a closure | patch: a `match` on `first()` | S |

### `stack_open/basis.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `in_lanes`, `dot_block`, `point_factors`, `Ring::fold`, `Terms::n_blocks`, `Terms::n_terms`, `Projection::new` | with a body | `Ring::fold` is over the `cast_slice` axiom | | |
| `table` | Aeneas: internal error | `out.iter().map(..).chain(out.iter().map(..)).collect()` in a loop that reassigns `out` | patch: push the two halves in two loops | S |
| `initial_basis` | Aeneas: internal error | `map_collect` with `position` and `rposition`, `iter_mut().find(..)`, `chunks_exact_mut().enumerate()`, triple `zip`s over `iter_mut` | patch: by index throughout | M |
| `Terms::project` | Aeneas: joining region abstractions containing shared loans | the `map_collect` task holds a `Projection<'a>` that borrows the blocks across its loop; then `iter_mut().zip(part).for_each` | patch: `Projection` taking the block by index, not by reference, then loops by index | M |
| `Projection::feed` | Aeneas: could not match the contexts | `get_or_insert_with(\|\| ..)`, `Option<&'a [F64; BLOCK]>` kept in the struct and compared | patch with `project`: an `Option<usize>` of the last block, `match` in place of `get_or_insert_with` | M (with `project`) |
| `Projection::end_run` | Aeneas: unimplemented | `iter_mut().zip(&mut ..).zip(&mut ..)`, `Option::take` through the iterator | patch: by index | S |
| `Projection::finish` | Aeneas: could not match the contexts | `chunks_exact(..).zip(..)`, `sigma.map(..)`, `as_flattened().try_into()`, `iter_mut().zip(transpose_s_hat(..))` | patch: by index | S |
| `Terms::lift` | Aeneas: can't end abstraction | the `chunks_mut` task (gap 1) around `filter..map..sum`, `as_chunks_mut`, `F192x8::store` | patch: by index; `store` needs its own patch in primitives | M |

### `ring_switch.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `coordinate_weights`, `apply_map` | with a body | | | |
| `set_bits` (excluded) | Lean: unknown `FlatMap` | returns an `impl Iterator` built from `flat_map` and `from_fn` over a closure that mutates its capture | patch: none needed once its two callers loop over the 192 bit positions | |
| `transpose_s_hat` | Aeneas: internal error | iterates `set_bits` | patch: `for w in 0..192 { if elem.bit(w) .. }` | S |
| `RingWeight::apply` | Aeneas: internal error | `set_bits(value).map(..).sum()` | patch: the same loop, summing `phi[w]` | S |

### `whir.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `pairs8`, `fold_pairs`, `dot_par`, `ProverData::{row, block_len, root, open}`, `fold_rounds`, `Dense::fold`, `sample_queries` | with a body | over the pool's axioms and `merkle::open`'s | | |
| `commit`, `commit_ext` | Lean: type mismatch | the `done` closure `\|rows, out\| hasher.hash(rows, out)` (gap 1); `1 << INITIAL_FOLDING_FACTOR` is also emitted as a `wrapping_shl` by a `usize` where Lean wants a `u32` | patch: the encodes return the codeword and the leaves are hashed after, in a loop; the shift by a literal | M (with the NTT) |
| `Dense::message` | Aeneas: joining region abstractions containing shared loans | the `map_reduce` task loops with `step_by(8)` over `self.f` and `self.w`, then `acc.map(Acc8::sum)` | patch: a `while` loop by index, the two sums named | S |
| `open` | Aeneas: unreachable | `return` inside the level loop; the `chunks_mut` task on `w` (gap 1); `oracle = next` moved across iterations | patch: the last level after the loop, the weight update by index | M |

### `whir_lanes.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `row`, `LaneRounds::new`, `LaneRounds::message` | with a body | `new` is over the `project` axiom | | |
| `LaneRounds::fold` | Aeneas: unreachable | `(0..n).map(\|i\| ..).collect()` whose closure defines and calls another closure | patch: a loop that pushes | S |
| `LaneRounds::finish` | Lean: unknown `stable_primitives.P.Insts.CoreOpsFunctionFnMut..` | `.map(F192x8::splat)`, a function item of another crate as a closure; then `chunks_exact(len).zip(&weights)` folded inside a pool task | patch: `\|w\| F192x8::splat(w)` in a loop, the fold by index | S |

### `whir_induce.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `novel_basis_at` | with a body | | | |
| `tensor` | Lean: type mismatch | `iter_mut().for_each(\|v\| *v *= x)` (gap 1), and `Vec::extend_from_within`, which has no model | patch: by index, pushing `t[j] * x` | S |
| `induce_basis` | Aeneas: joining region abstractions containing shared loans | the `chunks_mut` task (gap 1), `iter_mut().zip(as_chunks)`, `chunks_mut(8).zip(acc)` | patch: by index | M |

### `ntt.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `twiddle`, `copy_cyclic`, `transform_in_cache` | with a body | `twiddle` by a patch; `transform_in_cache` is over the `butterfly` axiom | | |
| `forward`, `inverse` | Aeneas: name clash | generic over `T: Add + Mul`, instantiated at `F64` and `F64x8`: both instances get one Lean name | Aeneas limitation; patch: two monomorphic copies | S |
| `zip_rows`, `butterfly` | Lean: unknown `IterMut` instance; Aeneas: arrow types are not supported | `as_chunks_mut`, `iter_mut().zip(..)`, and `forward` passed as a function | patch: `butterfly` and its inverse written out by index, eight words then the rest | M |
| `standard` | Aeneas: internal error | `while let Some((&first, rest)) = s.split_first()` with `rows.extend(rest.iter().map(..))` and `s` reassigned from a borrow of itself | patch: by index over a fresh `Vec` each round | S |
| `written` | Lean: expected a product type | its `fill` closure takes `&mut [F64]` (gap 1) | patch with the encodes | with the encodes |
| `layers`, `top_layers`, `transform`, `transform_block` | Aeneas: internal error, can't end abstraction, unreachable | `Vec<&mut [F64]>` runs (nested mutable borrows), `split_at_mut` inside a loop over them, `chunks_exact_mut().zip(..).collect()`, tasks over `&mut` blocks, recursion handing out sub-blocks | patch: the transform as layers by index over one buffer, which is what the tests' `forward_scalar` already is | L |
| `encode_rows`, `encode_lane_major`, `encode_interleaved_in_place` | Lean: type mismatch; Aeneas: there should be no bottoms in the value | the `done` and `fill` closures (gap 1); `checked_sub(..).and_then(\|i\| out.get_mut(i))` | patch: with `transform` | L (with `transform`) |
| `inverse_transform` | Aeneas: arrow types are not supported | `zip_rows(.., inverse, inverse)`; `chunks_exact_mut().enumerate()` | off the prover's path (tests only); patch with `zip_rows` | S once `zip_rows` is done |

The NTT is the one large item. Its scheduling (`transform`, `top_layers`, `layers`, `transform_block`) exists for the cache, and a patch that replaces it with the layer-by-layer loop is a rewrite of the algorithm's order, not of its syntax: the two agree because butterflies of one layer commute and each layer reads only the layer before. That argument is then carried by the patch's test (the crate's `encodes_match_the_scalar_transform` compares exactly these two) and not by Lean. The alternative keeps `transform` an axiom specified as "the layers `start..log_d` of `transform_in_cache`'s butterflies", and proves the WHIR prover against that.

### `merkle.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `LeafHasher::new`, `MerkleTree::{root, open}` | with a body | `open` is over `fiat_shamir_prover::merkle::open`'s axiom | | |
| `LeafHasher::hash` | Aeneas: unreachable | `chunks_exact_mut(image).zip(rows.chunks_exact(..))`, `cast_slice`, `as_flattened_mut`, the batched `hash_many_from_state` | patch: a leaf at a time through `keccak256::hash_from_state`, which has a body | M |
| `MerkleTree::from_leaves` | Lean: type mismatch | `while let Some(children) = levels.last().filter(..)`, the `chunks_mut` task (gap 1), the batched `hash_many` | patch: a loop over the levels, a node at a time through `keccak256::hash_pair` | M |

Both replace batched hashing, which `keccak256` keeps opaque (its vector lane types are not extracted), with the one-state hash, which is extracted. That the batched hash equals the one-state hash is then tested, not proved, as for leanXMSS's `chain_ends`.

### `lib.rs`

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `collect_chunks` | with a body | | | |
| `_ASSERT_4308D381` | Aeneas: there should be no bottoms in the value | `assert!(cfg!(target_endian = "little"))` | leave: nothing reads it | |

## `stable_primitives`, on the path

| item | reached from | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- | --- |
| `multilinear::product_sumcheck` | `whir::open`'s tail | Aeneas: unreachable | `a.chunks_exact(..).zip(b.chunks_exact(..))` in a `while` loop that reassigns `a` and `b` | patch: by index | S |
| `multilinear::fold` | `LaneRounds::fold`, `product_sumcheck` | Aeneas: internal error | `chunks_exact(..).flat_map(\|pair\| (0..width).map(move \|j\| ..))` | patch: two loops that push | S |
| `multilinear::eq_table_serial` | `eq_table`, `mle_eval_par` | Aeneas: internal error | `split_at_mut` then `lo.iter_mut().zip(hi)` | patch: by index over the two halves | S |
| `multilinear::mle_eval` | `mle_eval_par` on a short table | Aeneas: could not find trait impl | `Iterator::sum` through `impl Sum for F192`, which is excluded | patch: a loop | S |
| `cast_slice` | `LeafHasher::hash`, `commit_ext`, `Ring::fold` | Lean: unknown `as_ptr` | raw pointers, out of scope by design | a model per use: `&[F192]` as three words each, `&[F64]` and `&[[u64; 8]]` as little-endian bytes, as opaque functions with their specification assumed, or a patch at each use that builds the words | M |
| `field::lanes::F192x8::store` | `Terms::lift` | Lean: unknown `MutAArray..try_from` | `<&mut [T; 8]>::try_from(dst).expect(..)`: Aeneas takes a back function from `expect` that the library's does not return | patch: `dst.copy_from_slice(&self.to_array())` | S |
| `F192::to_le_bytes`, `F192Unreduced::bitxor_assign` | `Terms::lift`; the unreduced sums | Lean: unknown `IterMut` instance | `iter_mut().zip(..)` | patch: by index | S |
| `bit_fold::BitFold::fold_columns` | `Ring::fold` | Lean: unknown `IterMut` instance | `iter_mut()` over the output | patch: by index | S |
| `field::lanes::portable::transpose_bits` | `Ring::fold` | Aeneas: internal error | not reduced | read the body against Aeneas's error, then patch | S to M |
| `transcript::Pool::find_first` | the grind | (an axiom by choice) | `&dyn Fn`, the pool | leave: specified with `grind` | |

`eq_table`, `mle_eval_par`, `field::dot`, `powers`, `BitFold::new` and `fold_row`, the lane types' `sum`, and the fields themselves have bodies.

## `fiat_shamir_prover`

The transcript has bodies but for three items: `ProverState`'s `new`, `sample`, `sample_vec`, `add_scalar`, `add_scalars`, `add_root`, `add_round_poly`, `add_merkle_opening`, `grind` (over `FiatShamirState::grind`'s axiom) and `into_proof`, and `FiatShamirState`'s `new`, `duplex`, `absorb`, `observe`, `sample`, `sample_vec`.

| item | reported | what stops it | fix | effort |
| --- | --- | --- | --- | --- |
| `FiatShamirState::grind` | Lean: application type mismatch; unknown `RangeFrom` iterator | `(0..).find_map(batch)`; the closure handed to `S::find_first` as `&dyn Fn`, which Aeneas types as the closure's own `Fn`; `keccak256::first_nonce`, batched | leave as an axiom with its specification assumed: it returns the least nonce whose permutation clears the low `bits` bits, binds it and keeps the challenge. The crate's `pow_predicate` tests exactly that | M to state, L to prove |
| `Search::find_first` (trait and `Sequential`) | Aeneas: internal error | `(0..n).find(..)`: `find` is excluded | patch: a `while` loop with a flag | S |
| `merkle::open` | Aeneas: unreachable | closures over the callers' `node` and `row`, `flat_map(u64::to_le_bytes)`, `sort_unstable`, `dedup`, `dedup_by_key`, `binary_search`, `into_iter().rev().flatten()` | patch: by index; `sort_unstable` and `dedup` are opaque models, and the verifier's reading of an opening is the specification | M |
| `merkle::hash_words` | Lean: no `flat_map` | `flat_map(u64::to_le_bytes)` | off the prover's path | |

## `stable_parallel`

| item | called by (on the path) | fix | effort |
| --- | --- | --- | --- |
| `map_collect` | `collect_chunks`, `project`, `induce_basis`, `initial_basis`, `eq_table`, `filled` | the sequential model, as a patch: push `f(i)` for `i` in `0..n_tasks` | S |
| `map_reduce` | `dot_par`, `Dense::message`, `mle_eval_par` | the sequential model: fold `map(i)` under `reduce` from `identity()`. A proof then owes that each caller's `reduce` is associative and commutative, which holds for field addition | S |
| `filled` | `commit`, `commit_ext`, `lift`, `induce_basis` | transparent once `map_collect` is | S |
| `chunks_mut` | `from_leaves`, `open`, `lift`, `induce_basis`, `transform`, `top_layers` | gone from the callers once they are patched (gap 1); nothing to model | |
| `num_threads` | `project`, `transform` | leave an axiom; the proof shows the result does not depend on it | |
| `find_first` | the grind, through `Pool` | leave, with `grind` | |

The sequential bodies are the pool's documented contract (`Parallel (0..n_tasks).map(f).collect()`), so the patch records a trust assumption that is already made: that the pool computes what its sequential form does. `hax.sh test` then runs the patched crates' tests in the sequential order.

## `keccak256`, reached from the path

`hash_many` and `hash_many_from_state` (the batched entry points of `lanes`) are opaque in `keccak256`'s scenario, as its vector lane types are not extracted. The Merkle patches above route around them through the one-state hash. `keccak_f`, which the transcript's `duplex` calls, has a body and a proof.

## Order of work

1. The pool's sequential model (S). It gives meaning to every item that already has a body.
2. The small patches of `stable_primitives`: `fold`, `product_sumcheck`, `eq_table_serial`, `mle_eval`, `store`, `to_le_bytes`, `bitxor_assign`, `fold_columns` (each S). They finish the multilinear helpers `Mle.lean` speaks of.
3. `whir.rs` and `whir_lanes.rs`: `Dense::message`, `LaneRounds::fold` and `finish`, then `open` (S, S, S, M). With `fold_rounds` and `sample_queries` already translated, this is the whole of the opening's control flow, over axioms for the commitment, the basis and the induction.
4. `ring_switch.rs` and `stack_open/basis.rs`: `transpose_s_hat`, `apply`, `table`, `end_run`, `finish`, then `feed` with `project`, `lift`, `initial_basis`, and `stack_open::open` (four S, then four M).
5. `whir_induce.rs`: `tensor`, `induce_basis` (S, M).
6. `merkle.rs` and `fiat_shamir_prover::merkle::open` (M each), and `cast_slice`'s models (M).
7. The NTT (L), or its axiom with a specification.
8. The grind's specification (M).
