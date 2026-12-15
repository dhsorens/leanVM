# The stable WHIR prover, against the statement's honest prover

The stable prover's PCS (`crates/stable_prover/pcs`: the ring switch, the stacked opening, WHIR), as hax extracts it, computes what the statement's honest prover computes (`formal/Statement/Prover/Whir.lean`, with `Ntt.lean`, `Mle.lean`, and the run of a script in `Run.lean`). This package states that, on the crate's two entry points, and breaks it into one theorem per Rust function on the path.

## Where it stands

The end theorems and every layer theorem are stated, and the package builds. The layer theorems are not proved yet: each has `sorry` for a proof, and the end theorems are proved from them. The file `stubs` records that, `hax.sh check` counts them while it is there, and `axioms` shows `sorryAx` until the last is proved. Read the end theorems below as what the package will prove, not as proved.

```lean
theorem open_eq (fuel : Nat) (hfuel : fuel ≤ 2 ^ 63) (h64 : System.Platform.numBits = 64) (ps : PS)
    (committed : stack_open.Committed) (stack : alloc.vec.Vec F64)
    (point_claims : Slice stack_open.StackClaim) (ring : stack_open.RingSwitchOpen)
    (layout : Layout) (columns : List ColumnClaim) (point slices : List E) (value : E)
    (tree : Tree) (lanes : Nat) (sp : Sponge) (rest : Bytes)
    (hμ : committed.log_n.val = layout.stackLog)
    (hlanes : 1 ≤ lanes ∧ lanes ≤ 2 ^ Whir.initialFold)
    (hstack : stack.length = lanes * 2 ^ (layout.stackLog - Whir.initialFold))
    (hdata : DataIs committed.prover_data tree lanes)
    (hood : committed.ood.offset.val = 0 ∧ committed.ood.low_point.length = layout.stackLog)
    (hcolumns : List.Forall₂ (ColumnIs layout) point_claims.val columns)
    (hring : RingIs layout ring point) (hsp : FsIs ps.fs sp) (hground : ps.fs.ground = none)
    (hfit : (bytes ps.proof.val ++ rest ++ openingsOf ps).length + ps.openings.val.length <
      Usize.max)
    (hrun : runTo fuel
      (openingProgram layout committed.log_inv_rate.val point slices columns
        (es committed.ood.low_point.val) value)
      (some (openingScript layout committed.log_inv_rate.val (stackOf layout.stackLog stack.val)
        point slices columns (es committed.ood.low_point.val) value))
      sp [(tree, lanes)] = some (rest, true)) :
    ∃ ps', stack_open.open ps committed stack point_claims ring = ok ps' ∧
      proofOf ps' = bytes ps.proof.val ++ rest ++ openingsOf ps
```

`openingScript` is the last two lines of the statement's `honestScript`: `ringFast`, then `openingFast` on the stack and the claims (the ring-switched one, the column claims, the commitment's out-of-domain claim). `openingProgram` is step 7 of the verifier's `verifyExecution`: `ringSwitch`, then `verifyStackedOpening` of the same claims. `runTo` is the statement's `runFrom` over Keccak-f[1600], which runs a script against the verifier's program through the sponge and returns the proof's bytes from there on (`run_bytes`), with whether the program reached its end.

So the theorem says: from a transcript `ps` whose sponge stands for the statement's `sp`, if the statement's honest prover writes `rest` from there and the verifier's program reaches its end, then the Rust `stack_open::open` returns (no panic, no overflow, no index out of range), and the proof its transcript then holds is what it held, then `rest`, then the openings it held. `commit_eq` says the same of `stack_open::commit`, the script's commitment to the stack and out-of-domain sample, and that the oracle it returns stands for the tree the statement's run builds, which is `open_eq`'s `hdata`.

```sh
formal/extraction/hax.sh extract                  # the extraction is generated, not committed
(cd formal/extraction/proofs/pcs && lake build)
```

`Axioms.lean` prints the end theorems' axioms, and `axioms` is what it must print: `lake env lean Axioms.lean > axioms` after a theorem is added, renamed or proved, never to accept an axiom the next section does not name.

## What it rests on

Beside `propext`, `Classical.choice` and `Quot.sound`, the end theorems will rest on the axioms below and no others. Each is named, stated in a file of its own, and printed by `#print axioms`. The files that may hold an axiom are listed in `trusted`, and `hax.sh check` fails on one anywhere else.

- **The pool** (`PcsProofs/PoolSpec.lean`). `stable_parallel`'s entry points are opaque, and each has its documented contract for a specification: `map_collect_spec` (the list of the tasks' results), `map_reduce_spec` (their fold under an associative and commutative `reduce` with a neutral `identity()`), `filled_spec` (`n` copies), `num_threads_spec` (a positive count). No sequential model of the pool stands in for it: one may be used only once proved from these.
- **The grind** (`PcsProofs/GrindSpec.lean`). `FiatShamirState::grind` is opaque: `grind_zero` (a grind of zero bits is nothing) and `grind_least` (it absorbs the least nonce that passes, permutes, and keeps the challenge), stated on the extracted `absorb`, `duplex` and `keccak_f` alone.
- **The opaque Rust items themselves.** An item extracted without a body is an axiom of the extraction (its signature), and `#print axioms` lists each one a theorem's statement or proof reaches: the pool's entry points and `grind`, which stay, and today every item of the path that still awaits a body (`formal/extraction/notes/whir-prover-triage.md`), which leaves the list as its body arrives.

The rest is what every package here rests on (`../verifier/README.md`): the patches, which tests and not Lean relate to the committed Rust; the toolchain and its models of the standard library; the statement, which this package reads and does not change; and the shared lemmas of `../keccak256` and `../verifier`.

## The hypotheses

- `hrun`, with `true`: the statement's run reached the end of the verifier's program. `runFrom` returns the same bytes for a run the verifier rejects part way as for one that ends there, and the Rust prover does not stop where a check fails, so the two agree only on a run that is not rejected. For the honest script that is the statement's completeness, which this package does not prove.
- `hrun`, with `some`, and `hfuel`: every proof-of-work search of the run found a nonce below `fuel`. The Rust searches without a bound, and takes the same nonce, the smallest. `fuel ≤ 2^63` is the grind's specification's.
- `h64`: a 64-bit `usize`. The prover's tables do not fit a 32-bit one.
- `hfit`: the finished proof fits a `Vec`, the model's holding at most `usize::MAX` entries.
- `hground`: no grind's challenge waits in the sponge. The Rust sponge refuses to absorb while one does.
- `hdata`, `hstack`, `hlanes`, `hμ`, `hood`: the committed stack is what `commit` returned for it (`commit_eq`'s conclusion), `lanes` whole lanes of `2^(μ - 6)` words.
- `hcolumns`, `hring`: the Rust claims are the statement's. A point claim is a column claim placed by the layout, its offset the first position of the column's block (`ColumnIs`). The ring-switched claims are one claim on `q_keccak` (`RingIs`): the statement's opening has one, and the Rust API takes a list.

The stack's size and the rate are not hypotheses: a run that reaches the end has an admissible ladder (`Whir.ladder`), which bounds both.

## How Rust values are read

The maps are definitions to be read, in `Defs.lean`, `Run.lean` and `Reps.lean`.

- A Rust `F64` is the statement's `K` with the same 64 bits (`toK`), a Rust `F192` the statement's `E` limb by limb (`toE`), a slice or a `Vec` the list or the array of its entries (`ks`, `es`, `tableK`, `tableE`). The stack, of which the Rust holds the lanes that carry data, is the statement's with zeros after them (`stackOf`). These are the stable prover's own field types, so the maps are this package's; a `u64`'s lane, a digest and a WHIR configuration are read by the verifier package's maps (`VerifierProofs.lane`, `toDigest`, `toLevels`), imported.
- The transcript. A Rust sponge keeps the waiting scalars in its state's rate, the statement's beside the state, so one stands for the other by a relation (`FsIs`): the same input to the next permutation, as many scalars waiting, the same ground challenge. The proof a transcript holds is `proofOf`, the bytes `into_proof` returns.
- `At fuel ps P S cs proof` (`Run.lean`): the Rust transcript `ps` stands at a point from which the script `S`, against the program `P` and the trees `cs`, completes the proof `proof`. Every theorem about a Rust function that writes to the transcript has one shape: from `At` before the function's moves, the function returns and `At` holds after them, with the same `proof` and the program and the script each at its continuation. The end theorems are that shape with `At` unfolded.
- A Merkle tree and a committed oracle stand for the statement's `Tree` (`TreeIs`, `DataIs`); the NTT's table holds the statement's `hatRow` (`NttIs`).
- A level's fold rounds stand for the statement's sumcheck on a weight table and a polynomial table by what they do (`Rounds`): the message is the round polynomial of the tables, and a fold at any challenge leaves the rounds of the folded tables. Level 0 holds the weight as terms (`BasisIs`), a deeper level the two tables (`DenseIs`), and `fold_rounds` has one theorem for both.

## Layout

One file per Rust module, bottom up. A file's helpers go in the directory of its name.

| file | what it states |
| --- | --- |
| `Defs.lean` | how a Rust `F64`, `F192`, table and transcript stand for the statement's |
| `Run.lean` | `runTo`, `runTo_fst`, `At` |
| `Monads.lean` | the associativity of a program's and a script's `bind` |
| `Reps.lean` | `TreeIs`, `DataIs`, `NttIs`, `Rounds`, `BasisIs`, `ColumnIs`, `RingIs`, the end theorem's two sides |
| `PoolSpec.lean` | the pool's specification (trusted) |
| `GrindSpec.lean` | the grind's specification (trusted) |
| `Field.lean` | `stable_primitives::field`: the operations of `F64` and `F192`, `powers`, `dot` |
| `Lanes.lean` | `stable_primitives::field::lanes`: the portable lane types, eight values side by side |
| `Transcript.lean` | `fiat_shamir_prover`: the sponge, and each transport operation as a move of the run |
| `Multilinear.lean` | `stable_primitives::multilinear`: `eq_table`, `mle_eval_par`, `fold`, `product_sumcheck` |
| `MerkleOpen.lean` | `fiat_shamir_prover::merkle`: `open`, `hash_to_scalars` |
| `Merkle.lean` | `merkle.rs`: the leaf hasher, the tree, its root and openings |
| `Ntt.lean` | `ntt.rs`: `standard`, `twiddle`, `butterfly`, the encodes, against `Statement/Prover/Ntt.lean` |
| `RingSwitch.lean` | `ring_switch.rs`: `apply_map`, `coordinate_weights`, `transpose_s_hat`, `RingWeight::apply` |
| `WhirInduce.lean` | `whir_induce.rs`: `novel_basis_at`, `tensor`, `induce_basis` (the query table) |
| `Basis.lean` | `stack_open/basis.rs`: `table`, `point_factors`, `initial_basis` (the weight as terms) |
| `WhirLanes.lean` | `whir_lanes.rs`: `row`, level 0's rounds |
| `WhirCommit.lean` | `whir.rs`: the commitments (the level words), an oracle's reads |
| `WhirRounds.lean` | `whir.rs`: `fold_pairs`, `dot_par`, `fold_rounds`, `sample_queries` |
| `Whir.lean` | `whir.rs`: the levels (`open`) |
| `StackOpen.lean` | `stack_open.rs`: `commit` and `open`, as moves of the run |
| `Theorem.lean` | the end theorems: `open_eq`, `commit_eq`, `run_bytes` |

## What is not covered

- **The rest of the prover.** The theorems start at the PCS's entry points. That `stable_lean_vm_core` calls them with the claims of the statement's script, on the transcript the script's earlier phases leave, is outside them, and so is every phase before the opening.
- **The statement's completeness.** The theorems take that the verifier's program reaches its end on the honest script's run; they do not prove it.
- **The committed Rust.** The theorems are about the patched Rust (`crates/stable_prover/pcs/proofs/pcs/patches/pre`, and the patches of `stable_primitives` and `fiat_shamir_prover`). The patches rewrite the NTT's schedule into layers, the batched hashes into one hash at a time, and iterator chains into loops; tests on the patched source are what relates them to the committed Rust.
- **The pool's threads and the vector code.** The pool is specified, not proved, and the extraction is of the portable code paths: the SIMD field and hash code the prover runs is not extracted.
- **The experimental prover.** It gives the same proof bytes (`bench/tests/identical_proofs.rs`), by test.
