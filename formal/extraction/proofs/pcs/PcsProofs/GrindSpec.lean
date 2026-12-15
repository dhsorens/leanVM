import PcsProofs.Defs

/-!
# What the grind returns: the trusted specification

`FiatShamirState::grind` (`crates/fiat_shamir_prover/src/lib.rs`) searches for a proof-of-work
nonce in batches, through `keccak256`'s batched permutation and, for a long search, on the pool
through a `&dyn Fn`. Neither is translated, so the function is opaque, a signature with no body.
This file says what it returns, as two axioms: with the pool's (`PoolSpec.lean`) they are the
trust base of the package, listed in its `axioms` file and printed by `#print axioms`.

The axioms are stated on the extracted Rust alone, with no reference to the statement. A nonce
`passes` when the sponge, having absorbed it under the nonce tag, permutes to a state whose
fourth lane has its low `bits` bits zero (`Passes`: the Rust's `absorb` and `keccak_f`, as
extracted). A grind of zero bits returns the state as it is. A grind of `bits` bits, when the
least passing nonce is `n`, is the last three lines of the Rust function on `n`: absorb it,
permute, keep the permutation's challenge. The crate's test `pow_predicate` checks the same two
facts on the Rust.

The second axiom asks `n < 2^63`: the search walks batches of 64 nonces and the last batches of
the `u64` range overflow its bounds.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)

namespace PcsProofs.Grind

open fiat_shamir_prover

/-- The nonce `n` passes a grind of `bits` bits from the state `fs`: absorbed under the nonce tag,
it permutes to a state whose fourth lane has its low `bits` bits zero. -/
def Passes {F : Type} (sc : Scalar F) (fs : FiatShamirState F) (bits : Std.U32) (n : Std.U64) :
    Prop :=
  ∃ z fs1 s, sc.from_limbs (Array.make 3#usize [n, 0#u64, 0#u64]) = ok z ∧
    FiatShamirState.absorb sc fs z DS_POW_NONCE = ok fs1 ∧
    keccak256.keccak_f fs1.state = ok s ∧ (s.val[3]!).val % 2 ^ bits.val = 0

/-- **A grind of zero bits is nothing**: no nonce, the state as it was. -/
axiom grind_zero {F S : Type} (sc : Scalar F) (se : Search S) (fs : FiatShamirState F) :
    FiatShamirState.grind sc se fs 0#u32 = ok (none, fs)

/-- **A grind returns the least passing nonce**, absorbed and permuted, the permutation's
challenge kept for the next sample. -/
axiom grind_least {F S : Type} (sc : Scalar F) (se : Search S) (fs : FiatShamirState F)
    (bits : Std.U32) (n : Std.U64) (hbits : 0 < bits.val ∧ bits.val < 64) (hn : n.val < 2 ^ 63)
    (hpass : Passes sc fs bits n) (hleast : ∀ m : Std.U64, m.val < n.val → ¬ Passes sc fs bits m) :
    FiatShamirState.grind sc se fs bits = (do
      let z ← sc.from_limbs (Array.make 3#usize [n, 0#u64, 0#u64])
      let fs1 ← FiatShamirState.absorb sc fs z DS_POW_NONCE
      let (c, fs2) ← FiatShamirState.duplex sc fs1
      ok (some n, { fs2 with ground := some c }))

end PcsProofs.Grind
