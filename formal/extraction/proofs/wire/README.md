# The wire decoders

How the bytes of a public key, a message and a signature are read as the statement's values (`formal/Statement`): definitions, with no theorem.

Two proof efforts end at the same statement from two sides, for each scheme. The proofs about the Rust extraction (`../lean_xmss`, `../lean_sphincs`) show that each crate's `from_bytes`, then `verify`, computes the statement's verification of what these decoders read. The proofs about the compiled verifier show that the machine code, on raw bytes, computes it too. They can only be composed if both speak of the same decoders, so the decoders live here, in a package that requires the statement and nothing else (no Aeneas, no hax, no extraction), which either side can require.

| file | what it defines |
| --- | --- |
| `Wire/Bytes.lean` | `leNatBytes`, the number a byte string spells, least significant byte first; `sliceBytes` |
| `Wire/Xmss.lean` | leanXMSS: `decodePk` (32 bytes), `decodeMsg` (32 bytes), `sigByteLayerOff`, `decodeSig` (2404 bytes) |
| `Wire/Sphincs.lean` | leanSPHINCS: `decodePk` (32 bytes), `decodeMsg` (32 bytes), `sigByteLayerOff`, `decodeSig` (7740 bytes) |

The definitions are trusted: they are to be read, and their bodies are those of the decoders in the proofs about the compiled verifier. Do not change a body to ease a proof. `../lean_xmss/LeanXmssProofs/Bytes.lean` and `../lean_sphincs/LeanSphincsProofs/Bytes.lean` prove that the Rust parsers agree with them on every input.

```sh
(cd formal/extraction/proofs/wire && lake build)
```

`hax.sh check` builds it with the other packages. `Axioms.lean` prints the axioms of each definition and `axioms` is what it must print: none, but `propext` for leanXMSS's `decodeSig`, whose leaf index carries a proof that it is in range, and for leanSPHINCS's `sigByteLayerOff` and the `decodeSig` over it: the offset is a `List.getD`, which depends on `propext` in Lean's own library.
