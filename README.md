# Efficient Seed-Knowledge Circuits for Ed25519: Exception-Free Affine Windows

A signing seed determines an Ed25519 public key through SHA-512, scalar pruning and fixed-base multiplication. With the prescribed start and contiguous windows processed least significant first, reflecting a signed window digit keeps both the actual and reflected accumulator updates away from the identity. This lets the circuit use an affine addition with two non-native multiplications and one square at each window. [Paper](paper/ed25519.pdf) · [English TeX](paper/ed25519.tex)

The paper applies the construction to an ordinary RFC 8032 signing seed and to a root from which a signing seed and public commitment are derived. The latter follows [Anza’s committed-root specification](https://github.com/anza-xyz/cryptography/blob/6b4630be7045243c1ada48e2982e510579ae9359/experimental/ed25519-pokos/readme.md).

[Run the native prover and verifier](native/README.md) · [Check the claims](CLAIMS.md) · [Security limits](SECURITY.md)

These are unaudited research implementations. Use only public examples. The historical Binius64 revision has a known privacy issue.

## Native Q144 comparison

We implemented both the complete Edwards control and the affine chord circuit. Five RFC 8032 signing seeds provide the primary comparison. Five committed-root inputs provide a second comparison. Each input ran three times per circuit on one Apple M1 worker. Both sets use the same 144-query Plonky3 FRI profile and 512-row trace. The table compares complete Edwards additions with reflected-window affine chords after applying trace packing to both. Times exclude setup and witness generation. Verification uses a decoded proof and a prepared key.

| Relation | Median proof bytes, complete → reflected | Median proving time | Median verification time | Paired size reduction |
| --- | ---: | ---: | ---: | ---: |
| RFC 8032 signing seed | 2,363,721 → 1,920,329 | 630.0 → 530.2 ms | 20.2 → 17.6 ms | 18.74% |
| Committed root | 2,362,953 → 1,921,161 | 672.8 → 522.4 ms | 21.2 → 18.9 ms | 18.74% |

Each percentage is the median of 15 within-input, within-round changes. The unpacked torsion-coset and reflected circuits use the same affine formula and trace width. On those controls, removing the torsion offset changed median paired proof size by −0.31% for the RFC relation and −0.07% for the committed-root relation. [RFC trials](measurements/rfc-q144-arithmetic.jsonl) · [Committed-root trials](measurements/q144-arithmetic.jsonl) · [Paired analysis](scripts/q144.py)

The 120 historical committed-root observations form an independent dataset. At Q32 the change from complete Edwards additions to torsion-coset chords reduced paired proof size by 20.8%. Subsequent packing of the reflected-window circuit saved 24.0% at Q32 and 20.85% at Q144 in the historical measurements. [Native profiles, trial data and timing boundaries](measurements/README.md)

[Anza’s later prover](https://github.com/solana-program/ed25519-pokos-program/blob/b86c9a2c86524e8c0c9f8e23f3acafb2061ac20b/prover/src/lib.rs) commits to the signing seed directly. Its [AIR](https://github.com/solana-program/ed25519-pokos-program/blob/b86c9a2c86524e8c0c9f8e23f3acafb2061ac20b/air/README.md) uses complete Edwards addition, signed radix-16 windows and periodic tables. The figures above compare our own layouts under a common profile. We did not benchmark Anza’s prover.

## Reproduce the results

The release includes the English manuscript, two Lean files, 558 native measurement records and the programs that calculate the reported comparisons. The two Q144 experiments contribute 75 observations each. The 120 historical committed-root records cover Plonky3 FRI, Binius64 and WHIR. Hardware, security settings and timing boundaries are recorded for each cohort. [Claim-by-claim evidence](CLAIMS.md) · [Security assumptions](SECURITY.md) · [Tool versions](DEPENDENCIES.md) · [Rights](LICENSE)

Run these commands from the repository root with Python 3.10 or later and Lean 4.17.0.

```sh
lean formal/Ed25519.lean
lean formal/ClampedWindows.lean
python3 -I scripts/carry_bounds.py
python3 -I scripts/q144.py
python3 -I scripts/anza.py
python3 -I measurements/rfc/check.py
```

The [classical estimator](scripts/security/README.md) runs separately with Rust. You can check the public lemmas and carry bounds, recompute the statistics and rebuild the PDF. For fresh, randomly blinded proofs, see the [build and replay guide](native/README.md). Original software in this repository is under MIT. The paper, data and third-party components have separate terms in [LICENSE](LICENSE).
