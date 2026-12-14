# Efficient Seed-Knowledge Circuits for Ed25519: Exception-Free Affine Windows

[Paper](paper/ed25519-pokos.pdf) · [Prover and verifier](native/README.md) · [Lean proofs](formal/) · [Benchmarks](measurements/README.md) · [Source at v0.2.0](https://github.com/zastava-research/ed25519-pokos/tree/v0.2.0)

We prove that an Ed25519 circuit can use an ordinary affine chord at every step of a signed fixed-base multiplication. The reflected-window theorem combines RFC 8032 clamping with a specific starting point and contiguous windows processed from low to high bits. Every chord has a nonzero denominator, and the accumulator stays in the prime-order subgroup without a torsion offset.

**8 → 3 non-native field products per addition.** Our complete Edwards control uses eight products. The chord uses two multiplications and one square. Across 63 windows that gives 504 versus 189 products, **62.5% fewer** for the curve updates in these implementations. This count excludes hashing, table selection, range checks and coordinate conversion.

**18.74% smaller proofs** for RFC 8032 key derivation with the same trace packing and Plonky3 FRI settings. The chord circuit produced a smaller proof in all 15 pairs.

## RFC 8032 benchmark

Both circuits use 63 signed windows, a 512-row trace and the same Q144 profile (144 queries, rate 1/16, no grinding). We ran five signing seeds three times each on one Apple M1 worker.

| Metric | Complete Edwards | Reflected-window chord | Paired reduction | Lower in |
| --- | ---: | ---: | ---: | ---: |
| Proof size | 2,363,721 B | 1,920,329 B | **18.74%** | 15/15 |
| Proving time | 630.0 ms | 530.2 ms | **17.20%** | 14/15 |
| Verification time | 20.2 ms | 17.6 ms | **13.66%** | 13/15 |

The two circuit columns report medians. To calculate each reduction, we paired trials by seed and round, computed the percentage change for each pair and took the median. Proving excludes setup and witness generation. Verification starts with a decoded proof and a prepared key.

The theorem explains why the chord works without a torsion offset. In a separate comparison between unpacked chord circuits of equal width, removing the offset left proof sizes similar and gave no consistent speedup.

[RFC trials](measurements/rfc-q144-arithmetic.jsonl) · [Paired analysis](scripts/q144.py) · [All profiles and timing boundaries](measurements/README.md)

## Committed roots and related work

We also implemented [Anza’s earlier committed-root specification](https://github.com/anza-xyz/cryptography/blob/6b4630be7045243c1ada48e2982e510579ae9359/experimental/ed25519-pokos/readme.md). A single root determines both a public commitment and the signing seed used to derive the public key. In [15 paired Q144 trials](measurements/q144-arithmetic.jsonl) with packing on both sides, the chord reduced proof size by **18.74%**, proving time by **18.87%** and verification time by **11.76%**.

[Anza’s later prover](https://github.com/solana-program/ed25519-pokos-program/blob/b86c9a2c86524e8c0c9f8e23f3acafb2061ac20b/prover/src/lib.rs) commits directly to the signing seed. Its [AIR](https://github.com/solana-program/ed25519-pokos-program/blob/b86c9a2c86524e8c0c9f8e23f3acafb2061ac20b/air/README.md) uses complete Edwards addition, signed radix-16 windows and periodic tables. All comparisons above are between our own circuits. We did not benchmark Anza’s prover.

## Security and scope

The classical unique-decoding estimate for both Q144 circuits is **131.38 bits**. The evaluation does not establish end-to-end post-quantum knowledge soundness or zero knowledge. The historical Binius64 revision has a known privacy issue. These implementations are unaudited. Use only the bundled public examples. [Security limits](SECURITY.md) · [Evidence for each claim](CLAIMS.md)

## Reproduce the results

[Build the Plonky3, Binius64 and WHIR implementations](native/README.md) to generate fresh proofs and verify them in separate processes using only public inputs. The [Lean files](formal/) formalize scalar and arithmetic lemmas. The release includes 558 measurement records.

To check the lemmas and recompute the statistics, run these commands from the repository root with Lean 4.17.0 and Python 3.10 or later.

```sh
lean formal/Ed25519.lean
lean formal/ClampedWindows.lean
python3 -I scripts/carry_bounds.py
python3 -I scripts/q144.py
python3 -I scripts/anza.py
python3 -I measurements/rfc/check.py
```

[Classical estimator](scripts/security/README.md) · [Paper source](paper/ed25519-pokos.tex) · [Tool versions and PDF build](DEPENDENCIES.md)

## License

The original software is available under MIT. The paper, data and third-party components have separate terms in [LICENSE](LICENSE).
