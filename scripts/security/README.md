# Classical security estimates for the Ed25519 circuits

The driver runs the pinned Plonky3 0.8.0 estimator with the dimensions obtained by symbolic evaluation of each measured circuit. It prints the binding error term, its exponent in bits and the selected list parameter `m` where applicable. The [reference results](estimates.json) record the full-precision exponents. To reproduce them, run the following command from the repository root with Rust and Cargo. The release was checked with Rust 1.98.1. Cargo downloads locked dependencies on first use. Add `--offline` to use cached crates.

```sh
cargo run --locked --release --manifest-path scripts/security/Cargo.toml
```

## Measured shapes and profile settings

Q144 covers five circuits for each of two relations. The ordinary RFC 8032 circuit derives a public key from a signing seed. The committed-root circuit derives that signing seed and a public commitment from a root. The RFC SHA-512 computation fits in one block with 145 active rows. The stock hiding PCS rejected the 256-row RFC candidate at 144 queries because its hiding budget was insufficient. The measured circuits of both relations use 512 rows, which the hiding PCS expands to 1,024. The Q32 row covers the historical packed reflected-window circuit for the committed-root relation.

All recorded shapes have maximum constraint degree four, eight quotient chunks and at most two opening rotations. Each FRI round folds two values into one and the final polynomial has length one. The driver sets no auxiliary error terms or outer-STARK grinding. Q32 uses a KoalaBear degree-four extension, field-size input 123 bits, inverse code rate 8, 128-bit collision parameter, and 16 bits of grinding at each of the FRI commit and query stages. Q144 uses a degree-eight extension, field-size input 247 bits, inverse rate 16, 256-bit collision parameter and zero grinding. The two grinding sites affect separate error terms.

| Profile and relation | Layout | Constraints | Batched functions | Unique decoding | Finite list decoding | Random words |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Q32 committed root | Reflected, packed | 5,829 | 3,462 | 42.55 | 63.95 | 98.24 |
| Q144 RFC 8032 | Complete Edwards | 7,131 | 6,658 | 131.38 | 209.46 | 220.30 |
| Q144 RFC 8032 | Torsion coset | 6,715 | 5,120 | 131.38 | 209.84 | 220.68 |
| Q144 RFC 8032 | Reflected | 6,715 | 5,120 | 131.38 | 209.84 | 220.68 |
| Q144 RFC 8032 | Complete Edwards, packed | 4,986 | 4,688 | 131.38 | 209.97 | 220.81 |
| Q144 RFC 8032 | Reflected, packed | 4,501 | 3,536 | 131.38 | 210.37 | 221.21 |
| Q144 committed root | Complete Edwards | 9,515 | 6,664 | 131.38 | 209.46 | 220.30 |
| Q144 committed root | Torsion coset | 9,099 | 5,126 | 131.38 | 209.84 | 220.68 |
| Q144 committed root | Reflected | 9,099 | 5,126 | 131.38 | 209.84 | 220.68 |
| Q144 committed root | Complete Edwards, packed | 6,314 | 4,694 | 131.38 | 209.97 | 220.80 |
| Q144 committed root | Reflected, packed | 5,829 | 3,542 | 131.38 | 210.37 | 221.21 |

Each column gives the minimum across the terms in that estimator model. For unique decoding the low-degree test sets the limit in every listed circuit. At Q32 the low-degree test also limits finite list decoding (`m = 512`). At Q144 the batch-combination term limits finite list decoding (`m = 3`). For the random-words model batch combination sets the limit for every row. That model assumes the upstream correlated-agreement conjecture.

For the distinct Binius64 Q116 profile the driver only evaluates the query exponent (−Q log₂ α) for independent uniform queries at rate 1/8. Using the nominal unique-decoding agreement `(1 + rate) / 2` gives 96.29 bits. Substituting the Johnson and capacity limits `sqrt(rate)` and `rate` gives 174 and 348 bits. These reference values leave folding, batching, commitments and Fiat–Shamir outside the calculation. A whole-protocol Binius64 estimate remains open. Quantum extraction and witness privacy also require separate analyses.

Cargo.lock pins the dependencies and archive SHA-256 values. The crates.io archive for `p3-security 0.8.0` has SHA-256 `9c20542aa9e2a1249996d4cb0a461a236a58d2cf61fae712cec63c04b3765c03`. Its recorded upstream Git revision is `a21e3ed42905040ad49c519e402f018381c12d0c`. [Pinned estimator source](https://github.com/Plonky3/Plonky3/tree/a21e3ed42905040ad49c519e402f018381c12d0c/security)
