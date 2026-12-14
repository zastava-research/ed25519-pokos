# Native Ed25519 arithmetic measurements

## Matched Q144 arithmetic studies

Run `python3 -I scripts/q144.py` from the repository root. The RFC 8032 trials take a 32-byte signing seed and prove derivation of its encoded public key. The committed-root trials start from a root, check its commitment and derive the signing seed under a separate domain label. Use `--relation rfc8032` or `--relation committed-root` to report one experiment. The script pairs trials separately within each relation. [RFC 8032 records](rfc-q144-arithmetic.jsonl) · [Anza committed-root records](q144-arithmetic.jsonl)

Within each experiment every circuit processes the same five fixtures in three rounds. Q144 uses 144 queries, rate 1/16, the degree-eight KoalaBear extension, tagged SHA-512, zero grinding, nine salt elements and eight random codewords. Each row identifies the blinded proof, records honest verification and lists the named controls that rejected. The RFC circuit uses 145 active rows for one SHA-512 compression, the windows and their endpoint, then pads to 512 rows. The stock hiding budget requires the larger domain for these parameters. The circuit exposes the 32-byte encoded public key. Its verifier recomputed the preprocessed commitment and rejected a changed y-coordinate bit, a changed sign bit and another fixture's key. The 512-row committed-root circuit exposes 96 public bytes and exercised twelve rejection controls, including changed commitments, keys, destinations and nonces.

For each relation, the first table prints per-layout medians over 15 trials. Witness generation, setup, proving, decoding and native verification are individually timed. The RFC runner also timed proof serialization. Verification uses a prepared key. Peak RSS (published in bytes, displayed in MiB) covers the entire benchmark process, including its verification and control checks. The second table reports the median and range of the 15 per-pair percentage changes in proof size, proving time and verification time. Each percentage compares the two layouts on the same fixture and round and uses the first named layout as its denominator. The final column counts trials in which the second layout measured lower. The records identify the executable by SHA-256, its run position and the one-minute system load on the Apple M1. Each round puts each layout in each of the five positions once. The middle round reverses the order within each fixture block.

The five-arm comparison covers complete Edwards additions, torsion-coset chords, direct chords, packed direct chords and packed complete Edwards. The Edwards and chord layouts differ in table geometry as well as arithmetic. Coset and direct chords have equal widths before packing. Their initial points, endpoint maps and transcript domains differ. The unpacked and shared-packing head-to-head comparisons each compare complete Edwards to direct chords within the same relation. The earlier eight-profile comparison below has its own proof digests and timings.

Per-layout medians over 15 measurements on one Apple M1 thread.

| Relation | Layout | Proof (bytes) | Prove (ms) | Verify (ms) | Peak (MiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| RFC 8032 | Complete Edwards | 2,993,737 | 853.3 | 23.41 | 290.8 |
| RFC 8032 | Torsion coset | 2,427,337 | 699.8 | 20.62 | 227.5 |
| RFC 8032 | Reflected | 2,424,329 | 705.6 | 21.40 | 227.9 |
| RFC 8032 | Complete Edwards, packed | 2,363,721 | 630.0 | 20.24 | 271.4 |
| RFC 8032 | Reflected, packed | 1,920,329 | 530.2 | 17.58 | 208.8 |
| Committed root | Complete Edwards | 2,995,337 | 934.4 | 25.30 | 354.6 |
| Committed root | Torsion coset | 2,430,217 | 703.8 | 21.70 | 287.9 |
| Committed root | Reflected | 2,427,849 | 709.8 | 21.70 | 289.8 |
| Committed root | Complete Edwards, packed | 2,362,953 | 672.8 | 21.20 | 280.6 |
| Committed root | Reflected, packed | 1,921,161 | 522.4 | 18.90 | 223.0 |

Median paired changes from complete Edwards additions to reflected chords, before and after the shared packing optimizations. Each cell gives the median percentage change and the number of lower measurements out of 15.

| Relation | Packing | Proof size | Proving time | Verification time |
| --- | --- | ---: | ---: | ---: |
| RFC 8032 | Unpacked | −19.02% (15/15) | −17.53% (15/15) | −11.73% (13/15) |
| RFC 8032 | Packed | −18.74% (15/15) | −17.20% (14/15) | −13.66% (13/15) |
| Committed root | Unpacked | −18.99% (15/15) | −22.76% (15/15) | −13.64% (14/15) |
| Committed root | Packed | −18.74% (15/15) | −18.87% (14/15) | −11.76% (14/15) |

## Earlier measurements of the Anza committed-root relation

The prover knows a 32-byte root. Each backend computes the public root commitment and the RFC 8032 public key of the signing seed derived under Anza’s domain label. The five inputs were Anza’s public example and four public RFC 8032 seeds used here as roots. Each run checked its outputs against the upstream fixture. The three backends serialize their public inputs and proofs differently. [Anza statement](https://github.com/anza-xyz/cryptography/blob/6b4630be7045243c1ada48e2982e510579ae9359/experimental/ed25519-pokos/readme.md) · [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032)

Run `python3 -I scripts/anza.py` from the repository root. The [trial records](anza.jsonl) cover 120 observations across eight circuit/profile combinations on one Apple M1 with one Rayon worker. Each has three rounds on each of five public roots. Times are milliseconds. Sizes are serialized bytes. The arithmetic comparison pairs rows on both round and fixture before taking the median percentage change. OS blinding randomness and background host load vary across runs. Round numbers across different backends identify repetitions only.

| Profile | Measured configuration and verification boundary |
| --- | --- |
| fri-edwards, fri-translated, fri-direct, fri-packed | Plonky3 0.8, rate 1/8, 32 queries, KoalaBear degree four, Keccak, binary folds, final polynomial length one, 16-bit commit and query grinding, hiding with four salt elements and four random codewords. Respectively 2,860, 2,219, 2,219 and 1,427 private columns. Each layout has its own transcript domain. |
| fri-strong, fri-packed-strong | Direct arithmetic with 2,219 main columns before packing and 1,427 after packing. Both use 512 rows, 528 fixed columns, 144 queries, rate 1/16, KoalaBear degree eight, tagged SHA-512, binary folds, final polynomial length one, zero grinding, nine salt elements and eight random codewords. All FRI profiles verify an already decoded proof with a prepared key. |
| binius-direct | Direct five-bit signed windows and the folded integer gadget, SHA-256, rate 1/8 and 96-bit FRI query-phase target. The verifier reads transcript bytes after setup. |
| whir-packed | Masked sumcheck and salted WHIR over a compact 1,427-column layout, KoalaBear degree eight, SHA-512, starting rate 1/4, four-variable folds and zero grinding. The 129-bit target concerns a subprotocol. Verification includes decoding in a fresh process, with public setup timed separately. |

Proving excludes witness construction and setup. Bytes denote the bincode object for FRI, the Binius64 proof transcript or the compact WHIR format. Each digest identifies the measured trial. Use the [native programs](../native/README.md) for fresh trials. The historic `anza` prefix identifies the statement from revision 6b4630be. All measured circuits in these tables are ours. [Historical RFC comparisons](rfc/README.md)

### Packing the direct circuit in the earlier cohort

Each comparison holds the seed relation, direct arithmetic, FRI parameters, host and worker count fixed within its query profile. The 2,219-column and 1,427-column layouts have distinct transcript domains. In the first table each value is the median of 15 observations for that layout. The second table takes the median of the 15 per-pair percentage changes, computed as 100 × (packed / unpacked − 1) on the same fixture and round.

| Query profile | Columns | Proof (B) | Prove (ms) | Verify (ms) |
|---|---:|---:|---:|---:|
| Q32 | 2,219 | 527,673 | 665.8 | 12.7 |
| Q32 | 1,427 | 400,697 | 535.0 | 10.2 |
| Q144 | 2,219 | 2,432,137 | 724.4 | 22.0 |
| Q144 | 1,427 | 1,920,521 | 544.8 | 18.3 |

| Query profile | Proof size | Proving time | Verification time |
|---|---:|---:|---:|
| Q32 | −24.0% (15/15 smaller) | −16.1% (11/15 faster) | −17.7% (13/15 faster) |
| Q144 | −20.85% (15/15 smaller) | −27.75% (15/15 faster) | −16.1% (14/15 faster) |

At Q144 the paired verification-time changes ranged from −33.7% to +34.0%. The script prints the full ranges for all three metrics. The paired medians and the ratios of the per-layout medians can differ.
