# Historical RFC 8032 circuit comparisons

Run `python3 check.py` in this directory to recompute the paper's historical comparisons from 288 recorded trials using Python's standard library. The checker reads the measurements, pairs observations within the indicated cohort and checks the published numbers. Generating and verifying fresh proofs requires the private implementations.

| File | Recorded population | Comparison |
|---|---|---|
| `matrix.jsonl` | 16 Binius64 trials on Apple M1 | Jaguste's extended Edwards width-six peer and translated signed affine width five, eight runs per arm. The deterministic extra public digest covers a message concatenated with the private seed. Both arms use revision `487127b4`, rate 1/8 and one worker. The 96-bit target in this profile covers the query phase. |
| `basis.jsonl` | 90 Binius64 and 60 Plonky3 FRI trials | Translated (torsion-coset) and direct (reflected) starts. Binius64 covers widths 3, 4 and 5, five fixtures and one round on M1 or two on AMD EPYC. FRI covers five fixtures and three rounds per host at width four. |
| `edwards.jsonl` | 60 Plonky3 FRI trials | Frozen width-four complete affine Edwards and translated affine circuits, five fixtures and three rounds per host. The FRI profiles here and in the basis comparison use SHA-512 commitments, extension degree eight, rate 1/16 and 144 queries. |
| `unsigned.jsonl` | 40 Binius64 and 14 Plonky3 FRI trials on M1 | Signed and ordinary unsigned digit encodings using a direct start. Binius64 covers widths 3 to 6. The width-four table uses five RFC runs per arm on Binius64 and six on Plonky3, including one repeat of the first RFC fixture. The seventh Plonky3 pair uses a synthetic zero-heavy seed. |
| `padding.jsonl` | Eight Binius64 trials on M1 | Four trials per revision of the width-four Ed25519 circuit at rate 1/8. Each of three commitment rounds records its domain size and masking-coordinate count. The query count was 116 in both arms. |

Sizes are bytes; times are milliseconds. Peak process RSS is in bytes and is converted to MiB for the paper. Where recorded, setup, table construction, witness generation and decoding have their own fields. `verify_ms` is verification timed by the original runner. In the signed/unsigned comparison the reported verification time is `public_verify_ms`, measured by a separate verifier process. In FRI records `main_columns` denotes trace width; `window_bits` denotes scalar digit width.

For a paired size change, subtract the two proof lengths for the same host, width, fixture and trial, then take the median. The subtraction order is direct minus coset in the basis comparison, complete Edwards minus coset in the frozen comparison and unsigned minus signed in the digit comparison. Timings and peak memory are observations of their respective hosts and runs. Security parameters, public statements and timing scopes differ across cohorts.
