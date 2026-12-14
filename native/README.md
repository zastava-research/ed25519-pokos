# Running the Ed25519 circuits

Use only the bundled public examples. The code is unaudited. **The historical Binius64 build has a known privacy issue.** See [security limits](../SECURITY.md) before running it.

## Reproduce the main comparison

From the repository root, use Rust 1.98.1 with Cargo, Python 3.12+ and a native linker. The first build fetches pinned public dependencies. The commands below put build products outside the source tree. Run on a machine that supports the target CPU features used at build time.

```sh
WORK=$(mktemp -d)
python3 -IB native/build.py plonky3 --build "$WORK"
python3 -IB native/run.py packed --build "$WORK" --save "$WORK/example"
python3 -IB native/run.py rfc-q144 --build "$WORK" --fixture all --rounds 3 > "$WORK/rfc.jsonl"
python3 -IB native/compare.py "$WORK/rfc.jsonl"
```

The first run generates and checks a fresh pair for RFC test 1. The next run rotates all five circuits over five inputs and three rounds. For the second relation replace `rfc-q144` with `root-q144` and write a separate file. The summary takes the median of within-fixture, within-round changes. Original observations are in the [measurement tables](../measurements/README.md). Run `python3 -I scripts/q144.py` for the published numbers.

| Group | Input | Circuits |
| --- | --- | --- |
| `rfc-q144` | RFC signing seed | Five layouts in §5.1, prefix `rfc-fri-` |
| `root-q144` | Committed root | The same five layouts, prefix `anza-fri-` |
| `root-q32` | Committed root | Edwards, translated, direct and packed direct at Q32 |
| `digits` | RFC signing seed | Independent signed and unsigned controls in §5.2 |
| `binius` | Both relations and the digest control | Six cases below |
| `whir` | Committed root | Compact WHIR circuit in §5.3 |

The Q144 suffixes are `edwards-strong` (complete Edwards), `translated-strong` (torsion coset), `strong` (reflected), `edwards-packed-strong` and `packed-strong`. The two packed circuits share the trace optimizations. Each profile is a separate [Rust binary](plonky3/src/bin) to preserve its AIR and transcript. The prefix `anza` identifies the earlier relation. All of these circuits are ours. The Q32 binaries retain the original transcript domain bytes.

## Verify without the witness

The driver checks public outputs against fixed fixtures. It puts only public files in a separate directory and invokes the verifier in a new process. To replay the first packed RFC proof, use the files saved by the first example.

```sh
(cd "$WORK/example/1-1-rfc-fri-packed-strong/verifier" && \
  RAYON_NUM_THREADS=1 "$WORK/plonky3/release/rfc-fri-packed-strong" --verify)
```

## All three backends

Start in a fresh directory for build products. WHIR requires POSIX `patch`. With a warm Cargo cache, including the pinned Binius Git revision and the original p3-whir crate, add `--offline` to the build command.

```sh
WORK=$(mktemp -d)
python3 -IB native/build.py all --build "$WORK"
python3 -IB native/run.py all --build "$WORK" --save "$WORK/check" > "$WORK/check.jsonl"
```

Each JSON line records one fresh proof, its SHA-256, byte length, timing components and checks. The default is fixture 1 and one round. Use a group or a single profile from `native/run.py --help`. A run with `--save` requires a new output directory. Without it, temporary proofs are discarded.

* [Binius64](binius/src/main.rs) uses revision `487127b4`, rate 1/8 and the 96-bit query-phase target. `binius-rfc`, `binius-rfc-coset` and `binius-rfc-unsigned` default to width four and accept `--width 3` through `--width 6`. The width-five profiles are `binius-root`, `binius-root-coset` and `binius-digest-coset`. Only the last one adds the 32-byte zero message and SHA-512(message || seed) to the statement. The digest control uses the relation gadget. The others use zero remainders.
* [WHIR](whir/README.md) uses the 1,427-column AIR and a four-file patch to p3-whir 0.8.0. The builder checks the crate digest before patching a separate copy. The fresh verifier reads a compact proof, public bytes and a synthetic request.
* [Public roots](roots.jsonl) include the upstream example and four RFC test values used as roots. A root determines a commitment and a **derived** signing seed. Its public key generally differs from the RFC key of those same input bytes.

## Public inputs and checks

The RFC public file contains the 32-byte compressed key. For committed roots the 64-byte commitment precedes the key. Binius64 rearranges the key into four little-endian words followed by big-endian hash words. Its digest control reads the message and digest before the key. The digit controls take a public key and round on the command line. Verifiers check canonical key encodings. Only use locally produced packets. The benchmark readers are unsuitable for untrusted network input.

The Plonky3 driver tests altered keys and, for committed roots, altered commitments, request fields and inconsistent witnesses. Binius64 repeats verification after changing a public byte. WHIR checks the statement, request and proof encoding. Some witness checks fail during proving. These are spot checks of specific bindings.

## Measurement boundaries

The runner uses one Rayon worker. Proving excludes setup and witness generation. Plonky3 verification times use a decoded proof and prepared key. Binius64 reads transcript bytes after setup. WHIR reports decode plus verification separately from public setup. The runner also performs untimed checks. Fresh randomness changes proof bytes, and hardware, build flags and load affect timings. This runner does not reconstruct historical process RSS, host load or operating-system scheduling.

For the third-party extended Edwards comparison and older host-specific binaries, use the [archived measurements](../measurements/rfc/README.md). The native programs reproduce our arithmetic and profile choices. They do not bundle the peer implementation or recreate the original machines.

## Optional Binius64 padding check

Section 6 compares two upstream pins with the same width-four RFC circuit. To build the [proposed revision](https://github.com/binius-zk/binius64/commit/6fee9c7638d250ba4573f245d7470e206e91fab8), change only the upstream commit in a temporary copy. Keep the two build directories separate.

```sh
ALT=$(mktemp -d)
cp -R native/binius "$ALT/binius"
cp native/roots.jsonl "$ALT/"
python3 -I - "$ALT/binius" <<'PYTHON'
from pathlib import Path
import sys
for file in ("Cargo.toml", "Cargo.lock"):
    path = Path(sys.argv[1]) / file
    path.write_text(path.read_text().replace(
        "487127b4af96f5d0c0bf2c960fcd0c706ef13b11",
        "6fee9c7638d250ba4573f245d7470e206e91fab8"))
PYTHON
CARGO_TARGET_DIR="$ALT/build/binius" RUSTFLAGS="-C target-cpu=native" cargo build --release --locked --manifest-path "$ALT/binius/Cargo.toml"
python3 -IB native/run.py binius-rfc --width 4 --fixture 1 --build "$ALT/build"
```

This checks proof generation and public replay on the proposed pin. The masking-coordinate counts come from the [recorded observations](../measurements/rfc/padding.jsonl). Identical proof lengths do not establish privacy.
