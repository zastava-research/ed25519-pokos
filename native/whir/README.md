# WHIR prover and verifier for the committed-root Ed25519 relation

This directory contains the WHIR prover and the fresh-process public verifier behind the WHIR row of the paper's cross-backend
table (Section 5.3, "The complete committed-root statement on three backends"). It is research code: unaudited and
not constant time.

## Statement

The witness is a 32-byte root. The public input is 96 bytes, `commit_of_seed` (64) followed by the Ed25519 public
key (32):

```
commit_of_seed = SHA512(domain32("ed25519-pokos/commit/v1")    || root)
sk_seed        = SHA512(domain32("ed25519-pokos/derive-sk/v1") || root)[0..32]
pk             = RFC 8032 key of sk_seed (SHA-512, clamping, [a]B, canonical encoding)
```

`domain32` right-pads the ASCII label with zero bytes to 32 bytes. This is the committed-root relation of Anza's
experimental ed25519-pokos specification, revision 6b4630be.

**Circuit.** One algebraic intermediate representation (AIR) contains all three SHA-512 blocks and the fixed-base
multiplication:
- 512 rows, 1,427 main columns, 528 fixed columns;
- 63 reflected signed windows (62 of width four, one of width three) with the accumulator in the prime-order
  subgroup;
- an endpoint check that forces the canonical abscissa and links its parity to the sign bit.

**Request binding.** A synthetic typed request is bound in the Fiat–Shamir transcript prefix. Its fields:
- relation `anza-root-to-commit-and-key/whir-boolean-radix4-words-direct-v1`;
- chain `[17;32]`, program `[18;32]`;
- old key = `pk`, nonce 7, expiry 12000, suite 65535;
- destination `[19;64]`.

**Verifier policy.** The verifier accepts only:
- a canonical key encoding (y < p);
- exactly this request for the supplied key;
- a proof that decodes without trailing bytes and is under 16 MiB.

## Protocol and parameters

**Polynomial commitment.** WHIR (Arnon, Chiesa, Fenzi and Yogev, ePrint 2024/1586) from the crates.io crate
`p3-whir` 0.8.0, with the four-file patch in `patches/`. The patched verifier reconstructs implied terminal opening
values, giving salted, openable and replayable openings.

**Proof system.** A Boolean-row sumcheck with a public linear form.
- Field and hashing: KoalaBear degree-eight extension; SHA-512 Merkle trees and transcript.
- Hiding: nine salt elements per leaf; masked sumcheck with mask length four.
- No proof of work.
- The transcript tag is `anza-root/boolean-row-sumcheck/radix4-words/sha512-nine-salts/v1`, together with the
  packed-layout schema.

**Command parameters** `129 2 4 mask=2`:

| Argument | Meaning |
|---|---|
| `129` | Requested security schedule in bits, the WHIR request parameter for one subprotocol |
| `2` | Starting log inverse rate (rate 1/4) |
| `4` | Folding factor 4 |
| `mask=2` | Mask log inverse rate |

## Build

Run these commands from `native/whir` with Rust 1.98.1, Cargo, Python 3.12+ and `patch`. The check reads the shared [public fixtures](../roots.jsonl). Use fresh directories for each run.

```sh
python3 -I build.py --work /tmp/whir-work --jobs 2 --download

```

`build.py` never writes into this directory. In the work directory it:
1. copies `Cargo.toml`, `Cargo.lock` and `src/`;
2. takes `p3-whir-0.8.0.crate` from the Cargo cache, or downloads it, and requires SHA-256
   `cc06f2c693397c13aab1b6cf4ac415bb340818a9438f915cc7b3d2431b8790d7` (the crates.io index checksum);
3. unpacks it, applies `patches/p3-whir-0.8.0.diff` and runs `cargo build --release --locked -j 2`;
4. writes `build.json` with the input and binary digests.

## Prove and verify

```sh
B=/tmp/whir-work/cargo-target/release/ed25519-pokos-whir
RAYON_NUM_THREADS=1 $B 129 2 4 1 mask=2 write=/tmp/whir-proof     # fixture 1..5; append `negative` for witness controls
mkdir /tmp/whir-verify && cp /tmp/whir-proof/public.bin /tmp/whir-proof/intent.bin /tmp/whir-proof/proof.bin /tmp/whir-verify/
(cd /tmp/whir-verify && RAYON_NUM_THREADS=1 $B 129 2 4 - verify=. mask=2)
```

**Prover output.** The prover prints one JSON record with timings, proof sizes and its control results, and writes
three files:

| File | Contents |
|---|---|
| `public.bin` | commitment ‖ key (96 bytes) |
| `intent.bin` | the request bytes |
| `proof.bin` | bincode with fixed-width integers |

**Verifier.** It reads only these three files and rebuilds the fixed table without the witness builder. Exit codes:

| Code | Meaning |
|---|---|
| 0 | accepted |
| 2 | proof rejected |
| 3 | request or key policy violated |
| 4 | malformed proof encoding |

**Prover controls.** Before writing, the prover checks that each of these is rejected:
- statement changes: the commitment, the key with and without a matching request, other fixtures' values, and the
  RFC 8032 key of the same 32 bytes;
- request changes: nonce, destination, relation and old key;
- proof-body changes: local and next opening values, a sumcheck message and the opening target.

With `negative` it also proves three invalid traces and checks that each fails: a SHA state bit, the root carrier at
row 40, and a derive block over a different root. These controls switch off the prover's honesty assertion. They are
spot checks of individual constraints, not exhaustive tests.

## Functional check

`check.py` runs one fixture end to end:

1. It proves the fixture.
2. It checks that the request bytes equal an independent Python encoding.
3. It verifies in a fresh directory that holds only the three files.
4. It verifies eight altered inputs, each in its own directory, and checks the exit codes:

| Change | Expected exit |
|---|---|
| Commitment byte | 2 |
| Key byte, with a matching request | 2 |
| Key byte, with the original request | 3 |
| Non-canonical key, y = p | 3 |
| Request nonce | 3 |
| Proof last byte | 2 or 4 |
| Proof middle byte | 2 or 4 |
| Trailing proof byte | 4 |

5. With `--reference-binary` it cross-verifies against another build: each binary verifies the other's fresh proof.

```sh
python3 -I check.py --binary $B --work /tmp/whir-check --fixture 1 --negative
```

## Correspondence with the paper

The paper's WHIR row reports:
- a median proof of 1,525,296 bytes;
- 3,797.6 ms for proving, excluding witness construction and setup;
- 34.5 ms for decoding and verifying in a fresh process, with public setup timed separately.

Each value is the median of 15 trials (five roots, three rounds) on one Apple M1 worker (`RAYON_NUM_THREADS=1`)
with the parameters above. Proof sizes vary slightly with the fresh randomness; the measured range was 1,511,280 to
1,531,888 bytes.

Changes from the measured code include
- comments and identifier names;
- two diagnostic strings, and the control name `intent_other_relation`;
- removal of a non-native SHA-512 branch, unused drivers and helper code.

The AIR, transcript, request encoding and proof format are unchanged. Cross-verification in both directions
confirms that the two builds speak the same protocol. This directory supports functional reproduction; it does not
repeat the timings.

## Limitations

- **Inputs.** The prover accepts only the five built-in fixtures, selected by index 1–5.
  - Root 1 is the upstream example root.
  - Roots 2–5 are RFC 8032 section 7.1 secret keys used as roots, so the derived keys differ from the RFC 8032
    public keys.
- **Request.** The request is synthetic and is not Anza's envelope format. An application needs its own request
  policy, replay protection and nonce handling.
- **Security.** The paper reports classical estimates. The value 129 is a request parameter for one WHIR
  subprotocol. Masking and salts are present, but neither end-to-end post-quantum knowledge soundness nor zero
  knowledge is claimed or proved here.
- **Scope.** The unpacked 2,219-column variant is not included.

## Provenance and licenses

| Part | Origin | License |
|---|---|---|
| `src/`, `build.py`, `check.py` | This project: the compact AIR and witness builder, the Boolean-row WHIR driver, the relation glue and the run driver | MIT |
| `patches/p3-whir-0.8.0.diff` | Changes to `p3-whir` 0.8.0 (Plonky3 contributors) | [MIT](patches/LICENSE-MIT.txt) OR [Apache-2.0](patches/LICENSE-APACHE.txt) |
| `p3-whir` 0.8.0 | crates.io, fetched at build time | MIT OR Apache-2.0, not included here |
| Other dependencies | crates.io, pinned in `Cargo.lock` (Plonky3 0.8.0 crates, sha2, bincode, serde, rand, num-bigint, …) | Their own licenses |
| ANZA fixture values | Outputs of Anza's experimental crate (anza-xyz/cryptography, revision 6b4630be), recomputed independently at run time | Data only; no Anza code is included |
| RFC 8032 test vectors | RFC 8032 section 7.1 | — |
