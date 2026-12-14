#!/usr/bin/env python3
"""Proof round trip and rejection checks for the built binary (functional check, not a benchmark).

    python3 -I check.py --binary WORK/cargo-target/release/ed25519-pokos-whir --work WORK/check \
        [--fixture 1] [--negative] [--reference-binary OTHER]

1. Prove one fixture with the measured parameters (129 2 4 mask=2) and write public.bin, intent.bin, proof.bin.
2. Verify in a fresh process whose directory holds only those three files (expect exit 0).
3. Change one public input, the request or the proof at a time, each in its own fresh directory, and
   expect the documented exit code: 2 proof rejected, 3 request or key policy, 4 decode.
4. With --reference-binary, cross-verify: each binary verifies the other's fresh proof.
The prover's own statement and proof-body controls (and witness controls with --negative) must all reject.
"""
import argparse
import json
import os
import struct
import subprocess
from pathlib import Path

PARAMS = ["129", "2", "4"]
MASK = "mask=2"
RELATION = b"anza-root-to-commit-and-key/whir-boolean-radix4-words-direct-v1"
P = 2**255 - 19


def intent(key, nonce=7, destination=bytes([19]) * 64, relation=RELATION):
    """Independent encoding of the synthetic request (must equal the prover's intent.bin)."""
    return (b"Zastava/Ed25519-PoKoS/migrate/v1\0" + struct.pack("<H", len(relation)) + relation
            + bytes([17]) * 32 + bytes([18]) * 32 + key + struct.pack("<QQH", nonce, 12000, 65535)
            + struct.pack("<I", len(destination)) + destination)


def run(cmd, cwd=None):
    env = dict(os.environ, RAYON_NUM_THREADS="1")
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, capture_output=True, text=True)
    line = next((l for l in reversed(r.stdout.splitlines()) if l.startswith("{")), "{}")
    return r.returncode, json.loads(line), r.stderr[-2000:]


def prove(binary, fixture, out, negative):
    cmd = [binary, *PARAMS, fixture, MASK, f"write={out}"] + (["negative"] if negative else [])
    code, rec, err = run(cmd)
    assert code == 0 and rec.get("all_rejected") is True, (code, err)
    return rec


def verify(binary, files, where, edit=None):
    """Copy only the three public files into a fresh directory, optionally edit them, and verify there."""
    where.mkdir(parents=True)
    data = {n: (files / n).read_bytes() for n in ("public.bin", "intent.bin", "proof.bin")}
    if edit:
        data = edit(dict(data))
    for n, b in data.items():
        (where / n).write_bytes(b)
    code, rec, _ = run([binary, *PARAMS, "-", "verify=.", MASK], cwd=where)
    return code, rec


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--binary", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--fixture", default="1", choices=list("12345"))
    cli.add_argument("--negative", action="store_true", help="also run the prover's witness controls")
    cli.add_argument("--reference-binary", type=Path)
    a = cli.parse_args()
    work = a.work.resolve()
    if not __debug__:
        raise SystemExit("Run without -O so all controls remain enabled")
    work.mkdir(parents=True, exist_ok=False)
    binary = a.binary.resolve()
    proofs = work / "prove"
    rec = prove(binary, a.fixture, proofs, a.negative)
    pub = (proofs / "public.bin").read_bytes()
    fixtures = Path(__file__).resolve().parents[1] / "roots.jsonl"
    fixture = json.loads(fixtures.read_text().splitlines()[int(a.fixture)-1])
    assert pub == bytes.fromhex(fixture["commitment"] + fixture["public_key"])
    key = pub[64:]
    assert (proofs / "intent.bin").read_bytes() == intent(key), "request encoding differs"
    report = {"fixture": a.fixture, "prove_ms": rec["prove_ms"], "witness_and_table_ms": rec["witness_and_table_ms"], "public_key": key.hex(), "proof_bytes": (proofs / "proof.bin").stat().st_size,
              "prover_controls": rec["rejections"], "prover_all_rejected": rec["all_rejected"]}

    def flip(name, i):
        def f(d):
            b = bytearray(d[name]); b[i] ^= 1; d[name] = bytes(b); return d
        return f

    def key_consistent(d):
        b = bytearray(d["public.bin"]); b[64] ^= 1; d["public.bin"] = bytes(b); d["intent.bin"] = intent(bytes(b[64:])); return d

    def noncanonical(d):
        y = (P).to_bytes(32, "little")  # y = p is not a canonical field element
        d["public.bin"] = d["public.bin"][:64] + y; d["intent.bin"] = intent(y); return d

    def other_nonce(d):
        d["intent.bin"] = intent(key, nonce=8); return d

    def trailing(d):
        d["proof.bin"] += b"\0"; return d

    cases = [
        ("honest", None, {0}),
        ("commitment_byte", flip("public.bin", 5), {2}),
        ("key_byte_with_matching_request", key_consistent, {2}),
        ("key_byte_with_original_request", flip("public.bin", 64), {3}),
        ("noncanonical_key_y_equals_p", noncanonical, {3}),
        ("request_nonce_plus1", other_nonce, {3}),
        ("proof_last_byte", flip("proof.bin", -1), {2, 4}),
        ("proof_middle_byte", flip("proof.bin", len((proofs / "proof.bin").read_bytes()) // 2), {2, 4}),
        ("proof_trailing_byte", trailing, {4}),
    ]
    results = {}
    for name, edit, expected in cases:
        code, out = verify(binary, proofs, work / "verify" / name, edit)
        results[name] = {"exit": code, "expected": sorted(expected), "ok": code in expected,
                         "decode_and_verify_ms": out.get("decode_and_verify_ms")}
    report["public_verifier"] = results
    if a.reference_binary:
        ref = a.reference_binary.resolve()
        ref_proofs = work / "reference-prove"
        prove(ref, a.fixture, ref_proofs, False)
        c1, _ = verify(binary, ref_proofs, work / "verify/reference-proof-by-release")
        c2, _ = verify(ref, proofs, work / "verify/release-proof-by-reference")
        report["cross_verification"] = {"reference_proof_by_release_verifier": c1, "release_proof_by_reference_verifier": c2}
    report["all_ok"] = (all(r["ok"] for r in results.values()) and rec["all_rejected"]
                        and all(v == 0 for v in report.get("cross_verification", {}).values()))
    print(json.dumps(report, indent=1))
    raise SystemExit(0 if report["all_ok"] else 1)


if __name__ == "__main__":
    main()
