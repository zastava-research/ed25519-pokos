#!/usr/bin/env python3
"""Run the Ed25519 native profiles on published test vectors. Print JSON Lines."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
Q = runpy.run_path(str(HERE.parent / "scripts/q144.py"))
ROOTS = [json.loads(line) for line in (HERE / "roots.jsonl").read_text().splitlines()]
# Public RFC 8032 section 7.1 examples, in the order TEST 1, 2, 3, 1024, SHA(abc).
RFC = [
    ("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
     "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"),
    ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
     "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"),
    ("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
     "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"),
    ("f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5",
     "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e"),
    ("833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
     "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf"),
]
BIN = {"root": 5, "root-coset": 5, "rfc": 4, "rfc-coset": 4, "rfc-unsigned": 4, "digest-coset": 5}
GROUPS = {
    "rfc-q144": ["rfc-" + arm for arm in Q["ARMS"]],
    "root-q144": ["anza-" + arm for arm in Q["ARMS"]],
    "root-q32": ["anza-fri-" + arm for arm in ("edwards", "translated", "direct", "packed")],
    "digits": ["rfc-digit-signed", "rfc-digit-unsigned"],
    "binius": ["binius-" + arm for arm in BIN],
}
PROFILES = sum(GROUPS.values(), [])
GROUPS["packed"] = [p for p in PROFILES if p.startswith("rfc-") and "packed" in p]
GROUPS["plonky3"] = [p for p in PROFILES if not p.startswith("binius-")]
GROUPS["all"] = PROFILES + ["whir"]
GROUPS["whir"] = ["whir"]


def require(condition, label):
    if not condition:
        raise ValueError(label)


def run(cmd, cwd, reject=False):
    p = subprocess.run(cmd, cwd=cwd, env=dict(os.environ, RAYON_NUM_THREADS="1"),
                       capture_output=True, text=True)
    if reject:
        require(p.returncode == 1 and "verification failure" in p.stderr,
                "expected a Binius64 verification failure, got " + p.stderr[-300:])
        return
    if p.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} exited with {p.returncode}\n{p.stderr[-1200:]}")
    return p.stdout.strip()


def check_fri(row, profile, i):
    root = profile.startswith("anza-")
    q144 = profile.endswith("strong")
    arm = profile.split("-", 1)[1]
    shapes = Q["GEOMETRY"]
    main, rfc_cols, root_cols = shapes[arm if q144 else {
        "fri-direct": "fri-strong", "fri-packed": "fri-packed-strong",
        "fri-translated": "fri-translated-strong", "fri-edwards": "fri-edwards-strong",
    }[arm]]
    expect = dict(input=f"anza_vector{i}" if root else f"rfc{i}", rows=512, width=main,
                  preprocessed_width=root_cols if root else rfc_cols, public_values=96 if root else 32,
                  num_queries=144 if q144 else 32, log_blowup=4 if q144 else 3,
                  commit_pow_bits=0 if q144 else 16, query_pow_bits=0 if q144 else 16,
                  random_codewords=8 if q144 else 4)
    for k, v in expect.items():
        require(row[k] == v, f"{profile} {k} expected {v}, got {row[k]}")
    for k in ("native_key_matches", "fixture_matches", "honest_verified", "all_rejected"):
        require(row[k] is True, k)
    names = Q["CONTROLS"]["committed-root" if root else "rfc8032"]
    require(row["rejections"] == dict.fromkeys(names, True), "negative controls")


def trial(profile, i, epoch, directory, args):
    if profile == "whir":
        exe = (args.build / "whir/cargo-target/release/ed25519-pokos-whir").resolve()
        cmd = [sys.executable, "-IB", HERE / "whir/check.py", "--binary", exe,
               "--work", directory.resolve(), "--fixture", str(i), "--negative"]
        row = json.loads(run(cmd, HERE))
        require(row["all_ok"], "WHIR controls")
        checks = row["public_verifier"]
        info = dict(profile="whir", fixture=i, round=epoch, proof_bytes=row["proof_bytes"],
                    proof_sha256=hashlib.sha256((directory / "prove/proof.bin").read_bytes()).hexdigest(),
                    public_bytes=96, verified=True, prove_ms=row["prove_ms"],
                    witness_and_table_ms=row["witness_and_table_ms"],
                    decode_and_verify_ms=checks["honest"]["decode_and_verify_ms"],
                    rejected=sorted(set(checks)-{"honest"}), prover_controls=row["prover_controls"])
        print(json.dumps(info, sort_keys=True, allow_nan=False), flush=True)
        return
    source, public = directory / "prover", directory / "verifier"
    source.mkdir(parents=True)
    public.mkdir()
    seed_hex, key = RFC[i-1]
    root = ROOTS[i-1]
    binius = profile.startswith("binius-")
    digit = profile.startswith("rfc-digit-")
    backend = "binius" if binius else "plonky3"
    binary = "ed25519-binius" if binius else profile
    exe = (args.build / backend / "release" / binary).resolve()
    data = bytes.fromhex(key)
    if profile.startswith(("anza-", "binius-root")):
        data = bytes.fromhex(root["commitment"] + root["public_key"])
    if profile == "binius-digest-coset":
        data = bytes(32) + hashlib.sha512(bytes(32) + bytes.fromhex(seed_hex)).digest() + data
    if binius:
        task = profile.removeprefix("binius-")
        cmd = [exe, task, str(args.width or BIN[task])]
        prove, verify = [*cmd, "prove", str(i)], [*cmd, "verify"]
    elif digit:
        fields = [str(epoch), key, "proof.bin"]
        prove, verify = [exe, "prove", *fields, seed_hex], [exe, "verify", *fields]
    else:
        prove = [exe, ("anza" if profile.startswith("anza-") else "rfc") + str(i)]
        verify = [exe, "--verify"]

    row = json.loads(run(prove, source))
    wire = (source / "proof.bin").read_bytes()
    require(len(wire) == row.get("proof_bytes", row.get("proof_bytes_bincode")), "proof length")
    (public / "proof.bin").write_bytes(wire)
    (public / "public.bin").write_bytes(data)
    if binius:
        require((source / "public.bin").read_bytes() == data and row["verified"], "Binius64 fixture")
        require(json.loads(run(verify, public))["verified"], "public verification")
        bad = directory / "changed"
        bad.mkdir()
        (bad / "proof.bin").write_bytes(wire)
        (bad / "public.bin").write_bytes(bytes([data[0] ^ 1]) + data[1:])
        run(verify, bad, reject=True)
        controls = ["changed_first_public_byte"]
    elif digit:
        result = json.loads(run(verify, public))
        require(result["accepted"] and result["serialized_sha256"] == hashlib.sha256(wire).hexdigest(),
                "digit replay")
        controls = [k for k in result if k.endswith("_rejected")]
        require(len(controls) >= 8 and all(result[k] for k in controls), "digit controls")
        row["verify_ms"] = result["verify_ms"]
        row["decode_ms"] = result["deserialize_ms"]
    else:
        check_fri(row, profile, i)
        require(run(verify, public).startswith("verified public inputs and rejected changed"), "public replay")
        controls = sorted(row["rejections"])
    record = dict(profile=profile, fixture=i, round=epoch, proof_bytes=len(wire),
                  proof_sha256=hashlib.sha256(wire).hexdigest(), verified=True,
                  public_bytes=len(data), rejected=controls)
    record.update({k: v for k, v in row.items() if k.endswith("_ms") or k in
                   ("width", "rows", "preprocessed_width", "num_queries", "imul", "and", "bmul")})
    print(json.dumps(record, sort_keys=True, allow_nan=False), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=sorted(list(GROUPS) + PROFILES))
    parser.add_argument("--build", type=Path, default=HERE / "build")
    parser.add_argument("--fixture", default="1", choices=list("12345")+["all"])
    parser.add_argument("--rounds", default=1, type=int)
    parser.add_argument("--width", type=int, choices=range(3, 7), help="one Binius64 RFC profile only")
    parser.add_argument("--save", type=Path, help="retain proof and public files under a new directory")
    args = parser.parse_args()
    require(args.rounds >= 1, "rounds must be positive")
    require(not args.width or args.profile.startswith("binius-rfc"), "width requires a single Binius RFC arm")
    if args.save:
        args.save.mkdir(parents=True)
    arms = GROUPS.get(args.profile, [args.profile])
    fixtures = range(1, 6) if args.fixture == "all" else [int(args.fixture)]
    with tempfile.TemporaryDirectory() as tmp:
        base = args.save or Path(tmp)
        for epoch in range(1, args.rounds+1):
            for i in fixtures:
                offset = (epoch+i-2) % len(arms)
                order = arms[offset:] + arms[:offset]
                for arm in order:
                    trial(arm, i, epoch, base / f"{epoch}-{i}-{arm}", args)


if __name__ == "__main__":
    main()
