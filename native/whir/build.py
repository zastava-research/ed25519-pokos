#!/usr/bin/env python3
"""Assemble and build the WHIR prover/verifier in a separate work directory.

    python3 -I build.py --work /path/to/work [--jobs 2] [--offline] [--download]

The source directory is never written. The work directory receives:
  crate/          Cargo.toml, Cargo.lock and src/ copied from here, plus crate/p3-whir
  crate/p3-whir   pristine p3-whir 0.8.0 from crates.io with patches/p3-whir-0.8.0.diff applied
  cargo-target/   Cargo's target directory
  build.json      digests of every input and of the built binary

The p3-whir archive is taken from the local Cargo cache ($CARGO_HOME/registry/cache) or, with
--download, from static.crates.io. Its SHA-256 must equal the crates.io index checksum below.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tarfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
CRATE = "p3-whir-0.8.0"
CRATE_SHA256 = "cc06f2c693397c13aab1b6cf4ac415bb340818a9438f915cc7b3d2431b8790d7"  # crates.io index cksum
CRATE_URL = "https://static.crates.io/crates/p3-whir/p3-whir-0.8.0.crate"
PATCH = HERE / "patches/p3-whir-0.8.0.diff"
BINARY = "ed25519-pokos-whir"


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def find_archive(work, download):
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for candidate in sorted((cargo_home / "registry/cache").glob(f"*/{CRATE}.crate")):
        if sha256(candidate) == CRATE_SHA256:
            return candidate
    if not download:
        raise SystemExit(f"{CRATE}.crate not in the Cargo cache; rerun with --download or run `cargo fetch` first")
    target = work / "downloads" / f"{CRATE}.crate"
    target.parent.mkdir(parents=True, exist_ok=True)
    urllib.request.urlretrieve(CRATE_URL, target)
    if sha256(target) != CRATE_SHA256:
        raise SystemExit("downloaded archive does not match the crates.io checksum")
    return target


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--jobs", default="2")
    cli.add_argument("--offline", action="store_true", help="pass --offline to cargo (all crates already cached)")
    cli.add_argument("--download", action="store_true", help="fetch the p3-whir archive from static.crates.io if needed")
    args = cli.parse_args()
    work = args.work.resolve()
    if work == HERE or HERE in work.parents:
        raise SystemExit("choose a work directory outside the source directory")
    if work.exists() and any(work.iterdir()):
        raise SystemExit("choose a fresh WHIR work directory")
    crate = work / "crate"
    (crate / "src").mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copy2(HERE / name, crate / name)
    for f in sorted((HERE / "src").glob("*.rs")):
        shutil.copy2(f, crate / "src" / f.name)

    archive = find_archive(work, args.download)
    unpack = work / "upstream"
    unpack.mkdir()
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(unpack, filter="data")
    shutil.move(str(unpack / CRATE), str(crate / "p3-whir"))
    shutil.rmtree(unpack)
    subprocess.run(["patch", "-p1", "--forward", "--batch", "-s", "-d", str(crate / "p3-whir"), "-i", str(PATCH)],
                   check=True)

    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "cargo-target"), CARGO_INCREMENTAL="0")
    env.pop("RUSTFLAGS", None)
    cmd = ["cargo", "build", "--release", "--locked", "-j", args.jobs] + (["--offline"] if args.offline else [])
    subprocess.run(cmd, cwd=crate, env=env, check=True)
    binary = work / "cargo-target/release" / BINARY
    record = {
        "binary": str(binary),
        "binary_sha256": sha256(binary),
        "p3_whir_archive_sha256": sha256(archive),
        "patch_sha256": sha256(PATCH),
        "sources": {str(p.relative_to(HERE)): sha256(p) for p in
                    [HERE / "Cargo.toml", HERE / "Cargo.lock", *sorted((HERE / "src").glob("*.rs"))]},
        "rustc": subprocess.run(["rustc", "--version"], capture_output=True, text=True).stdout.strip(),
        "cargo_command": " ".join(cmd),
    }
    (work / "build.json").write_text(json.dumps(record, indent=1) + "\n")
    print(json.dumps(record, indent=1))


if __name__ == "__main__":
    main()
