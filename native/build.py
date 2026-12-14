#!/usr/bin/env python3
"""Build native research profiles from locked public dependencies."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", choices=["all", "plonky3", "binius", "whir"], default="all", nargs="?")
    parser.add_argument("--build", type=Path, default=HERE / "build")
    parser.add_argument("--offline", action="store_true", help="use only cached packages and revisions")
    parser.add_argument("--jobs", default=2, type=int)
    args = parser.parse_args()
    base = args.build.resolve()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    names = ("plonky3", "binius", "whir") if args.backend == "all" else (args.backend,)
    for name in names:
        work = base / name
        source = HERE / name
        if work == source or work in source.parents:
            parser.error("Choose a build directory separate from the sources")
        if name == "whir":
            cmd = [sys.executable, "-IB", "build.py", "--work", work, "--jobs", str(args.jobs),
                   "--offline" if args.offline else "--download"]
            subprocess.run(cmd, cwd=source, check=True)
        else:
            cmd = ["cargo", "build", "--bins", "--locked", "--release", "-j", str(args.jobs)]
            if args.offline:
                cmd.append("--offline")
            env = dict(os.environ, CARGO_TARGET_DIR=str(work), CARGO_INCREMENTAL="0",
                       RUSTFLAGS="-C target-cpu=native")
            subprocess.run(cmd, cwd=source, env=env, check=True)


if __name__ == "__main__":
    main()
