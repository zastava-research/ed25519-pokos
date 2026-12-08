"""Recompute the native committed-root comparison using only recorded observations."""
import json
import math
from pathlib import Path
import re
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
LAYOUTS = ("fri-edwards", "fri-translated", "fri-direct", "fri-packed")
OTHER = ("fri-strong", "fri-packed-strong", "binius-direct", "whir-packed")
EXPECTED = {(r, v) for r in range(1, 4) for v in range(1, 6)}
METRICS = ("proof_bytes", "prove_ms", "verify_ms")


def groups_from(lines):
    groups = {arm: {} for arm in LAYOUTS + OTHER}
    digests = set()
    for line in lines:
        row = json.loads(line)
        name = row["arm"]
        pair = row["round"], row["fixture"]
        if name not in groups or any(type(i) is not int for i in pair) or pair not in EXPECTED:
            raise ValueError(f"Unknown profile or trial: {name} {pair}")
        if pair in groups[name] or row["accepted"] is not True:
            raise ValueError(f"Duplicate or unverified observation: {name} {pair}")
        proof_hash = row["proof_sha256"]
        if not isinstance(proof_hash, str) or not re.fullmatch(r"[a-f0-9]{64}", proof_hash) or proof_hash in digests:
            raise ValueError(f"Invalid or duplicate proof digest: {name} {pair}")
        if type(row["proof_bytes"]) is not int or any(
            type(row[k]) not in (int, float) or not math.isfinite(row[k]) or row[k] <= 0
            for k in METRICS
        ):
            raise ValueError(f"Invalid proof size or timing: {name} {pair}")
        digests.add(proof_hash)
        groups[name][pair] = row
    for name, group in groups.items():
        missing = EXPECTED - group.keys()
        if missing:
            raise ValueError(f"Missing round/fixture in {name}: {sorted(missing)}")
    return groups


def main():
    groups = groups_from((ROOT / "measurements/anza.jsonl").read_text().splitlines())
    print("profile                 proof bytes   prove ms   verify ms")
    for name, group in groups.items():
        size, prove, verify = (median(r[k] for r in group.values()) for k in METRICS)
        print(f"{name:23s} {size:11,.0f} {prove:10.1f} {verify:11.1f}")

    print("\nMatched changes (% of before); lower values are smaller or faster")
    print("before              after                metric       median %      min %      max %   lower / pairs")
    comparisons = (*zip(LAYOUTS, LAYOUTS[1:]), (LAYOUTS[0], LAYOUTS[-1]), ("fri-strong", "fri-packed-strong"))
    for before, after in comparisons:
        for metric in METRICS:
            changes = [100 * (groups[after][p][metric] / groups[before][p][metric] - 1) for p in EXPECTED]
            smaller = sum(x < 0 for x in changes)
            print(f"{before:19s} {after:20s} {metric:11s} {median(changes):8.2f} "
                  f"{min(changes):10.1f} {max(changes):10.1f}   {smaller:2d} / {len(changes)}")


if __name__ == "__main__":
    main()
