"""Summarize a fresh, complete five-layout Q144 run from run.py."""
import argparse
import json
from pathlib import Path
from statistics import median


def summarize(rows):
    groups, digests, relations = {}, set(), set()
    for row in rows:
        rel, arm = row["profile"].split("-fri-")
        key = (row["fixture"], row["round"])
        group = groups.setdefault(arm, {})
        digest = row["proof_sha256"]
        if rel not in ("rfc", "anza") or row["num_queries"] != 144 or row["verified"] is not True:
            raise ValueError("Expected verified Q144 observations")
        if key in group or digest in digests:
            raise ValueError("Duplicate observation or proof")
        relations.add(rel)
        group[key] = row
        digests.add(digest)
    arms = ["edwards-strong", "translated-strong", "strong", "edwards-packed-strong", "packed-strong"]
    if len(relations) != 1 or groups.keys() != set(arms):
        raise ValueError("Supply the five layouts of a single relation")
    keys = groups[arms[0]].keys()
    if any(g.keys() != keys for g in groups.values()):
        raise ValueError("Mismatched fixture and round sets")
    metrics = ["proof_bytes", "prove_ms", "verify_ms"]
    result = dict(relation=relations.pop(), pairs=len(keys), medians={}, paired_reduction_percent={})
    for arm, group in groups.items():
        result["medians"][arm] = {m: median(r[m] for r in group.values()) for m in metrics}
    for a, b in [(0, 1), (1, 2), (0, 2), (0, 3), (2, 4), (3, 4)]:
        base, new = groups[arms[a]], groups[arms[b]]
        result["paired_reduction_percent"][f"{arms[a]} to {arms[b]}"] = {
            m: round(median(100 * (1 - new[k][m] / base[k][m]) for k in keys), 2)
            for m in metrics
        }
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("observations", type=Path)
    with cli.parse_args().observations.open() as f:
        print(json.dumps(summarize(map(json.loads, f)), indent=2))
