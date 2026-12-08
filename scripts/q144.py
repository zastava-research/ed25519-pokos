"""Reanalyse the separately matched native Q144 arithmetic experiments."""
import argparse
import json
import math
from pathlib import Path
import re
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
COHORTS = {
    "rfc8032": "measurements/rfc-q144-arithmetic.jsonl",
    "committed-root": "measurements/q144-arithmetic.jsonl",
}
ARMS = ("fri-edwards-strong", "fri-translated-strong", "fri-strong", "fri-packed-strong",
        "fri-edwards-packed-strong")
PAIRS = {(r, f) for r in range(1, 4) for f in range(1, 6)}
# Fixed columns differ because the committed-root relation also checks the root hashes.
# Tuple entries are (main columns, RFC fixed columns, committed-root fixed columns).
GEOMETRY = {
    "fri-edwards-strong": (2860, 778, 784), "fri-edwards-packed-strong": (1875, 778, 784),
    "fri-translated-strong": (2219, 522, 528), "fri-strong": (2219, 522, 528),
    "fri-packed-strong": (1427, 522, 528),
}
KEY_METRICS = ("proof_bytes", "prove_ms", "verify_ms")
PHASES = ("witness_ms", "setup_ms", "prove_ms", "decode_ms", "verify_ms")
HASH = re.compile(r"[a-f0-9]{64}")
CONTROLS = {
    "rfc8032": {"y_bit0_flip", "sign_flip", "other_rfc_key"},
    "committed-root": {"derive_root_bitflip", "derive_root_truncated", "intent_destination_changed",
                       "intent_nonce_plus1", "other_fixture_commitment", "other_fixture_key",
                       "sk_seed_truncated", "tampered_root_carrier_row40", "wrong_commit_label",
                       "wrong_commitment_byte", "wrong_derive_label", "wrong_old_key_byte"},
}


def groups_from(rows, relation):
    if relation not in COHORTS:
        raise ValueError(f"Unknown proof relation: {relation}")
    groups = {name: {} for name in ARMS}
    digests = set()
    binaries = {}
    positions = set(range(1, len(ARMS) + 1))
    for row in rows:
        arm = row["arm"]
        pair = row["round"], row["fixture"]
        if row["relation"] != relation or arm not in groups:
            raise ValueError(f"Unexpected Q144 relation or circuit: {row['relation']} {arm}")
        if any(type(n) is not int for n in pair) or pair not in PAIRS or pair in groups[arm]:
            raise ValueError(f"Invalid or duplicate Q144 trial: {arm} {pair}")
        if type(row["position"]) is not int or row["position"] not in positions:
            raise ValueError(f"Invalid interleaving position: {arm} {pair}")
        binary = row["binary_sha256"]
        if not isinstance(binary, str) or not HASH.fullmatch(binary) or binaries.setdefault(arm, binary) != binary:
            raise ValueError(f"Invalid or changing binary for {arm}")
        controls = row["rejections"]
        if (row["accepted"] is not True or row["fixture_matches"] is not True
                or not isinstance(controls, list) or not controls
                or set(controls) != CONTROLS[relation] or len(controls) != len(CONTROLS[relation])
                or type(row["rejections_checked"]) is not int or row["rejections_checked"] != len(controls)):
            raise ValueError(f"Acceptance or control failure: {arm} {pair}")
        main, rfc_fixed, committed_fixed = GEOMETRY[arm]
        if (row["main_columns"], row["fixed_columns"]) != (main, rfc_fixed if relation == "rfc8032" else committed_fixed):
            raise ValueError(f"Incorrect fixed or main trace width: {relation} {arm}")
        shape = (row["trace_rows"], row["public_values"])
        if shape != (512, 32 if relation == "rfc8032" else 96):
            raise ValueError(f"Incorrect row or public-input count in {relation}: {arm} {pair}")
        if relation == "rfc8032" and row["vk_recomputed"] is not True:
            raise ValueError(f"RFC public verifier key did not match in {arm} {pair}")
        digest = row["proof_sha256"]
        if not isinstance(digest, str) or not HASH.fullmatch(digest) or digest in digests:
            raise ValueError(f"Invalid or duplicate proof digest: {arm} {pair}")
        for key in ("proof_bytes", "main_columns", "fixed_columns", "trace_rows", "public_values", "peak_rss_bytes"):
            if type(row[key]) is not int or row[key] <= 0:
                raise ValueError(f"Invalid positive integer for {key}: {arm} {pair}")
        for key in (*PHASES, "load_1m") + (("encode_ms",) if relation == "rfc8032" else ()):
            value = row[key]
            if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
                raise ValueError(f"Invalid {key}: {arm} {pair}")
        if not row["prove_ms"] or not row["verify_ms"]:
            raise ValueError(f"Invalid proving or verification time: {arm} {pair}")
        digests.add(digest)
        groups[arm][pair] = row
    for name, group in groups.items():
        if group.keys() != PAIRS:
            raise ValueError(f"Missing Q144 trials for {name}: {sorted(PAIRS - group.keys())}")
        for round_id in (1, 2, 3):
            if {r["position"] for r in group.values() if r["round"] == round_id} != positions:
                raise ValueError(f"Unbalanced interleaving positions: {name}, round {round_id}")
    for pair in PAIRS:
        if {group[pair]["position"] for group in groups.values()} != positions:
            raise ValueError(f"Duplicate interleaving position in fixture block: {pair}")
    if len(set(binaries.values())) != len(ARMS):
        raise ValueError("Q144 circuit profiles share a binary digest")
    return groups


def contrasts(groups):
    edwards, coset, direct, packed, packed_edwards = ARMS
    choices = ((edwards, coset), (coset, direct), (edwards, direct), (direct, packed),
               (edwards, packed_edwards), (packed_edwards, packed), (edwards, packed))
    for before, after in choices:
        for key in KEY_METRICS:
            deltas = [100 * (groups[after][pair][key] / groups[before][pair][key] - 1) for pair in PAIRS]
            yield before, after, key, min(deltas), median(deltas), max(deltas), sum(x < 0 for x in deltas)


def report(relation, groups):
    loads = [r["load_1m"] for group in groups.values() for r in group.values()]
    print(f"Q144 {relation} across 15 measurements per layout")
    print(f"One-minute system load ranged from {min(loads):.2f} to {max(loads):.2f} (median {median(loads):.2f})")
    print("Per-layout medians")
    print("layout                        rows  main fixed   proof bytes   witness ms   setup ms   prove ms   encode ms   decode ms   verify ms   peak MiB")
    for name, group in groups.items():
        row = next(iter(group.values()))
        size, witness, setup, prove, decode, verify, rss = (
            median(r[k] for r in group.values()) for k in ("proof_bytes", *PHASES, "peak_rss_bytes")
        )
        encode = f"{median(r['encode_ms'] for r in group.values()):.2f}" if relation == "rfc8032" else "n/a"
        print(f"{name:28s} {row['trace_rows']:5d} {row['main_columns']:5d} {row['fixed_columns']:5d} {size:13,.0f} "
              f"{witness:12.2f} {setup:10.2f} {prove:10.2f} {encode:>11s} {decode:11.2f} {verify:11.2f} {rss / 2**20:10.2f}")
    print("\nMatched changes (% of before), paired by round and fixture within this relation")
    print("before                    after                     metric          min %   median %    max %   lower / pairs")
    for before, after, metric, low, mid, high, smaller in contrasts(groups):
        print(f"{before:25s} {after:25s} {metric:11s} {low:8.2f} {mid:10.2f} {high:8.2f}   {smaller:2d} / {len(PAIRS)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relation", choices=COHORTS, help="show only the selected proof relation")
    selected = parser.parse_args().relation
    for relation in ((selected,) if selected else COHORTS):
        path = ROOT / COHORTS[relation]
        report(relation, groups_from([json.loads(line) for line in path.read_text().splitlines()], relation))
