"""Recalculate the paper's historical RFC 8032 results from neighboring JSONL files."""
import json
from pathlib import Path
from statistics import median

DATA = Path(__file__).resolve().parent
MIB = 1024**2


def load(name, count):
    rows = [json.loads(line) for line in (DATA / (name + ".jsonl")).read_text().splitlines()]
    equal(len(rows), count)
    return rows


def equal(value, expected):
    if value != expected:
        raise ValueError(f"Expected {expected!r}, found {value!r}")


def select(rows, **fields):
    return [row for row in rows if all(row[k] == v for k, v in fields.items())]


def med(rows, key):
    return median(row[key] for row in rows)


def paired_bytes(rows, first, second, n):
    def index(arm):
        values = {(r["trial"], r["fixture"]): r["proof_bytes"] for r in select(rows, arm=arm)}
        equal(len(values), n)
        equal(len(select(rows, arm=arm)), n)
        return values
    a, b = index(first), index(second)
    equal(a.keys(), b.keys())
    return [a[key] - b[key] for key in a]


def main():
    matrix = load("matrix", 16)
    basis = load("basis", 150)
    edwards = load("edwards", 60)
    unsigned = load("unsigned", 54)
    padding = load("padding", 8)
    summaries = {}
    for arm, expected in {
        "extended-edwards": [354576, 649.8, 324.9, 1025],
        "coset": [350240, 467.1, 283.4, 803],
    }.items():
        group = select(matrix, arm=arm)
        equal(sorted(r["trial"] for r in group), list(range(1, 9)))
        observed = [int(med(group, "proof_bytes")), round(med(group, "prove_ms"), 1),
                    round(med(group, "verify_ms"), 1), round(med(group, "peak_rss_bytes") / MIB)]
        equal(observed, expected)
        summaries["matrix_" + arm] = observed
    for host, direct_delta, edwards_delta in [("M1", 2112, 570432), ("EPYC", 2560, 565952)]:
        group = select(basis, host=host, backend="plonky3-fri")
        basis_observed = median(paired_bytes(group, "direct", "coset", 15))
        edwards_observed = median(paired_bytes(select(edwards, host=host), "complete-edwards", "coset", 15))
        equal((basis_observed, edwards_observed), (direct_delta, edwards_delta))
        equal({(r["rows"], r["main_columns"], r["constraints"]) for r in group}, {(512, 2219, 6715)})
        summaries["paired_bytes_" + host] = [basis_observed, edwards_observed]
        bin_rows = select(basis, host=host, backend="binius64")
        for width, size in [(3, 350576), (4, 350208), (5, 350240)]:
            group = select(bin_rows, window_bits=width)
            count = 5 if host == "M1" else 10
            equal(paired_bytes(group, "direct", "coset", count), [0] * count)
            equal({r["proof_bytes"] for r in group}, {size})
        for arm, and_ops in (("coset", 14048), ("direct", 14044)):
            equal({(r["imul"], r["and"]) for r in select(bin_rows, arm=arm, window_bits=4)},
                  {(3637, and_ops)})
    primary = [r for r in select(unsigned, window_bits=4) if r["fixture"] != "zero-heavy"]
    expected = {
        ("binius64", "signed"): (5, 350208, 2401, 590, 796),
        ("binius64", "unsigned"): (5, 350240, 2461, 678, 788),
        ("plonky3-fri", "signed"): (6, 2426729, 704, 20.72, 222),
        ("plonky3-fri", "unsigned"): (6, 2699625, 741, 22.43, 254),
    }
    for (backend, arm), exp in expected.items():
        group = select(primary, backend=backend, arm=arm)
        precision = 2 if backend == "plonky3-fri" else 0
        observed = (len(group), int(med(group, "proof_bytes")), round(med(group, "prove_ms")),
                    round(med(group, "public_verify_ms"), precision), round(med(group, "peak_rss_bytes") / MIB))
        equal(observed, exp)
        summaries["unsigned_" + backend + "_" + arm] = observed
    fri = select(primary, backend="plonky3-fri")
    diffs = paired_bytes(fri, "unsigned", "signed", 6)
    equal(median(diffs), 274816)
    equal(min(diffs) > 0, True)
    for arm, and_count, bmul, fixed, constraints in (
        ("signed", 14044, 3748, 524, 6715), ("unsigned", 13918, 7496, 972, 6706)
    ):
        group = select(primary, backend="binius64", arm=arm)
        equal({(r["imul"], r["and"], r["bmul"]) for r in group}, {(3637, and_count, bmul)})
        equal({(r["fixed_columns"], r["constraints"]) for r in select(fri, arm=arm)}, {(fixed, constraints)})
    by_width = select(unsigned, backend="binius64")
    changed = [w for w in range(3, 7) if
               {r["padded_words"] for r in select(by_width, window_bits=w, arm="signed")} !=
               {r["padded_words"] for r in select(by_width, window_bits=w, arm="unsigned")}]
    equal(changed, [3, 6])
    synthetic = select(unsigned, backend="plonky3-fri", fixture="zero-heavy", arm="unsigned")
    equal([r["zero_digits"] for r in synthetic], [16])
    for arm, coordinates in (("old", 116), ("candidate", 117)):
        group = select(padding, arm=arm)
        equal(sorted(r["trial"] for r in group), [1, 2, 3, 4])
        for r in group:
            equal((r["proof_bytes"], r["fri_queries"], r["public_accepted"]), (350208, 116, True))
            equal([(x["log_words"], x["pad_coordinates"], x["zk"]) for x in r["rounds"]],
                  [(length, coordinates, True) for length in (15, 17, 17)])
    summaries.update(ordinary_unsigned_minus_signed_median_bytes=median(diffs),
                     unsigned_padding_boundary_widths=changed, rows=288)
    print(json.dumps(summaries, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
