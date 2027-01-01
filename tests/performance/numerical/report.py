# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Combine two-block measurements of the same verified files."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles


def elapsed(row, variant):
    return row[variant]["batch_ns"]


def change(rows, dest, src):
    return median(100 * (elapsed(r, dest) / elapsed(r, src) - 1) for r in rows)


def groups(case):
    rows = case["rows"]
    if len(rows) != 56:
        raise ValueError("expected two blocks of 28 rounds")
    if [list(row) for row in rows[:28]] != [list(row) for row in reversed(rows[28:])]:
        raise ValueError("second block differs from the reversed first block")
    return rows[:28], rows[28:]


def summarize(run):
    env = run["environment"]
    if env["dirty"] or run["blocks"] != 2:
        raise ValueError("expected a clean checkout and two blocks")
    modes = ["fresh", "resident", "reuse"]
    noise = max(abs(change(block, mode + "/control", mode + "/shared"))
                for case in run["results"] for block in groups(case) for mode in modes)
    for case in run["results"]:
        rows = case["rows"]
        for mode in modes:
            def samples(name, field):
                return [r[f"{mode}/{name}"][field] for r in rows]

            def ns(name, field="batch_ns"):
                return round(median(samples(name, field)) / case["calls"], 1)

            q1, _, q3 = quantiles(samples("shared", "batch_ns"), method="inclusive")
            src = "resident/shared" if mode == "reuse" else mode + "/reference"
            dst = mode + "/shared"
            a, b = [change(block, dst, src) for block in groups(case)]
            gain = median(elapsed(row, src) / elapsed(row, dst) for row in rows)
            yield dict(arch=env["architecture"], cpu=env["cpu"], export=case["entry"], n=case["n"],
                       mode=mode, calls=case["calls"], baseline=src,
                       reference_ns="" if mode == "reuse" else ns("reference"),
                       shared_ns=ns("shared"), control_ns=ns("control"), c_ns=ns("c"), rust_ns=ns("rust"),
                       speedup=round(gain, 4), change_pct=round(change(rows, dst, src), 3),
                       first_pct=round(a, 3), second_pct=round(b, 3), control_pct=round(noise, 3),
                       repeatable=a*b > 0 and min(abs(a), abs(b)) > noise,
                       q25_ns=round(q1 / case["calls"], 1), q75_ns=round(q3 / case["calls"], 1),
                       placement_ns=ns("shared", "placement_ns"),
                       allocations=median(samples("shared", "allocations")),
                       memory_bytes=median(samples("shared", "memory_bytes")),
                       peak_kib=median(samples("shared", "peak_kib")),
                       process_ns=median(samples("shared", "process_ns")),
                       compile_ns=median(samples("shared", "compile_ns")),
                       init_ns=median(samples("shared", "init_ns")))


def identity(run):
    env = run["environment"]
    return (env["revision"], env["cases"], {k: v["sha256"] for k, v in run["proofs"].items()},
            [(r["entry"], r["n"], r["inputs"], r["calls"]) for r in run["results"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    runs = [json.loads(gzip.decompress(path.read_bytes())) for path in args.files]
    if any(identity(r) != identity(runs[0]) for r in runs):
        raise ValueError("source revision, proof inputs or benchmark inputs differ")
    rows = [row for run in runs for row in summarize(run)]
    with args.prefix.with_suffix(".csv").open("w") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    args.prefix.with_suffix(".json.gz").write_bytes(gzip.compress(json.dumps(runs).encode(), mtime=0))


if __name__ == "__main__":
    main()
