# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Recompute PTX timings and compare the same signals on the host CPU."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles

from paired import summary
from report import read

TIMED = {4**i for i in range(2, 11)}


def references(single, large, gpu):
    env = gpu["environment"]
    keys = ("O3_ns", "single-scalar_ns", "single_ns", "fftw_ns", "rustfft_ns")
    rows = {}
    artifacts = None
    for path, lengths in ((single, {2**m for m in range(1, 17)}),
                          (large, {65536, 262144, 1048576})):
        if path is None:
            continue
        cpu, = [r for r in read(path, "cases") if r["environment"]["cpu"] == env["cpu"]
                and r["environment"]["architecture"] == env["arch"]]
        host = cpu["environment"]
        if host["level"] != "single":
            raise ValueError("expected a single-transform comparison")
        identity = (cpu["modules"], host["O3"], host["library"], host["fftw"], host["cargo"])
        if artifacts is not None and artifacts != identity:
            raise ValueError("different Wasm modules or reference libraries")
        artifacts = identity
        for case in gpu["cases"]:
            n, hashes = case["n"], case["hashes"]
            if n in lengths and cpu["cases"][f"fft-{n}"]["hashes"][:2] != [
                    hashes["input"], hashes["result"]]:
                raise ValueError(f"different input or expected output for {n}")
        forward = {r["case"]: {k: r[k] for k in keys} for r in summary(cpu)
                   if r["case"].startswith("fft-")}
        if forward.keys() != {f"fft-{n}" for n in lengths & TIMED}:
            raise ValueError("incomplete CPU timings")
        rows.update(forward)
    return rows


def times(case):
    n, calls, rounds = case["n"], case["calls"], case["rounds"]
    labels = ("jit", "cubin", "control")
    modes = ("full", "resident")
    keys = [f"{label}_{mode}" for label in labels for mode in modes]
    if len(rounds) != 12 or any(set(r) != set(keys) for r in rounds):
        raise ValueError(f"incomplete rounds for {n}")
    for i in range(len(keys)):
        if any(sum(list(r)[i] == k for r in rounds) != 2 for k in keys):
            raise ValueError(f"unbalanced order for {n}")
    row = {}
    for key in keys:
        values = [r[key]["batch_ns"] for r in rounds]
        value = median(values) / calls
        if value != case["median_ns"][key] or min(values) <= 0:
            raise ValueError(f"wrong time for {key} at {n}")
        row[f"{key}_ns"] = round(value, 3)
    for mode, field in zip(modes, ("packing_ns", "event_ns"), strict=True):
        key = f"cubin_{mode}"
        row[field] = round(median(r[key][field] for r in rounds) / calls, 3)
        lower, _, upper = quantiles([r[key]["batch_ns"] for r in rounds], n=4, method="inclusive")
        row[f"{mode}_q25_ns"] = round(lower / calls, 3)
        row[f"{mode}_q75_ns"] = round(upper / calls, 3)
        for label in ("jit", "control"):
            delta = [100 * (r[f"{label}_{mode}"]["batch_ns"] / r[key]["batch_ns"] - 1)
                     for r in rounds]
            row[f"{label}_{mode}_pct"] = round(median(delta), 3)
    return row


def rows(report, single, large):
    if report["environment"]["dirty"]:
        raise ValueError("measurements require a clean tree")
    if [r["n"] for r in report["cases"]] != [2**m for m in range(21)]:
        raise ValueError("incomplete stage tests")
    ref = references(single, large, report)
    for case in report["cases"]:
        n = case["n"]
        if n not in TIMED:
            continue
        row = {k: case[k] for k in ("n", "m", "calls", "blocks", "block", "plan_ns", "indices_ns",
                                    "setup_ns", "context_ns", "device_bytes", "pinned_bytes",
                                    "peak_kib", "process_ns")}
        for label in ("jit", "cubin"):
            row.update({f"{label}_{k}": v for k, v in case[label].items()})
        row.update(times(case))
        row.update(ref.get(f"fft-{n}", {}))
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--single", type=Path)
    parser.add_argument("--large", type=Path)
    parser.add_argument("--csv", type=Path, required=True)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    record, = read(args.input, "cases")
    table = list(rows(record, args.single, args.large))
    fields = dict.fromkeys(key for row in table for key in row)
    with args.csv.open("w") as dest:
        writer = csv.DictWriter(dest, fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(table)
    if args.archive:
        args.archive.write_bytes(gzip.compress(json.dumps(record).encode(), mtime=0))


if __name__ == "__main__":
    main()
