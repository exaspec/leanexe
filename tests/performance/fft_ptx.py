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

from paired import summary, workload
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
        workload(cpu)
        host = cpu["environment"]
        if host["level"] != "single":
            raise ValueError("expected a single-transform comparison")
        if host["details"].get("midr_el1") != env["midr"]:
            raise ValueError("different CPU models")
        identity = (cpu["modules"], cpu["binaries"], host["host"], host["O3"], host["library"],
                    host["fftw"], host["cargo"])
        if artifacts is not None and artifacts != identity:
            raise ValueError("different Wasm modules, hosts, or reference libraries")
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


def times(case, prefixes):
    n, calls, rounds = case["n"], case["calls"], case["rounds"]
    labels = ("jit", "cubin", "control")
    modes = ("full", "resident")
    keys = [f"{p}{label}_{mode}" for p in prefixes for label in labels for mode in modes]
    if len(rounds) != 2*len(keys) or any(set(r) != set(keys) for r in rounds):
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
    for p in prefixes:
        for mode, field in zip(modes, ("packing_ns", "event_ns"), strict=True):
            key = f"{p}cubin_{mode}"
            row[p+field] = round(median(r[key][field] for r in rounds) / calls, 3)
            samples = [r[key]["batch_ns"] for r in rounds]
            lower, _, upper = quantiles(samples, n=4, method="inclusive")
            row[f"{p}{mode}_q25_ns"] = round(lower / calls, 3)
            row[f"{p}{mode}_q75_ns"] = round(upper / calls, 3)
            for label in ("jit", "control"):
                variant = f"{p}{label}_{mode}"
                delta = [100 * (r[variant]["batch_ns"] / r[key]["batch_ns"] - 1) for r in rounds]
                row[variant+"_pct"] = round(median(delta), 3)
            if p:
                delta = [100 * (r[key]["batch_ns"] / r[f"cubin_{mode}"]["batch_ns"] - 1)
                         for r in rounds]
                q1, q2, q3 = quantiles(delta, n=4, method="inclusive")
                for k, v in zip(("q25", "change", "q75"), (q1, q2, q3), strict=True):
                    row[f"{p}{mode}_{k}_pct"] = round(v, 3)
    return row


def rows(report, single, large):
    if report["environment"]["dirty"]:
        raise ValueError("measurements require a clean tree")
    if [r["n"] for r in report["cases"]] != [2**m for m in range(21)]:
        raise ValueError("incomplete stage tests")
    ref = references(single, large, report)
    prefixes = ("", "gather_") if "gather" in report["modules"] else ("",)
    for case in report["cases"]:
        n = case["n"]
        if "gather_" in prefixes and case["table_bytes"] != 8*(n//2):
            raise ValueError(f"incorrect index table size for {n}")
        if n not in TIMED:
            continue
        row = {k: case[k] for k in ("n", "m", "calls", "blocks", "block", "plan_ns", "indices_ns",
                                    "setup_ns", "context_ns", "device_bytes", "pinned_bytes",
                                    "peak_kib", "process_ns")}
        if "gather_" in prefixes:
            for field in ("lean_indices_ns", "table_setup_ns", "table_bytes"):
                row[field] = case[field]
        for p in prefixes:
            for label in ("jit", "cubin"):
                row.update({f"{p}{label}_{k}": v for k, v in case[p+label].items()})
        row.update(times(case, prefixes))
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
