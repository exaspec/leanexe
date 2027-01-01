# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Summarize repeated measurements of register loops or single transforms."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles

from report import read


def duration(sample):
    return sum(sample.get(k, 0) for k in ("batch_ns", "pack_ns", "unpack_ns", "reset_ns"))


def check_layout(name, row):
    n = row["n"]
    if not row["single"] or name != f'{row["action"]}-{n}':
        raise ValueError(f"wrong FFT input for {name}")
    width = n // 2
    m = width.bit_length() - 1
    swaps = (width - 2**((m+1)//2)) // 2
    stop = 64 + 16*n + 16*(width//2) + 8*swaps + 8*n
    if row["swaps"] != swaps or row["stop"] != stop:
        raise ValueError(f"wrong FFT plan length for {name}")
    memory = (stop+65535)//65536 * 65536
    for key in ("single", "single-scalar", "control"):
        groups = row["runs"] if key == "control" else [row["tests"], *row["runs"]]
        if any(group[key]["memory_bytes"] != memory for group in groups):
            raise ValueError(f"wrong linear memory for {key} at {name}")


def workload(report):
    cases = report["cases"]
    env = report["environment"]
    if env.get("level") == "single":
        if set(cases) == {"fft-65536", "fft-262144", "fft-1048576"}:
            timed = set(cases)
        else:
            expected = {f"{k}-{2**i}" for i in range(1, 17) for k in ("fft", "ifft", "round")}
            timed = {f"{k}-{4**i}" for i in range(2, 9) for k in ("fft", "ifft")}
            if set(cases) != expected:
                raise ValueError("incomplete transform tests")
        if {k for k, row in cases.items() if row["runs"]} != timed:
            raise ValueError("incomplete transform timings")
        for name, row in cases.items():
            check_layout(name, row)
        inputs = {k: (row["calls"], row["hashes"]) for k, row in cases.items()}
        return inputs, report["modules"], env["O3"]
    if set(cases) != {"0", "1", "16", "256", "4096", "65536", "1048576"}:
        raise ValueError("incomplete register timings")
    return {k: row["inputs"] for k, row in cases.items()}, report["checked"]["files"]["inputs.txt"]


def summary(report):
    env = report["environment"]
    if env["dirty"]:
        raise ValueError("measurements require a clean tree")
    fft = env.get("level") == "single"
    if fft:
        ref, alt, duplicate = "single-scalar", "single", "single-scalar"
        labels = ["O3", ref, alt, "control", "fftw", "rustfft"]
    else:
        ref, alt, duplicate = "compiled", "register", "register"
        labels = [ref, alt, "control", "c", "rust"]
    for name, case in report["cases"].items():
        runs = case["runs"]
        if fft and not runs:
            continue
        half = 2 * len(labels)
        if len(runs) != 2 * half or any(set(r) != set(labels) for r in runs):
            raise ValueError(f"wrong variants or round count for {name}")
        for block in (runs[:half], runs[half:]):
            for i in range(len(labels)):
                if any(sum(list(r)[i] == k for r in block) != 2 for k in labels):
                    raise ValueError(f"unbalanced order for {name}")
        calls = case["calls"] if fft else int(case["inputs"][0])
        row = dict(arch=env["architecture"], cpu=env["cpu"], case=name, calls=calls)
        for label in labels:
            samples = [r[label] for r in runs]
            time = median(map(duration, samples)) / calls
            if case["median_ns"][label] != time:
                raise ValueError(f"median mismatch for {name}, {label}")
            row[label + "_ns"] = round(time, 3)
        delta = [100 * (duration(r[alt]) / duration(r[ref]) - 1) for r in runs]
        control = [100 * (duration(r["control"]) / duration(r[duplicate]) - 1) for r in runs]
        q1, q2, q3 = quantiles(delta, n=4, method="inclusive")
        row.update(speedup=round(case["median_ns"][ref] / case["median_ns"][alt], 4),
                   q25_pct=round(q1, 3), change_pct=round(q2, 3), q75_pct=round(q3, 3),
                   first_pct=round(median(delta[:half]), 3), second_pct=round(median(delta[half:]), 3),
                   control_pct=round(median(control), 3))
        if fft:
            row.update(case["stats"], heap_bound=case["o3_limit"], plan_ns=case["plan_ns"],
                       memory_bytes=runs[0][alt]["memory_bytes"],
                       rustfft_scratch_bytes=runs[0]["rustfft"]["external_scratch"])
        for label in labels:
            for field in ("batch_ns", "pack_ns", "unpack_ns", "reset_ns", "init_ns", "compile_ns",
                          "table_ns", "plan_ns", "peak_kib", "process_ns"):
                if field in runs[0][label] and (field != "batch_ns" or fft):
                    div = calls if field in ("batch_ns", "pack_ns", "unpack_ns", "reset_ns") else 1
                    row[label + "_" + field] = round(median(r[label][field] for r in runs) / div, 3)
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--csv", type=Path, required=True)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    records = [r for path in args.inputs for r in read(path, "cases")]
    first = workload(records[0])
    if any(workload(r) != first for r in records[1:]):
        raise ValueError("measurements used different inputs or Wasm files")
    rows = [row for record in records for row in summary(record)]
    with args.csv.open("w") as dest:
        writer = csv.DictWriter(dest, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    if args.archive:
        args.archive.write_bytes(gzip.compress(json.dumps(records).encode(), mtime=0))


if __name__ == "__main__":
    main()
