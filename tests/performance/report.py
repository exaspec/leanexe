# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Summarize paired execution, validation, or compilation times and archive the original records."""

import argparse
import csv
import gzip
import json
from pathlib import Path
from statistics import median, quantiles
import sys

from compile import summarize


def read(path, kind):
    if path.is_dir():
        pattern = {"modules": "compile-*.json.gz", "validation": "validate-*.json.gz", "cases": "*.json"}
        for file in sorted(path.glob(pattern[kind])):
            yield from read(file, kind)
        return
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as file:
        data = json.load(file)
    for report in data if isinstance(data, list) else [data]:
        if kind not in report:
            raise ValueError(f"{path}: wrong measurement type")
        yield report


def module_summary(records, kind):
    writer = None
    for report in records:
        env = report["environment"]
        for name, data in report[kind].items():
            row = dict(machine=env["architecture"], cpu=env["cpu"], start=env["start"], level=env["level"])
            row.update(summarize(name, env["level"], **data))
            if writer is None:
                writer = csv.DictWriter(sys.stdout, row.keys(), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)


def summary(writer, report):
    env = report["environment"]
    for key, case in report["cases"].items():
        runs = case["runs"]
        base = next(iter(case["counters"]))
        for label in sorted(runs[0]):
            times = [r[label]["batch_ns"] / case["calls"] for r in runs]
            delta = [100 * (r[label]["batch_ns"] / r[base]["batch_ns"] - 1) for r in runs]
            quartiles = quantiles(delta, n=4, method="inclusive")
            row = [env["architecture"], env["cpu"], env["start"], env["level"], key, base, label,
                   len(runs), round(median(times)), *(round(v, 3) for v in quartiles)]
            for metric in ("init_ns", "process_ns", "peak_kib", "preemptions", "minor_faults"):
                row.append(median(r[label][metric] for r in runs) if metric in runs[0][label] else "")
            counts = case["counters"].get(label, {})
            writer.writerow([*row, counts.get("allocations", ""), counts.get("frees", "")])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, nargs="+")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compile", dest="kind", action="store_const", const="modules", help="summarize compilation")
    mode.add_argument("--validate", dest="kind", action="store_const", const="validation", help="summarize validation")
    parser.set_defaults(kind="cases")
    parser.add_argument("--archive", type=Path, help="write all raw records as a gzip-compressed JSON array")
    args = parser.parse_args()
    records = [report for path in args.reports for report in read(path, args.kind)]
    if not records:
        parser.error("no reports found")
    if args.kind != "cases":
        module_summary(records, args.kind)
    else:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["machine", "cpu", "start", "level", "case", "base", "variant", "pairs",
                         "ns_per_call", "change_p25_pct", "change_p50_pct", "change_p75_pct", "init_ns",
                         "process_ns", "peak_kib", "preemptions", "minor_faults", "allocations", "frees"])
        for record in records:
            summary(writer, record)
    if args.archive:
        with args.archive.open("xb") as out:
            out.write(gzip.compress(json.dumps(records, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    main()
