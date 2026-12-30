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


def pool(records, kind):
    def fixed(report):
        env = dict(report["environment"], start=None)
        rows = {k: dict(row, runs=None) for k, row in report[kind].items()}
        return report | {"environment": env, kind: rows}

    groups = {}
    for report in records:
        env = report["environment"]
        labels = tuple(sorted(next(iter(report[kind].values()))["runs"][0]))
        key = env["architecture"], env["cpu"], env["level"], labels
        if env["dirty"]:
            raise ValueError(f"{key}: cannot pool measurements from a dirty tree")
        groups.setdefault(key, []).append(report)

    for key, group in groups.items():
        labels = set(key[-1])
        first = group[0]
        starts = [r["environment"]["start"] for r in group]
        if len(set(starts)) != len(starts):
            raise ValueError(f"{key}: duplicate measurement")
        expected = fixed(first)
        if any(fixed(r) != expected for r in group[1:]):
            raise ValueError(f"{key}: environment, inputs, or outputs differ")
        env = dict(first["environment"], start=" ".join(starts))
        rows = {}
        for name, row in first[kind].items():
            runs = [run for r in group for run in r[kind][name]["runs"]]
            if any(run.keys() != labels for run in runs):
                raise ValueError(f"{key}: inconsistent variants for {name}")
            rows[name] = dict(row, runs=runs)
        yield first | {"environment": env, kind: rows}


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


def summary(writer, report, reference):
    env = report["environment"]
    for key, case in report["cases"].items():
        runs = case["runs"]
        base = reference or next(iter(case["counters"]))
        if base not in runs[0]:
            raise ValueError(f"{key}: missing baseline {base}")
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
    parser.add_argument("--pool", action="store_true", help="combine pairs from repeated measurements of the same files")
    parser.add_argument("--base", help="compare execution time with this variant in each round")
    parser.add_argument("--archive", type=Path, help="write all raw records as a gzip-compressed JSON array")
    args = parser.parse_args()
    if args.base and args.kind != "cases":
        parser.error("--base requires execution measurements")
    records = [report for path in args.reports for report in read(path, args.kind)]
    if not records:
        parser.error("no reports found")
    reports = list(pool(records, args.kind)) if args.pool else records
    if args.kind != "cases":
        module_summary(reports, args.kind)
    else:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["machine", "cpu", "start", "level", "case", "base", "variant", "pairs",
                         "ns_per_call", "change_p25_pct", "change_p50_pct", "change_p75_pct", "init_ns",
                         "process_ns", "peak_kib", "preemptions", "minor_faults", "allocations", "frees"])
        for record in reports:
            summary(writer, record, args.base)
    if args.archive:
        with args.archive.open("xb") as out:
            out.write(gzip.compress(json.dumps(records, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    main()
