# /// script
# requires-python = ">=3.12"
# ///
"""Run make native-placements on an idle AArch64 host with CompCert 3.18."""
import json
import math
import os
from pathlib import Path
from statistics import mean
import subprocess
from tempfile import TemporaryDirectory

WORKLOADS = ("sha256", "sha3", "crc32", "sort", "euler", "linear32", "layernorm32")
OFFSETS = [str(k) for k in range(0, 64, 4)]


def compare(normal, aligned):
    if normal["aligned"] or not aligned["aligned"]:
        raise ValueError("expected normal and aligned translations in that order")
    if normal["settings"] != aligned["settings"] or normal["results"] != aligned["results"]:
        raise ValueError("benchmark settings, artifacts or results differ")
    settings = normal["settings"]
    if settings["arch"] != "aarch64" or settings["rounds"] < 1:
        raise ValueError("expected AArch64 placement samples")
    for record in (normal, aligned):
        if set(record["nsPerCall"]) != set(WORKLOADS) or set(record["results"]) != set(WORKLOADS):
            raise ValueError("incomplete workload set")
    rows = {}
    for name in WORKLOADS:
        averages = []
        for record in (normal, aligned):
            samples = record["nsPerCall"][name]
            if set(samples) != set(OFFSETS):
                raise ValueError(f"{name}: incomplete placements")
            for group in samples.values():
                if len(group) != settings["rounds"] or not all(math.isfinite(x) and x > 0 for x in group):
                    raise ValueError(f"{name}: invalid timing samples")
            averages.append(mean(mean(samples[k]) for k in OFFSETS))
        before, after = averages
        rows[name] = dict(normalNs=before, alignedNs=after, changePercent=100 * (after / before - 1))
    return rows


def revision():
    if subprocess.check_output(["git", "status", "--porcelain"]):
        raise SystemExit("native-placements requires a clean checkout")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def main():
    if os.uname().machine != "aarch64":
        raise SystemExit("native-placements requires an AArch64 host")
    source = revision()
    with TemporaryDirectory() as tmp:
        records = []
        for mode in ([], ["--aligned"]):
            path = Path(tmp) / f"run{len(records)}.json"
            subprocess.run(["uv", "run", "tests/native/bench.py", "--placements", *mode],
                           env=dict(os.environ, BENCH_PLACEMENT_REPORT=str(path)), check=True)
            if revision() != source:
                raise SystemExit("checkout changed during the benchmark")
            records.append(json.loads(path.read_text()))
        rows = compare(*records)
    output = Path(records[1]["run"]) / "comparison.json"
    output.write_text(json.dumps(dict(revision=source, runs=records, comparison=rows), indent=2,
                                 allow_nan=False) + "\n")
    for name, row in rows.items():
        print(f"{name:14} {row['normalNs']/1e6:8.3f} ms {row['alignedNs']/1e6:8.3f} ms "
              f"{row['changePercent']:+6.1f}%")
    print(output)


if __name__ == "__main__":
    main()
