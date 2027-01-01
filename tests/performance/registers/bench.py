# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Compare equivalent counted loops on one pinned Linux CPU."""

import argparse
from datetime import UTC, datetime
import gzip
import json
import os
from pathlib import Path
import platform
from statistics import median

from check import CHECK, IMPLEMENTATIONS, OUT, artifacts, execute, inputs
from measure import info, order, output


def environment(args):
    cpu = Path(f"/sys/devices/system/cpu/cpu{args.cpu}")
    details = {p.name: p.read_text().strip() for p in [
        cpu / "regs/identification/midr_el1", cpu / "topology/thread_siblings_list",
        cpu / "cpufreq/scaling_governor", cpu / "cpufreq/scaling_max_freq",
        cpu / "cpufreq/scaling_min_freq"] if p.exists()}
    models = {line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
              if line.startswith("model name")}
    if models:
        details["models"] = sorted(models)
    return dict(start=datetime.now(UTC).isoformat(), revision=output("git", "rev-parse", "HEAD"),
                dirty=bool(output("git", "status", "--porcelain")), cpu=args.cpu, details=details,
                architecture=platform.machine(), linux=platform.release(), python=platform.python_version(),
                process=info(Path("build/performance/process")), cc=output(args.cc, "--version").splitlines()[0],
                rustc=output("rustc", "--version"), cc_flags=args.cflags, rust_flags=args.rflags)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--cc", required=True)
    parser.add_argument("--cflags", required=True)
    parser.add_argument("--rflags", required=True)
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    env = environment(args)
    check = json.loads(CHECK.read_text())
    if (check["files"] != artifacts() or check["architecture"] != env["architecture"]
            or check["implementations"] != list(IMPLEMENTATIONS)):
        raise ValueError("different inputs, host, or functions from the checked run")
    rows = [r for r in inputs() if int(r[0]) > 1]
    cases = {r[2]: dict(inputs=r, runs=[]) for r in rows}
    labels = [*IMPLEMENTATIONS, "control"]
    block = [order(labels, 0, i) for i in range(2 * len(labels))]
    for seq in block + block[::-1]:
        for row in rows:
            cases[row[2]]["runs"].append({key: execute(key, row) for key in seq})
    if check["files"] != artifacts() or info(Path("build/performance/process")) != env["process"]:
        raise ValueError("input changed during measurement")
    for n, case in cases.items():
        calls = int(case["inputs"][0])
        case["median_ns"] = {k: median(r[k]["batch_ns"] for r in case["runs"])/calls for k in labels}
        print(f"{n} iterations", *(f"{k} {t:.3f} ns" for k, t in case["median_ns"].items()))
    dest = OUT / f"{env['architecture']}-{args.cpu}.json.gz"
    record = dict(environment=env, checked=check, cases=cases)
    dest.write_bytes(gzip.compress(json.dumps(record).encode(), mtime=0))
    print(dest)


if __name__ == "__main__":
    main()
