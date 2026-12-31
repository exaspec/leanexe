# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Measure the checked binary64 transforms. Compare the last result of each batch with Lean."""

import argparse
from itertools import permutations
import json
import os
from pathlib import Path
from statistics import median
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests").resolve()))
from files import FILES, OUT, digest
from performance.measure import HOST, environment, info, output, timed


def check_artifacts():
    record = json.loads((OUT / "checked.json").read_text())
    paths = {"Files.lean": Path("tests/fft/Files.lean"),
             **{f"{key}.wasm": path for key, path in FILES.items()}}
    if record["sha256"] != {name: digest(path) for name, path in paths.items()}:
        raise ValueError("the FFT files differ from the checked files")
    return record


def workloads():
    rows = {}
    for line in (OUT / "inputs.txt").read_text().splitlines():
        name, length, batch, bound = line.split("|")
        n, calls, limit = int(length), int(batch), int(bound)
        key = f"{name}-{n}"
        if (name not in {"fft", "ifft"} or n <= 0 or n & (n - 1) or n > 2**28 or calls <= 0
                or limit != 4288 + (calls + 1) * (72 * n + 280) or limit > 65536 * 65535
                or key in rows):
            raise ValueError(f"invalid FFT workload {line}")
        data = OUT / f"input-{n}.bin"
        expected = OUT / f"{key}.bin"
        if data.stat().st_size != 16 * n or expected.stat().st_size != 16 * n:
            raise ValueError(f"{key} has a partial array")
        rows[key] = dict(export=name, n=n, calls=calls, heap_limit=limit,
                         input=digest(data), expected=digest(expected), runs=[])
    if not rows:
        raise ValueError("empty FFT workload")
    return rows


def arguments(row, dest):
    return [row["export"], f"file-u64:{dest}", f"file-u64:{OUT}/input-{row['n']}.bin"]


def check_result(row, dest):
    if digest(dest) != row["expected"]:
        raise ValueError(f"{row['export']} length {row['n']} differs from Lean")
    dest.unlink()


def counts(modules, row, dest):
    totals = {}
    for key, module in modules.items():
        tag, allocs, releases = output(HOST, "call-stats", module, *arguments(row, dest)).split()
        if tag != "stats":
            raise ValueError(f"no counters for {module}")
        check_result(row, dest)
        totals[key] = dict(allocations=int(allocs), releases=int(releases))
    if any(stats != totals["canonical"] for stats in totals.values()):
        raise ValueError("optimization changed the allocator counts")
    return totals


def measure(wasm, row, dest):
    cmd = [HOST, "bench", wasm, "60", str(row["calls"]), *arguments(row, dest)]
    metrics = timed(cmd, "", row["calls"], True)
    check_result(row, dest)
    return metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    args.native = False
    args.level = "fft"
    dest = OUT / f"times-{args.cpu}.json"
    dest.unlink(missing_ok=True)
    record = check_artifacts()
    rows = workloads()
    env = environment(args.cpu, args)
    with TemporaryDirectory(dir=OUT) as tmp:
        tmp = Path(tmp)
        result = tmp / "result.bin"
        modules = {name: tmp / f"{name}.cwasm" for name in FILES}
        for name, path in FILES.items():
            output(HOST, "compile", path, modules[name])
        for row in rows.values():
            row["stats"] = counts(modules, row, result)
        orders = list(permutations(modules))
        for order in orders + orders[::-1]:
            for row in rows.values():
                row["runs"].append({k: measure(modules[k], row, result) for k in order})
    if (check_artifacts() != record or info(HOST) != env["host"]
            or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("an FFT file, the proof record, or Wasmtime changed during the run")
    for key, row in rows.items():
        if (digest(OUT / f"input-{row['n']}.bin") != row["input"]
                or digest(OUT / f"{key}.bin") != row["expected"]):
            raise ValueError(f"{key} input or reference output changed")
        ns = {k: median(t[k]["batch_ns"] for t in row["runs"]) / row["calls"] for k in FILES}
        row["median_ns"] = ns
        print(key, *(f"{k} {v / 1000:.3f} us" for k, v in ns.items()))
    dest.write_text(json.dumps(dict(environment=env, proof=record, cases=rows), indent=2) + "\n")
    print(dest)


if __name__ == "__main__":
    main()
