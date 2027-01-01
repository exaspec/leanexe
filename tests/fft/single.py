# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Exercise the single-transform files and time complete prepared transforms."""

import argparse
import json
import os
from pathlib import Path
from statistics import median
import sys
from tempfile import TemporaryDirectory

from files import OUT
from modules import GROUPS, checked
from performance.measure import HOST, environment, info, order, output
from reference import NATIVE, configure, native
from simd import LARGE, O3, PAIR, SIZES, baseline, hashes, vector, workloads
from time_fft import check_artifacts

WASM = GROUPS["Single"]


def elapsed(sample):
    return sum(sample.get(k, 0) for k in ("batch_ns", "pack_ns", "unpack_ns", "reset_ns"))


def compare(cases, folder, sizes):
    dest, cached = folder / "result.bin", folder / "o3.cwasm"
    output(HOST, "compile", O3, cached)
    differences = {}
    for row in cases.values():
        if row["action"] == "round":
            continue
        limit = 4288 + (row["calls"]+1)*(72*row["n"]+280)
        if limit > 65536*65535:
            raise ValueError("O3 batch too large")
        row["o3_limit"] = limit
        row["stats"] = baseline(row, cached, dest, True)
        row["tests"].update({k: native(row, k, dest, differences) for k in NATIVE})

    prepared = WASM | {"control": WASM["single-scalar"]}
    labels = [*prepared, *NATIVE, "O3"]
    first = [order(labels, 0, i) for i in range(2*len(labels))]
    for seq in first + first[::-1]:
        for row in cases.values():
            if row["action"] == "round" or row["n"] not in sizes:
                continue
            sample = {}
            for k in seq:
                if k == "O3":
                    sample[k] = baseline(row, cached, dest)
                elif k in prepared:
                    sample[k] = vector(row, prepared[k])
                else:
                    sample[k] = native(row, k, dest, differences)
            row["runs"].append(sample)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--large", action="store_true")
    parser.set_defaults(native=False, level="single")
    args = parser.parse_args()
    if args.large and not args.bench:
        parser.error("--large needs --bench")
    os.sched_setaffinity(0, {args.cpu})
    env = environment(args.cpu, args)
    files = checked("Single")
    drivers = {"wasm": PAIR}
    if args.bench:
        if sys.byteorder != "little":
            raise ValueError("the FFTW host reads little-endian binary64 values")
        configure(env, args.cc)
        drivers.update(NATIVE)
        standard = check_artifacts()
        env["O3"] = standard["sha256"]["o3.wasm"]
    binaries = {k: info(v) for k, v in drivers.items()}
    cases = workloads(single=True, large=args.large)
    name = "large" if args.large else "single"
    dest = OUT / (f"{name}-{args.cpu}.json" if args.bench else "single-check.json")
    dest.unlink(missing_ok=True)
    for row in cases.values():
        row["tests"] = {k: vector(row, v) for k, v in WASM.items()}
    print(len(cases), "cases,", sum(1 + row["calls"] for row in cases.values()),
          "calls or round trips per prepared file", flush=True)
    if args.bench:
        with TemporaryDirectory(dir=OUT) as tmp:
            compare(cases, Path(tmp), LARGE if args.large else SIZES)
        if standard != check_artifacts():
            raise ValueError("O3 file changed")
    if (files != checked("Single") or binaries != {k: info(v) for k, v in drivers.items()}
            or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("artifacts changed")
    for key, row in cases.items():
        if row["hashes"] != hashes(row):
            raise ValueError(f"{key} input changed")
        if row["runs"]:
            times = {k: median(elapsed(sample[k]) for sample in row["runs"])/row["calls"]
                     for k in row["runs"][0]}
            row["median_ns"] = times
            print(key, *(f"{k} {v/1000:.3f} us" for k, v in times.items()))
    with dest.open("x") as f:
        json.dump(dict(environment=env, binaries=binaries, modules=files, cases=cases), f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
