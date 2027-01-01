# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Time two independent native libraries and the checked Wasm file on identical row pairs."""

import argparse
import json
from itertools import permutations
import os
from pathlib import Path
from statistics import median
import struct
import sys
from tempfile import TemporaryDirectory

from files import OUT, digest
from modules import SIMD, checked
from performance.measure import OUT as PERF, environment, info, output, process_stats
from simd import PAIR, SIZES, inputs, vector, workloads

REF = OUT / "reference"
NATIVE = {"fftw": REF / "fft-fftw", "rustfft": REF / "target/release/fft-rust"}
ORDERS = list(permutations([*NATIVE, "paired"])) * 4


def units(value):
    """Return the exact integer multiple of 2^-1074.  Nonfinite values raise."""
    num, den = value.as_integer_ratio()
    return num << (1075 - den.bit_length())


def compare(row, result):
    """Check the difference to Lean in each component against a row-dependent tolerance."""
    n = row["n"]
    m = n.bit_length() - 1
    single = row.get("single", False)
    rows = 1 if single else 2
    data, expected, _, _ = inputs(n, row["action"], single)
    if result.stat().st_size != 16*rows*n:
        raise ValueError("partial native result")
    data, expected, actual = (p.read_bytes() for p in (data, expected, result))
    worst = 0
    for offset in range(0, 16*rows*n, 16*n):
        x, y, z = (struct.unpack_from(f"<{2*n}d", buf, offset) for buf in (data, expected, actual))
        mass = sum(abs(units(a)) for a in x)
        delta = max(abs(units(b) - units(c)) for b, c in zip(y, z))
        if row["action"] == "fft":
            top, bound = delta << 53, 36*m*mass + (4*n << 53)
        else:
            top, bound = delta*n << 53, (36*m+3)*mass + (8*n << 53)
        if top > bound:
            raise ValueError(f"native result exceeds the comparison tolerance at n={n}")
        worst = max(worst, top/bound)
    return worst


def native(row, name, dest, differences):
    single = row.get("single", False)
    data = inputs(row["n"], row["action"], single)[0]
    extra = ["--single"] if single else []
    lines = output(PERF / "process", NATIVE[name], str(row["n"]), str(row["calls"]),
                   data, dest, row["action"], *extra).splitlines()
    line, proc = lines
    tag, count, prepare, scratch, reset, total = line.split()
    if (tag != name or int(count) != row["calls"] or int(total) <= 0
            or int(prepare) <= 0 or int(reset) <= 0):
        raise ValueError(line)
    sha = digest(dest)
    key = row["action"], row["n"], sha
    if key not in differences:
        differences[key] = compare(row, dest)
    dest.unlink()
    return dict(batch_ns=int(total), reset_ns=int(reset), plan_ns=int(prepare),
                external_scratch=int(scratch), sha256=sha, fraction=differences[key],
                **process_stats(proc))


def configure(env, cc):
    env["cc"] = output(cc, "--version").splitlines()[0]
    env["rustc"] = output("rustc", "--version")
    env["fftw"] = info(REF / "fftw-3.3.11.tar.gz")
    macros = (REF / "fftw-3.3.11/timer.macros").read_text().splitlines()
    features = {"HAVE_TICK_COUNTER", "HAVE_ARMV8_CNTVCT_EL0", "HAVE_NEON",
                "HAVE_SSE2", "HAVE_AVX", "HAVE_AVX2"}
    enabled = {line.split()[1] for line in macros if line.startswith("#define HAVE_")}
    env["fftw_features"] = sorted(features & enabled)
    if "HAVE_TICK_COUNTER" not in env["fftw_features"]:
        raise ValueError("FFTW lacks a timer for measured planning")
    env["cargo"] = info(Path("tests/fft/reference/Cargo.lock"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    if sys.byteorder != "little":
        raise ValueError("the FFTW host reads little-endian binary64 values")
    os.sched_setaffinity(0, {args.cpu})
    args.level, args.native = "paired", False
    env = environment(args.cpu, args)
    configure(env, args.cc)
    drivers = dict(paired=PAIR, **NATIVE)
    binaries = {k: info(v) for k, v in drivers.items()}
    files = checked("Simd")
    cases = {key: row for key, row in workloads().items() if row["action"] != "round"}
    dest = OUT / f"reference-{args.cpu}.json"
    dest.unlink(missing_ok=True)
    differences = {}
    with TemporaryDirectory(dir=REF) as tmp:
        result = Path(tmp) / "result.bin"
        for row in cases.values():
            row["tests"] = {k: native(row, k, result, differences) for k in NATIVE}
            row["tests"]["paired"] = vector(row, SIMD["paired"])
        for order in ORDERS:
            for row in cases.values():
                if row["n"] in SIZES:
                    row["runs"].append({
                        k: (native(row, k, result, differences) if k in NATIVE else vector(row, SIMD[k]))
                        for k in order
                    })
    if (files != checked("Simd") or binaries != {k: info(v) for k, v in drivers.items()}
            or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("an artifact changed")
    for key, row in cases.items():
        if row["hashes"] != [digest(p) for p in inputs(row["n"], row["action"])]:
            raise ValueError(f"{key} input changed")
        if not row["runs"]:
            continue
        times = {k: median(r[k]["batch_ns"] for r in row["runs"])/row["calls"] for k in drivers}
        row["median_ns"] = times
        print(key, *(f"{k} {v/1000:.3f} us" for k, v in times.items()))
    with dest.open("x") as f:
        json.dump(dict(environment=env, binaries=binaries, modules=files, cases=cases), f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
