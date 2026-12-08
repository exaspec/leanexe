# /// script
# requires-python = ">=3.12"
# ///
"""The adaptive cover of the module libadaptive against exact rational arithmetic.

Calls the export integrateAdaptive of build/verified/libadaptive.wasm in the Wasmtime host on a
deterministic corpus and compares each result with the exact integral of the polynomial that
Python's fractions compute from the binary64 coefficients and ends.  The script requires every
clause of integrateAdaptive_master that these values determine: the statuses (3 exactly for invalid
input), finite ordered ends that contain the integral for status 0 and 2, and a width at most the
tolerance for status 0.  It also reports the status and the width of the result for decreasing
tolerances and for small budgets, and the time of a call.
Usage: uv run tests/adaptive/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with
--jobs N and four without.  Fails on any violated status, inclusion, or width."""
import argparse
import concurrent.futures
import math
import struct
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
INF = math.inf
NAN = math.nan
IV = "list:i64,f64,f64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def f64(x: float) -> str:
    return f"f64:{bits(x)}"


class Host:
    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []

    def command(self, args):
        return [self.host, "call", self.module, "integrateAdaptive", IV] + args

    def add(self, c, a, b, tol, fuel) -> int:
        self.calls.append(self.command([arr(c), f64(a), f64(b), f64(tol), f"i64:{fuel}"]))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def valid(c, a, b, tol, fuel) -> bool:
    return (math.isfinite(a) and math.isfinite(b) and a <= b and math.isfinite(tol) and tol >= 0
            and all(math.isfinite(x) for x in c) and len(c) <= 4096 and fuel <= 2 ** 20)


def integral(c, a, b) -> Fraction:
    A, B = Fraction(a), Fraction(b)
    return sum(Fraction(ck) * (B ** (k + 1) - A ** (k + 1)) / (k + 1) for k, ck in enumerate(c))


def check(label, case, res, failures):
    c, a, b, tol, fuel = case
    status, lo_bits, hi_bits = res
    ok = valid(c, a, b, tol, fuel)
    if status not in (0, 1, 2, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not ok):
        failures.append(f"{label}: status {status} for {'valid' if ok else 'invalid'} input")
        return
    if status not in (0, 2):
        return
    lo, hi = unbits(lo_bits), unbits(hi_bits)
    if not (math.isfinite(lo) and math.isfinite(hi) and lo <= hi):
        failures.append(f"{label}: ends {lo!r}, {hi!r}")
        return
    I = integral(c, a, b)
    if not (Fraction(lo) <= I <= Fraction(hi)):
        failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral {float(I)!r}")
    if status == 0 and Fraction(hi) - Fraction(lo) > Fraction(tol):
        failures.append(f"{label}: status 0 with width {hi - lo!r} over the tolerance {tol!r}")


QUART = [0.0, 0.0, 0.0, 0.0, 1.0]
SIX = [1.0, -2.0, 3.0, 0.5, -1.0, 0.25, 0.125]


def corpus():
    return [
        ("constant", ([1.0], 0.0, 1.0, 1e-3, 16)),
        ("x^4, tolerance 1e-6", (QUART, 0.0, 1.0, 1e-6, 200)),
        ("x^4, budget 3", (QUART, 0.0, 1.0, 1e-6, 3)),
        ("degree 6 on [-1, 2]", (SIX, -1.0, 2.0, 1e-4, 500)),
        ("budget 0", (QUART, 0.0, 1.0, 1e-3, 0)),
        ("budget 1", (QUART, 0.0, 1.0, 1e-3, 1)),
        ("interval of length 0", ([2.0, 1.0], 1.0, 1.0, 1e-3, 8)),
        ("tolerance 0", (QUART, 0.0, 1.0, 0.0, 50)),
        ("tolerance 1e-300", (QUART, 0.0, 1.0, 1e-300, 50)),
        ("subnormal tolerance", (QUART, 0.0, 1.0, 5e-324, 50)),
        ("negative interval", (SIX, -3.0, -1.0, 1e-3, 300)),
        ("x^4 times the largest float", ([0.0, 0.0, 0.0, 0.0, MAXF], 0.0, 2.0, 1.0, 20)),
        ("zero polynomial", ([], 0.0, 1.0, 1e-3, 8)),
        ("reversed ends", ([1.0], 1.0, 0.0, 1e-3, 8)),
        ("negative tolerance", ([1.0], 0.0, 1.0, -1.0, 8)),
        ("NaN tolerance", ([1.0], 0.0, 1.0, NAN, 8)),
        ("infinite end", ([1.0], 0.0, INF, 1e-3, 8)),
        ("NaN coefficient", ([1.0, NAN], 0.0, 1.0, 1e-3, 8)),
        ("4097 coefficients", ([0.0] * 4097, 0.0, 1.0, 1e-3, 8)),
        ("budget 2^20 + 1", ([1.0], 0.0, 1.0, 1e-3, 2 ** 20 + 1)),
    ]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    host = Host(args.host, args.module, args.jobs)
    failures = []
    cases = corpus()
    keys = [host.add(*case) for _, case in cases]
    tols = [1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12, 1e-14, 1e-16, 0.0]
    tkeys = [(t, host.add(QUART, 0.0, 1.0, t, 10000), host.add(SIX, -1.0, 2.0, t, 10000))
             for t in tols]
    budgets = [0, 2, 8, 32, 128]
    bkeys = [(n, host.add(QUART, 0.0, 1.0, 1e-8, n)) for n in budgets]
    results = host.run()
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    for (label, case), key in zip(cases, keys):
        counts[results[key][0]] = counts.get(results[key][0], 0) + 1
        check(label, case, results[key], failures)
    print(f"integrateAdaptive: {len(cases)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"2 in {counts[2]}, 3 in {counts[3]}")
    print(f"compiling the module: {host.compile_seconds:.3f} s")
    print("tolerance against the result for x^4 on [0, 1] and the degree-6 polynomial on [-1, 2], "
          "budget 10^4: status and width")
    for t, k1, k2 in tkeys:
        check(f"x^4 tol {t}", (QUART, 0.0, 1.0, t, 10000), results[k1], failures)
        check(f"degree 6 tol {t}", (SIX, -1.0, 2.0, t, 10000), results[k2], failures)
        w = [unbits(results[k][2]) - unbits(results[k][1]) for k in (k1, k2)]
        print(f"  {t:.0e}: status {results[k1][0]}, width {w[0]:.3e}; "
              f"status {results[k2][0]}, width {w[1]:.3e}")
    print("budget against the result for x^4 on [0, 1] with the tolerance 1e-8: status and width")
    for n, k in bkeys:
        check(f"x^4 budget {n}", (QUART, 0.0, 1.0, 1e-8, n), results[k], failures)
        print(f"  {n:4d}: status {results[k][0]}, width "
              f"{unbits(results[k][2]) - unbits(results[k][1]):.3e}")
    command = host.command([arr(SIX), f64(-1.0), f64(2.0), f64(1e-12), "i64:1048576"])
    seconds = []
    for _ in range(3):
        start = time.perf_counter()
        out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
        seconds.append(time.perf_counter() - start)
    print(f"time of one call, degree 6, tolerance 1e-12, budget 2^20, process start and module load "
          f"included: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
