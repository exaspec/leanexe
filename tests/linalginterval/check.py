# /// script
# requires-python = ">=3.12"
# ///
"""The interval dot product of the module liblinalginterval against exact rational arithmetic.

Calls the export intervalDot of build/verified/liblinalginterval.wasm in the Wasmtime host on a
deterministic corpus and compares each result with the exact values that Python's fractions
compute from the binary64 inputs: the validity of the input, the exact ends lowerEnd and upperEnd
of the range of sum_i w_i z_i over the box lo <= z <= hi, and S = sum_i |w_i| max(|lo_i|, |hi_i|).
It requires the statuses of intervalDot_master (3 exactly for invalid input, 0 or 1 otherwise), the
inclusion of [lowerEnd, upperEnd] in every accepted result with ends within n (S 2^-49 + 2^-1071)
of the exact ends, status 1 only for valid input with S > 2^898, acceptance when S <= 2^898, and
the point 0 for the empty input.  It also
computes binary64's sign-split sums rounded to nearest in the program's order and counts the
cases in which they miss the exact range, reports the distance of the ends from the exact ends in
units in the last place and against the proved bound, the allocation counters of the host, and the
time of a call on 0, 10^5, and 10^6 terms.
Usage: uv run tests/linalginterval/check.py [--jobs N] HOST MODULE.  It runs N calls at a time
with --jobs N and four without.  Fails on any violated status, inclusion, acceptance, or distance
bound."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
MIN_SUB = 5e-324
MIN_NORMAL = 2.0**-1022
INF = math.inf
NAN = math.nan


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls of intervalDot, collected and run with the host's call mode, `jobs` at a time, on the
    module that the host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []

    def command(self, w, lo, hi, mode="call"):
        args = ["array-u64:" + ",".join(str(bits(x)) for x in xs) for xs in (w, lo, hi)]
        return [self.host, mode, self.module, "intervalDot", "list:i64,f64,f64"] + args

    def add(self, w, lo, hi) -> int:
        self.calls.append(self.command(w, lo, hi))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def exact(w, lo, hi):
    """Validity, the exact ends, and S, for valid input."""
    n = len(w)
    valid = len(lo) == n and len(hi) == n and all(
        math.isfinite(a) and math.isfinite(b) and math.isfinite(c) and b <= c
        for a, b, c in zip(w, lo, hi))
    if not valid:
        return False, None, None, None
    low = high = mag = Fraction(0)
    for a, b, c in zip(w, lo, hi):
        fa, fb, fc = Fraction(a), Fraction(b), Fraction(c)
        low += fa * (fb if fa >= 0 else fc)
        high += fa * (fc if fa >= 0 else fb)
        mag += abs(fa) * max(abs(fb), abs(fc))
    return True, low, high, mag


def naive(w, lo, hi):
    """The sign-split sums in binary64 rounded to nearest, in the program's order."""
    low = high = 0.0
    for a, b, c in zip(w, lo, hi):
        low += a * (b if a >= 0 else c)
        high += a * (c if a >= 0 else b)
    return low, high


def ratio_float(q: Fraction) -> float:
    """`q` as a float, or infinity above the binary64 range."""
    return math.inf if q >= MAXF else float(q)


def ulp_of(q: Fraction) -> Fraction:
    """The spacing of binary64 at the float nearest `q`."""
    if q == 0:
        return Fraction(MIN_SUB)
    return Fraction(math.ulp(MAXF if abs(q) >= MAXF else abs(float(q))))


def random_float(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def corpus(rng: random.Random):
    """Named cases: the sums 1 + 2^-54 and 2^53 + 1 - 2^53 that round inward, signed and zero
    weights, zero-width, adjacent, and signed-zero ends, subnormal products and the
    normal-subnormal boundary, large values, overflow, nonfinite elements, reversed ends, lengths
    that differ, and random inputs."""
    one_up = unbits(0x3FF0000000000001)
    cases = [
        ("empty", [], [], []),
        ("1 + 2^-54", [1.0, 1.0], [1.0, 2.0**-54], [1.0, 2.0**-54]),
        ("2^53 + 1 - 2^53", [1.0] * 3, [2.0**53, 1.0, -2.0**53], [2.0**53, 1.0, -2.0**53]),
        ("signed weights", [2.0, -3.0, 0.5], [-1.0, 2.0, -4.0], [1.0, 3.0, 4.0]),
        ("zero weights", [0.0, -0.0, 1.0], [-1e300, -2.0, 1.0], [1e300, 5.0, 1.0]),
        ("adjacent ends", [1.0], [1.0], [one_up]),
        ("adjacent ends, negative weight", [-1.0], [1.0], [one_up]),
        ("signed-zero ends", [1.0, -1.0], [-0.0, 0.0], [0.0, -0.0]),
        ("subnormal products", [MIN_SUB, -MIN_SUB], [0.5, 0.75], [0.5, 0.75]),
        ("normal-subnormal boundary", [MIN_NORMAL, MIN_NORMAL], [0.5, -0.25], [0.5, -0.25]),
        ("product below the normal range", [2.0**-52], [MIN_NORMAL], [MIN_NORMAL]),
        ("largest finite", [MAXF], [1.0], [1.0]),
        ("largest finite, cancelling", [MAXF, -MAXF], [0.5, 0.5], [0.5, 0.5]),
        ("product overflow", [1e308], [10.0], [10.0]),
        ("sum overflow", [1.0, 1.0], [MAXF, MAXF], [MAXF, MAXF]),
        ("sum overflow, negative", [-1.0, -1.0], [MAXF, MAXF], [MAXF, MAXF]),
        ("2^897 at the acceptance limit", [2.0**800], [-2.0**97], [2.0**97]),
        ("NaN end", [1.0, 2.0], [0.0, NAN], [1.0, 1.0]),
        ("infinite weight", [INF], [1.0], [1.0]),
        ("infinite end", [1.0], [-INF], [0.0]),
        ("NaN weight", [NAN], [1.0], [2.0]),
        ("reversed ends", [1.0, 1.0], [2.0, 1.0], [1.0, 3.0]),
        ("short lo", [1.0, 1.0], [1.0], [2.0, 2.0]),
        ("long lo", [1.0], [1.0, 2.0], [2.0]),
        ("empty lo and hi", [1.0], [], []),
        ("empty w", [], [1.0], [1.0]),
    ]
    for n in (1, 2, 5, 10, 50, 200, 1000):
        for k in range(12):
            w = [random_float(rng, -20, 20) for _ in range(n)]
            c = [random_float(rng, -20, 20) for _ in range(n)]
            width = [0.0 if k % 3 == 0 else abs(random_float(rng, -60, 0)) * abs(x) for x in c]
            cases.append((f"random n={n}", w, [x - r for x, r in zip(c, width)],
                          [x + r for x, r in zip(c, width)]))
    for n in (3, 10, 100):
        for k in range(12):
            big = [random_float(rng, 40, 60) for _ in range(n)]
            w = [1.0] * (2 * n + 1)
            z = big + [-x for x in big] + [random_float(rng, -10, 10)]
            rng.shuffle(z)
            cases.append((f"cancellation n={2 * n + 1}", w, z, z))
    for k in range(20):
        n = rng.randint(1, 30)
        w = [random_float(rng, -1074, -1000) if rng.random() < 0.5 else random_float(rng, -30, 0)
             for _ in range(n)]
        z = [random_float(rng, -60, 0) for _ in range(n)]
        cases.append(("tiny products", w, z, z))
    for k in range(20):
        n = rng.randint(1, 8)
        w = [random_float(rng, 400, 460) for _ in range(n)]
        z = [random_float(rng, 400, 460) for _ in range(n)]
        cases.append(("large products", w, z, z))
    for k in range(20):
        n = rng.randint(1, 3)
        w = [random_float(rng, 505, 511) for _ in range(n)]
        z = [random_float(rng, 505, 511) for _ in range(n)]
        cases.append(("products near the overflow", w, z, z))
    return cases


def timing(host: Host, rng: random.Random) -> list[str]:
    """Seconds of one call on 0, 10^5, and 10^6 terms read from files, the median of three runs."""
    lines = []
    with tempfile.TemporaryDirectory() as d:
        for n in (0, 100_000, 1_000_000):
            w = [rng.uniform(-1, 1) for _ in range(n)]
            lo = [rng.uniform(-1, 1) for _ in range(n)]
            hi = [a + rng.uniform(0, 1) for a in lo]
            paths = []
            for name, xs in (("w", w), ("lo", lo), ("hi", hi)):
                p = Path(d) / f"{name}.bin"
                p.write_bytes(struct.pack(f"<{n}Q", *map(bits, xs)))
                paths.append(f"file-u64:{p}")
            command = [host.host, "call", host.module, "intervalDot", "list:i64,f64,f64"] + paths
            seconds = []
            for _ in range(3):
                start = time.perf_counter()
                out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
                seconds.append(time.perf_counter() - start)
            status = out.split()[0]
            lines.append(f"  n = {n}: {sorted(seconds)[1]:.3f} s, status {status}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    host = Host(args.host, args.module, args.jobs)
    rng = random.Random(20261204)
    cases = corpus(rng)
    keys = [host.add(w, lo, hi) for _, w, lo, hi in cases]
    stats_out = subprocess.run(host.command([1.0, -2.0], [0.0, 1.0], [1.0, 3.0], "call-stats"),
                               capture_output=True, text=True, check=True).stdout.split("\n")
    results = host.run()
    failures = []
    counts = {0: 0, 1: 0, 3: 0}
    naive_misses = []
    excess, ratio = [], []
    for (label, w, lo, hi), key in zip(cases, keys):
        status, lo_bits, hi_bits = results[key]
        r_lo, r_hi = unbits(lo_bits), unbits(hi_bits)
        valid, low, high, mag = exact(w, lo, hi)
        n = len(w)
        if status not in counts:
            failures.append(f"{label}: status {status}")
            continue
        counts[status] += 1
        if (status == 3) != (not valid):
            failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        if status == 0:
            if not (math.isfinite(r_lo) and math.isfinite(r_hi)):
                failures.append(f"{label}: accepted with a nonfinite end")
                continue
            if not (Fraction(r_lo) <= low and high <= Fraction(r_hi)):
                failures.append(f"{label}: [{r_lo!r}, {r_hi!r}] misses [{float(low)!r}, {float(high)!r}]")
            bound = n * (mag / 2**49 + Fraction(1, 2**1071))
            d_lo, d_hi = low - Fraction(r_lo), Fraction(r_hi) - high
            if d_lo > bound or d_hi > bound:
                failures.append(f"{label}: distance {float(max(d_lo, d_hi)):.3g} over bound {float(bound):.3g}")
            if n > 0:
                unit = mag / 2**53 if mag > 0 else Fraction(MIN_SUB)
                excess.append((label, ratio_float(max(d_lo / ulp_of(low), d_hi / ulp_of(high))),
                               ratio_float(max(d_lo, d_hi) / unit)))
                ratio.append(float(max(d_lo, d_hi) / bound))
        if status == 1 and not (valid and mag > 2**898):
            failures.append(f"{label}: status 1 with S = {float(mag) if valid else 'invalid'}")
        if valid and mag <= 2**898 and status != 0:
            failures.append(f"{label}: S = {float(mag):.3g} <= 2^898 but status {status}")
        if valid and n > 0:
            n_lo, n_hi = naive(w, lo, hi)
            if math.isfinite(n_lo) and math.isfinite(n_hi) and not (Fraction(n_lo) <= low and high <= Fraction(n_hi)):
                naive_misses.append((label, n_lo, n_hi, low, high, status, r_lo, r_hi))
        if n == 0 and valid and (status, lo_bits, hi_bits) != (0, 0, 0):
            failures.append(f"{label}: {status} {lo_bits} {hi_bits} for the empty input")

    print(f"intervalDot: {len(cases)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, 3 in {counts[3]}")
    print(f"compiling the module: {host.compile_seconds:.3f} s; call-stats on two terms: "
          f"{' '.join(s for s in stats_out if s.startswith('stats'))}")
    print("binary64's sign-split sums rounded to nearest miss the exact range in "
          f"{len(naive_misses)} of the valid nonempty cases with finite sums, among them:")
    shown = set()
    for label, n_lo, n_hi, low, high, status, r_lo, r_hi in naive_misses:
        if label in shown or len(shown) >= 6:
            continue
        shown.add(label)
        ends = f"{float(low)!r}" if low == high else f"[{float(low)!r}, {float(high)!r}]"
        near = "" if Fraction(float(low)) == low and Fraction(float(high)) == high else "about "
        print(f"  {label}: exact {near}{ends}; binary64 [{n_lo!r}, {n_hi!r}]; intervalDot "
              f"status {status}, [{r_lo!r}, {r_hi!r}]")
    by_label: dict[str, list[tuple[float, float]]] = {}
    for label, a, b in excess:
        by_label.setdefault(label.split(" n=")[0], []).append((a, b))
    print("distance of the accepted ends from the exact ends, median and largest by kind, in units "
          "in the last place of the exact end and in units of S 2^-53")
    for label in sorted(by_label):
        a = sorted(x[0] for x in by_label[label])
        b = sorted(x[1] for x in by_label[label])
        print(f"  {label}: {a[len(a) // 2]:.3g} and {a[-1]:.3g} ulp; {b[len(b) // 2]:.3g} and "
              f"{b[-1]:.3g} S 2^-53 ({len(a)} cases)")
    if ratio:
        print(f"largest distance over the bound of intervalDot_master: {max(ratio):.3g}")
    print("time of one call in the host, process start and module load included:")
    for line in timing(host, rng):
        print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
