# /// script
# requires-python = ">=3.12"
# ///
"""The error-inflated interval dot product of liblinalginflated against exact rational arithmetic
and against the outward-rounded interval dot product of liblinalginterval.

Calls the export dotEnclosure of MODULE and the export intervalDot of REFERENCE in the Wasmtime
host on one deterministic corpus and compares each result with the exact values that Python's
fractions compute from the binary64 inputs: the validity of the input, the exact ends lowerEnd and
upperEnd of the range of sum_i w_i z_i over the box lo <= z <= hi, and
S = sum_i |w_i| max(|lo_i|, |hi_i|).  It requires every clause of dotEnclosure_master: status 3
exactly for invalid input, the inclusion of [lowerEnd, upperEnd] in every accepted result with
finite ordered ends within 2 g S (1 + 2^-18) + S 2^-50 + (n + 1) 2^-1071 of the exact ends, where
g = n / (2^53 - n), status 1 only for valid input with S > 2^1021 (1 - 2^-20), acceptance for
valid input with S <= 2^1021 (1 - 2^-20), status 1 for valid input with S > 2^1021, and the point
0 for the empty input.  It reports, against intervalDot on the same inputs, the statuses, the
widths and the distances of the ends from the exact ends, the a priori error bound of dot_bound
against the error of the sums rounded to nearest, the shared magnitude envelope S against the
sum of the magnitudes of the products with each end's selected points, the allocation counters
of the host, and the time of a call on 0, 10^5, and 10^6 terms.
Usage: uv run tests/linalginflated/check.py [--jobs N] HOST MODULE REFERENCE.  It runs N calls at
a time with --jobs N and four without.  Fails on any violated clause of dotEnclosure_master."""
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
ACCEPT = Fraction(2**1021) * (1 - Fraction(1, 2**20))
REJECT = Fraction(2**1021)


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls collected and run with the host's call mode, `jobs` at a time, on modules that the host
    compiles once to their names with the suffix .cwasm."""

    def __init__(self, host: str, jobs: int):
        self.host, self.jobs = host, jobs
        self.compiled: dict[str, str] = {}
        self.compile_seconds: dict[str, float] = {}
        self.calls: list[list[str]] = []

    def load(self, module: str) -> str:
        out = str(Path(module).with_suffix(".cwasm"))
        start = time.perf_counter()
        subprocess.run([self.host, "compile", module, out], check=True)
        self.compile_seconds[module] = time.perf_counter() - start
        self.compiled[module] = out
        return out

    def command(self, module, export, w, lo, hi, mode="call"):
        args = ["array-u64:" + ",".join(str(bits(x)) for x in xs) for xs in (w, lo, hi)]
        return [self.host, mode, module, export, "list:i64,f64,f64"] + args

    def add(self, module, export, w, lo, hi) -> int:
        self.calls.append(self.command(module, export, w, lo, hi))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def exact(w, lo, hi):
    """Validity, the exact ends, S, and the sums of the magnitudes of the products with the
    selected points of each end, for valid input."""
    n = len(w)
    valid = len(lo) == n and len(hi) == n and all(
        math.isfinite(a) and math.isfinite(b) and math.isfinite(c) and b <= c
        for a, b, c in zip(w, lo, hi))
    if not valid:
        return False, None, None, None, None, None
    low = high = mag = p_low = p_high = Fraction(0)
    for a, b, c in zip(w, lo, hi):
        fa, fb, fc = Fraction(a), Fraction(b), Fraction(c)
        sl, sh = (fb, fc) if fa >= 0 else (fc, fb)
        low += fa * sl
        high += fa * sh
        mag += abs(fa) * max(abs(fb), abs(fc))
        p_low += abs(fa * sl)
        p_high += abs(fa * sh)
    return True, low, high, mag, p_low, p_high


def gamma(n: int) -> Fraction:
    return Fraction(n, 2**53 - n)


def bound(n: int, mag: Fraction) -> Fraction:
    """The distance bound of dotEnclosure_master."""
    return (2 * gamma(n) * mag * (1 + Fraction(1, 2**18)) + mag / 2**50
            + Fraction(n + 1, 2**1071))


def nearest(w, lo, hi):
    """The sign-split sums in binary64 rounded to nearest, in the programs' order from 0."""
    low = high = 0.0
    for a, b, c in zip(w, lo, hi):
        low += a * (b if a >= 0 else c)
        high += a * (c if a >= 0 else b)
    return low, high


def random_float(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def corpus(rng: random.Random):
    """Named cases: those of the check of the interval dot product, the sums 1 + 2^-54 and
    2^53 + 1 - 2^53 that binary64 rounds inward, magnitudes on both sides of the thresholds
    2^1021 (1 - 2^-20) and 2^1021, sums whose exact value cancels far below S, sums of 128 products
    of magnitude 1, and random inputs."""
    one_up = unbits(0x3FF0000000000001)
    below = unbits(bits(float(ACCEPT)) - 1)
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
        ("underflow of every product", [MIN_SUB] * 4, [0.25] * 4, [0.25] * 4),
        ("normal-subnormal boundary", [MIN_NORMAL, MIN_NORMAL], [0.5, -0.25], [0.5, -0.25]),
        ("product below the normal range", [2.0**-52], [MIN_NORMAL], [MIN_NORMAL]),
        ("largest finite", [MAXF], [1.0], [1.0]),
        ("largest finite, cancelling", [MAXF, -MAXF], [0.5, 0.5], [0.5, 0.5]),
        ("product overflow", [1e308], [10.0], [10.0]),
        ("sum overflow", [1.0, 1.0], [MAXF, MAXF], [MAXF, MAXF]),
        ("2^897 at the interval dot product's acceptance limit", [2.0**800], [-2.0**97], [2.0**97]),
        ("S below 2^1021 (1 - 2^-20)", [below], [1.0], [1.0]),
        ("S = 2^1021 (1 - 2^-20)", [float(ACCEPT)], [-1.0], [1.0]),
        ("S = 2^1021 - 2^968", [2.0**1021 - 2.0**968], [1.0], [1.0]),
        ("S = 2^1021", [2.0**1021], [1.0], [1.0]),
        ("S = 2^1021, cancelling", [2.0**1020, -2.0**1020], [1.0, 1.0], [1.0, 1.0]),
        ("S = 2^1022", [2.0**1021, 2.0**1021], [1.0, -1.0], [1.0, -1.0]),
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
    for n in (1, 2, 5, 10, 50, 128, 200, 1000):
        for k in range(12):
            w = [random_float(rng, -20, 20) for _ in range(n)]
            c = [random_float(rng, -20, 20) for _ in range(n)]
            width = [0.0 if k % 3 == 0 else abs(random_float(rng, -60, 0)) * abs(x) for x in c]
            cases.append((f"random n={n}", w, [x - r for x, r in zip(c, width)],
                          [x + r for x, r in zip(c, width)]))
    for n in (128, 1024, 4096):
        cases.append((f"half-unit ties n={n}", [1.0] * n, [1.0] + [2.0**-53] * (n - 1),
                      [1.0] + [2.0**-53] * (n - 1)))
    cases.append(("one wide interval", [1.0], [-2.0**30], [1.0]))
    for k in range(12):
        w = [rng.choice((1.0, -1.0)) * rng.uniform(0.5, 1.0) for _ in range(128)]
        z = [rng.uniform(-1.0, 1.0) for _ in range(128)]
        scale = sum(abs(Fraction(a) * Fraction(b)) for a, b in zip(w, z))
        w = [a / float(scale) for a in w]
        cases.append(("128 products, S near 1", w, z, z))
    for n in (5, 50, 500):
        for k in range(12):
            w = [random_float(rng, -10, 10) for _ in range(n)]
            c = [random_float(rng, -10, 10) for _ in range(n)]
            width = [abs(x) * rng.uniform(0.1, 3.0) for x in c]
            cases.append((f"wide intervals n={n}", w, [x - r for x, r in zip(c, width)],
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


def timing(host: Host, module: str, export: str, rng: random.Random) -> list[str]:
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
            command = [host.host, "call", module, export, "list:i64,f64,f64"] + paths
            seconds = []
            for _ in range(3):
                start = time.perf_counter()
                out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
                seconds.append(time.perf_counter() - start)
            lines.append(f"  {export}, n = {n}: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    return lines


def show(q: Fraction) -> str:
    """An exact value: in units of 2^-1074 below the normal range, in units of 2^1023 above the
    largest float, and otherwise as the nearest float, marked when inexact."""
    if q != 0 and abs(q) < Fraction(MIN_NORMAL):
        return f"{q * 2**1074} 2^-1074"
    if abs(q) > Fraction(MAXF):
        return f"{float(q / 2**1023)!r} 2^1023"
    return ("" if Fraction(float(q)) == q else "about ") + repr(float(q))


def median(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("reference")
    args = parser.parse_args()
    host = Host(args.host, args.jobs)
    inflated = host.load(args.module)
    reference = host.load(args.reference)
    rng = random.Random(20261204)
    cases = corpus(rng)
    keys = [(host.add(inflated, "dotEnclosure", w, lo, hi),
             host.add(reference, "intervalDot", w, lo, hi)) for _, w, lo, hi in cases]
    stats = subprocess.run(host.command(inflated, "dotEnclosure", [1.0, -2.0], [0.0, 1.0],
                                        [1.0, 3.0], "call-stats"),
                           capture_output=True, text=True, check=True).stdout.split("\n")
    results = host.run()
    failures = []
    counts = {0: 0, 1: 0, 3: 0}
    ref_counts = {0: 0, 1: 0, 3: 0}
    ratio = []
    by_kind: dict[str, list[float]] = {}
    rows = []
    near_limit = []
    for (label, w, lo, hi), (ki, kr) in zip(cases, keys):
        status, lo_bits, hi_bits = results[ki]
        ref_status, ref_lo_bits, ref_hi_bits = results[kr]
        r_lo, r_hi = unbits(lo_bits), unbits(hi_bits)
        valid, low, high, mag, p_low, p_high = exact(w, lo, hi)
        n = len(w)
        if status not in counts:
            failures.append(f"{label}: status {status}")
            continue
        counts[status] += 1
        ref_counts[ref_status] = ref_counts.get(ref_status, 0) + 1
        if (status == 3) != (not valid):
            failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        if status == 0:
            if not (math.isfinite(r_lo) and math.isfinite(r_hi) and r_lo <= r_hi):
                failures.append(f"{label}: accepted with ends {r_lo!r}, {r_hi!r}")
                continue
            if not (Fraction(r_lo) <= low and high <= Fraction(r_hi)):
                failures.append(f"{label}: [{r_lo!r}, {r_hi!r}] misses [{float(low)!r}, {float(high)!r}]")
            b = bound(n, mag)
            d_lo, d_hi = low - Fraction(r_lo), Fraction(r_hi) - high
            if d_lo > b or d_hi > b:
                failures.append(f"{label}: distance {float(max(d_lo, d_hi)):.3g} over bound {float(b):.3g}")
            ratio.append(float(max(d_lo, d_hi) / b))
            by_kind.setdefault(label.split(" n=")[0], []).append(float(max(d_lo, d_hi) / b))
        if status == 1 and not (valid and mag > ACCEPT):
            failures.append(f"{label}: status 1 with S = {float(mag) if valid else 'invalid'}")
        if valid and mag <= ACCEPT and status != 0:
            failures.append(f"{label}: S = {float(mag):.3g} <= 2^1021 (1 - 2^-20) but status {status}")
        if valid and mag > REJECT and status != 1:
            failures.append(f"{label}: S = {float(mag):.3g} > 2^1021 but status {status}")
        if n == 0 and valid and (status, lo_bits, hi_bits) != (0, 0, 0):
            failures.append(f"{label}: {status} {lo_bits} {hi_bits} for the empty input")
        if valid and status != ref_status:
            near_limit.append((label, float(mag), status, ref_status))
        if valid and n > 0 and status == 0 and ref_status == 0:
            q_lo, q_hi = unbits(ref_lo_bits), unbits(ref_hi_bits)
            s_lo, s_hi = nearest(w, lo, hi)
            budget = gamma(n) * mag + Fraction(n, 2**1074)
            actual = max(abs(Fraction(s_lo) - low), abs(Fraction(s_hi) - high))
            specific = min(gamma(n) * p_low, gamma(n) * p_high) + Fraction(n, 2**1074)
            rows.append({
                "label": label.split(" n=")[0], "n": n,
                "excess": (Fraction(r_hi) - Fraction(r_lo)) - (high - low),
                "ref_excess": (Fraction(q_hi) - Fraction(q_lo)) - (high - low),
                "budget": budget, "actual": actual, "specific": specific,
                "mag": mag, "exact": max(abs(low), abs(high)),
            })

    print(f"dotEnclosure: {len(cases)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"3 in {counts[3]}")
    print(f"intervalDot on the same cases: status 0 in {ref_counts.get(0, 0)}, 1 in "
          f"{ref_counts.get(1, 0)}, 3 in {ref_counts.get(3, 0)}")
    print("valid cases with different statuses (S, dotEnclosure, intervalDot):")
    for label, mag, s1, s2 in near_limit:
        print(f"  {label}: S = {mag:.4g}, {s1}, {s2}")
    print("compiling the modules: " + ", ".join(
        f"{Path(m).name} {s:.3f} s" for m, s in host.compile_seconds.items()))
    print("call-stats of dotEnclosure on two terms: "
          + " ".join(s for s in stats if s.startswith("stats")))
    if ratio:
        print(f"largest distance over the bound of dotEnclosure_master: {max(ratio):.3g}")
    print(f"g_128 = 128 / (2^53 - 128) = {float(gamma(128)):.4g}; in binary32, "
          f"128 / (2^24 - 128) = {128 / (2**24 - 128):.4g}")
    print("accepted by both, by kind: median and largest ratio of the excess width of dotEnclosure "
          "over that of intervalDot; median ratio of the error bound g_n S + n 2^-1074 over the "
          "largest error of the two sums rounded to nearest (cases with nonzero error); median "
          "ratio, and the largest, of the bound with S over the bound with an end's own magnitude sum, "
          "for the end with the smaller sum; median excess "
          "width of dotEnclosure over S and over the larger exact end")
    groups: dict[str, list[dict]] = {}
    for r in rows:
        groups.setdefault(r["label"], []).append(r)
    for label in sorted(groups):
        g = groups[label]
        wr = [float(r["excess"] / r["ref_excess"]) for r in g if r["ref_excess"] > 0]
        br = [float(r["budget"] / r["actual"]) for r in g if r["actual"] > 0]
        sr = [float(r["budget"] / r["specific"]) for r in g if r["specific"] > 0]
        rs = [float(r["excess"] / r["mag"]) for r in g if r["mag"] > 0]
        re = [float(r["excess"] / r["exact"]) if r["exact"] > 0 else math.inf for r in g]
        parts = [f"  {label} ({len(g)}):"]
        parts.append(f"width {median(wr):.3g}, {max(wr):.3g}" if wr else "width -")
        parts.append(f"bound/error {median(br):.3g}" if br else "bound/error -")
        parts.append(f"envelope {median(sr):.4g}, {max(sr):.4g}" if sr else "envelope -")
        parts.append(f"excess/S {median(rs):.3g}" if rs else "excess/S -")
        parts.append(f"excess/|end| {median(re):.3g}")
        print(" ".join(parts))
    print("largest distance over the bound by kind:")
    for label in sorted(by_kind):
        print(f"  {label}: {max(by_kind[label]):.6g}")
    print("examples: exact range; sums rounded to nearest; intervalDot; dotEnclosure")
    shown = {"1 + 2^-54", "2^53 + 1 - 2^53", "signed weights", "subnormal products",
             "underflow of every product", "largest finite, cancelling", "S = 2^1021 (1 - 2^-20)",
             "S = 2^1021", "sum overflow", "reversed ends", "empty", "one wide interval",
             "half-unit ties n=4096"}
    for (label, w, lo, hi), (ki, kr) in zip(cases, keys):
        if label not in shown:
            continue
        valid, low, high, *_ = exact(w, lo, hi)
        if valid:
            rng_text = show(low) if low == high else f"[{show(low)}, {show(high)}]"
            n_lo, n_hi = nearest(w, lo, hi)
            near_text = f"[{n_lo!r}, {n_hi!r}]"
        else:
            rng_text, near_text = "invalid", "-"
        a, b = results[kr], results[ki]
        print(f"  {label}: {rng_text}; {near_text}; {a[0]} [{unbits(a[1])!r}, {unbits(a[2])!r}]; "
              f"{b[0]} [{unbits(b[1])!r}, {unbits(b[2])!r}]")
    print("time of one call in the host, process start and module load included:")
    for module, export in ((inflated, "dotEnclosure"), (reference, "intervalDot")):
        for line in timing(host, module, export, rng):
            print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
