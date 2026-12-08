# /// script
# requires-python = ">=3.12"
# ///
"""The interval affine maps of the module liblinalgaffine against exact rational arithmetic.

Calls the exports intervalAffine and intervalMatVec of build/verified/liblinalgaffine.wasm in the
Wasmtime host on a deterministic corpus, with the arrays passed as files, and compares each result
with the exact values that Python's fractions compute from the binary64 inputs: the validity of
the input, the exact coordinate ranges W+ l + W- u + b and W+ u + W- l + b, and the magnitude
S_i = sum_j |W_ij| max(|l_j|, |u_j|) of each row.  It requires the clauses of intervalAffine_master
and intervalMatVec_master: status 0, 1, or 3; status 3 exactly for invalid input; empty arrays
unless the status is 0; for status 0, m finite ordered ends that bracket the exact ranges and lie
within (n + 1) ((S_i + |b_i|) 2^-49 + 2^-1071) of them, n (S_i 2^-49 + 2^-1071) for the map without
bias; status 1 only for valid input with a row above 2^898; and acceptance when every row is at
most 2^898.  It also computes binary64's sign-split rows rounded to nearest, with the bias added
last, counts the coordinates in which they miss the exact range, reports the distances of the
ends in units of S_i 2^-53 and against the proved bound, the host's allocation counters, and the
time of a call on layers up to 512 by 512.
Usage: uv run tests/linalgaffine/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with
--jobs N and four without.  Fails on any violated clause."""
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
NAN = math.nan
INF = math.inf


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def ratio_float(q: Fraction) -> float:
    return math.inf if q >= MAXF else float(q)


class Host:
    """Calls of the exports with file arguments, run `jobs` at a time on the module that the host
    compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, work: Path, jobs: int):
        self.host, self.module, self.work = host, str(Path(module).with_suffix(".cwasm")), work
        self.jobs = jobs
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []

    def file(self, xs) -> str:
        p = self.work / f"a{len(list(self.work.iterdir()))}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, export, arrays, *dims, mode="call"):
        return ([self.host, mode, self.module, export, "list:i64,array-u64,array-u64"] +
                [self.file(xs) for xs in arrays] + [f"i64:{d}" for d in dims])

    def add(self, export, arrays, *dims) -> int:
        self.calls.append(self.command(export, arrays, *dims))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def parse(words: list[int], m_out: int):
    """The status and the two arrays of the host's output, whose arrays hold equally many words."""
    status, rest = words[0], words[1:]
    k = len(rest) // 2
    return status, [unbits(w) for w in rest[:k]], [unbits(w) for w in rest[k:]]


def exact(W, b, lo, hi, m, n, bias: bool):
    """Validity, and for valid input the exact ranges and the magnitude of each row."""
    valid = (m < 2**32 and n < 2**32 and len(W) == m * n and len(lo) == n and len(hi) == n and
             all(math.isfinite(x) for x in W) and
             all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(lo, hi)) and
             (not bias or (len(b) == m and all(math.isfinite(x) for x in b))))
    if not valid:
        return False, None
    fl, fu = [Fraction(x) for x in lo], [Fraction(x) for x in hi]
    rows = []
    for i in range(m):
        low = high = mag = Fraction(0)
        for j in range(n):
            w = Fraction(W[i * n + j])
            low += w * (fl[j] if w >= 0 else fu[j])
            high += w * (fu[j] if w >= 0 else fl[j])
            mag += abs(w) * max(abs(fl[j]), abs(fu[j]))
        c = Fraction(b[i]) if bias else Fraction(0)
        rows.append((low + c, high + c, mag, abs(c)))
    return True, rows


def naive(W, b, lo, hi, m, n, bias: bool):
    out = []
    for i in range(m):
        low = high = 0.0
        for j in range(n):
            w = W[i * n + j]
            low += w * (lo[j] if w >= 0 else hi[j])
            high += w * (hi[j] if w >= 0 else lo[j])
        if bias:
            low, high = low + b[i], high + b[i]
        out.append((low, high))
    return out


def rnd(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def layer(rng, m, n, wexp=(-8, 8), zexp=(-8, 8), width=True, zero_frac=0.0):
    W = [0.0 if rng.random() < zero_frac else rnd(rng, *wexp) for _ in range(m * n)]
    b = [rnd(rng, *wexp) for _ in range(m)]
    c = [rnd(rng, *zexp) for _ in range(n)]
    r = [abs(rnd(rng, -40, 0)) * abs(x) if width else 0.0 for x in c]
    return W, b, [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)], m, n


def corpus(rng: random.Random):
    cases = []
    for size in (1, 4, 32, 128):
        for k in range(3):
            cases.append((f"{size} channels", *layer(rng, size, size, width=k > 0, zero_frac=0.2 * k)))
    for m, n in ((1, 128), (128, 1), (7, 33), (64, 16), (3, 200)):
        cases.append((f"{m} x {n}", *layer(rng, m, n)))
    for k in range(6):
        n = rng.randint(2, 40)
        big = [rnd(rng, 30, 40) for _ in range(n)]
        W = big + [-x for x in big] + [1.0]
        z = [1.0] * (2 * n) + [rnd(rng, -5, 5)]
        cases.append(("cancelling row", W, [0.0], z, z, 1, 2 * n + 1))
    for k in range(6):
        cases.append(("near the overflow", *layer(rng, 3, 3, wexp=(500, 511), zexp=(500, 511))))
    for k in range(4):
        cases.append(("tiny products", *layer(rng, 4, 6, wexp=(-1074, -1000), zexp=(-30, 0))))
    cases += [
        ("no rows", [], [], [1.0, 2.0], [1.5, 2.5], 0, 2),
        ("no columns", [], [1.0, -2.0, 0.0], [], [], 3, 0),
        ("empty", [], [], [], [], 0, 0),
        ("bias overflow", [1.0], [MAXF], [MAXF / 2], [MAXF / 2], 1, 1),
        ("product overflow", [2.0], [0.0], [MAXF], [MAXF], 1, 1),
        ("sum overflow", [1.0, 1.0], [0.0], [MAXF, MAXF], [MAXF, MAXF], 1, 2),
        ("NaN weight", [NAN], [0.0], [1.0], [1.0], 1, 1),
        ("infinite bias", [1.0], [INF], [1.0], [1.0], 1, 1),
        ("infinite end", [1.0], [0.0], [-INF], [1.0], 1, 1),
        ("reversed ends", [1.0], [0.0], [2.0], [1.0], 1, 1),
        ("W too long", [1.0, 2.0, 3.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2),
        ("W too short", [1.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2),
        ("b too short", [1.0, 2.0], [], [1.0], [1.0], 2, 1),
        ("lo too short", [1.0, 2.0], [0.0], [1.0], [1.0, 2.0], 1, 2),
        ("wrapping dimensions", [], [], [1.0, 2.0], [1.0, 2.0], 2**63, 2),
        ("dimension 2^32", [], [], [], [], 2**32, 0),
    ]
    return cases


def check_result(label, export, words, W, b, lo, hi, m, n, failures, stats, s=None):
    bias = export != "intervalMatVec"
    status, rlo, rhi = parse(words, m)
    if s is None:
        valid, rows = exact(W, b, lo, hi, m, n, bias)
    else:
        valid = (m < 2**32 and n < 2**32 and s < 2**32 and len(W) == m * n and len(b) == m and
                 len(lo) == s * n and len(hi) == s * n and all(math.isfinite(x) for x in W + b) and
                 all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(lo, hi)))
        rows, nv = [], []
        for k in range(s if valid else 0):
            rows += exact(W, b, lo[k * n:(k + 1) * n], hi[k * n:(k + 1) * n], m, n, True)[1]
            nv += naive(W, b, lo[k * n:(k + 1) * n], hi[k * n:(k + 1) * n], m, n, True)
        m = s * m if valid else m
    if status not in (0, 1, 3):
        failures.append(f"{label} {export}: status {status}")
        return
    stats.setdefault(export, {0: 0, 1: 0, 3: 0})[status] += 1
    if (status == 3) != (not valid):
        failures.append(f"{label} {export}: status {status} for {'valid' if valid else 'invalid'} input")
    if status != 0 and (rlo or rhi):
        failures.append(f"{label} {export}: arrays with status {status}")
    if valid:
        big = [row for row in rows if row[2] + row[3] > 2**898]
        if status == 1 and not big:
            failures.append(f"{label} {export}: status 1 with every row at most 2^898")
        if not big and status != 0:
            failures.append(f"{label} {export}: status {status} with every row at most 2^898")
    if status != 0:
        return
    if s is None:
        nv = naive(W, b, lo, hi, m, n, bias)
    if len(rlo) != m or len(rhi) != m:
        failures.append(f"{label} {export}: {len(rlo)} and {len(rhi)} ends for {m} rows")
        return
    for i, (low, high, mag, cb) in enumerate(rows):
        a, c = rlo[i], rhi[i]
        if not (math.isfinite(a) and math.isfinite(c) and a <= c):
            failures.append(f"{label} {export} row {i}: ends {a!r}, {c!r}")
            continue
        if not (Fraction(a) <= low and high <= Fraction(c)):
            failures.append(f"{label} {export} row {i}: [{a!r}, {c!r}] misses [{float(low)}, {float(high)}]")
        steps = n + 1 if bias else n
        bound = steps * ((mag + cb) / 2**49 + Fraction(1, 2**1071))
        d = max(low - Fraction(a), Fraction(c) - high)
        if d > bound:
            failures.append(f"{label} {export} row {i}: distance {float(d):.3g} over bound {float(bound):.3g}")
        if bound > 0:
            unit = (mag + cb) / 2**53 if mag + cb > 0 else Fraction(1, 2**1074)
            stats.setdefault("ratio", []).append(float(d / bound))
            stats.setdefault(("units", label.split(" #")[0]), []).append(ratio_float(d / unit))
    for (low, high, _, _), (nl, nh) in zip(rows, nv):
        stats.setdefault("coords", 0)
        stats["coords"] += 1
        if math.isfinite(nl) and math.isfinite(nh) and not (Fraction(nl) <= low and high <= Fraction(nh)):
            stats.setdefault(("naive", label), 0)
            stats[("naive", label)] += 1
            stats["missed"] = stats.get("missed", 0) + 1


def batches(rng: random.Random):
    """Batches of s inputs, each of n intervals, stored one after another."""
    out = []
    for m, n, s in ((1, 1, 1), (4, 4, 3), (32, 32, 8), (128, 16, 4), (16, 128, 2), (3, 7, 0)):
        W, b, _, _, _, _ = layer(rng, m, n)
        _, _, lo, hi, _, _ = layer(rng, 1, s * n)
        out.append((f"batch {m} x {n}, {s} inputs", W, b, lo, hi, m, n, s))
    out += [
        ("batch with an overflowing input", [1.0], [MAXF], [1.0, MAXF / 2], [1.0, MAXF / 2], 1, 1, 2),
        ("batch with lo too long", [1.0, 2.0], [0.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0], 1, 2, 2),
        ("batch with reversed ends", [1.0], [0.0], [2.0, 1.0], [1.0, 3.0], 1, 1, 2),
        ("batch of 2^32 inputs", [], [], [], [], 0, 0, 2**32),
    ]
    return out


def timing(host: Host, rng: random.Random) -> list[str]:
    lines = []
    for size in (0, 32, 128, 512):
        W, b, lo, hi, m, n = layer(rng, size, size)
        command = host.command("intervalAffine", (W, b, lo, hi), m, n)
        seconds = []
        for _ in range(3):
            start = time.perf_counter()
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            seconds.append(time.perf_counter() - start)
        lines.append(f"  {size} x {size}: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        host = Host(args.host, args.module, Path(d), args.jobs)
        rng = random.Random(20261205)
        cases = corpus(rng)
        keys = []
        for label, W, b, lo, hi, m, n in cases:
            keys.append((host.add("intervalAffine", (W, b, lo, hi), m, n),
                         host.add("intervalMatVec", (W, lo, hi), m, n)))
        bcases = batches(rng)
        bkeys = [host.add("intervalAffineBatch", (W, b, lo, hi), m, n, s)
                 for _, W, b, lo, hi, m, n, s in bcases]
        results = host.run()
        failures: list[str] = []
        stats: dict = {}
        for (label, W, b, lo, hi, m, n), (ka, km) in zip(cases, keys):
            check_result(label, "intervalAffine", results[ka], W, b, lo, hi, m, n, failures, stats)
            check_result(label, "intervalMatVec", results[km], W, b, lo, hi, m, n, failures, stats)
        for (label, W, b, lo, hi, m, n, s), k in zip(bcases, bkeys):
            check_result(label, "intervalAffineBatch", results[k], W, b, lo, hi, m, n, failures,
                         stats, s)
        allocs = subprocess.run(host.command("intervalAffine", ([1.0, -2.0], [0.5], [0.0, 1.0], [1.0, 3.0]),
                                             1, 2, mode="call-stats"), capture_output=True, text=True,
                                check=True).stdout.split("\n")
        print(f"{len(cases)} inputs, each through intervalAffine and intervalMatVec, and "
              f"{len(bcases)} batches through intervalAffineBatch")
        for export in ("intervalAffine", "intervalMatVec", "intervalAffineBatch"):
            s = stats[export]
            print(f"  {export}: status 0 in {s[0]}, 1 in {s[1]}, 3 in {s[3]}")
        print(f"compiling the module: {host.compile_seconds:.3f} s; call-stats of intervalAffine on "
              f"one row of two columns: {' '.join(x for x in allocs if x.startswith('stats'))}")
        print(f"binary64's sign-split rows rounded to nearest miss the exact range in "
              f"{stats.get('missed', 0)} of {stats.get('coords', 0)} accepted coordinates")
        print("distance of the accepted ends from the exact ends in units of (S_i + |b_i|) 2^-53, "
              "median and largest by kind")
        for key in sorted(k for k in stats if isinstance(k, tuple) and k[0] == "units"):
            v = sorted(stats[key])
            print(f"  {key[1]}: {v[len(v) // 2]:.3g}, {v[-1]:.3g} ({len(v)} rows)")
        if stats.get("ratio"):
            print(f"largest distance over the bound of the master theorems: {max(stats['ratio']):.3g}")
        print("time of one call of intervalAffine, process start and module load included:")
        for line in timing(host, rng):
            print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
