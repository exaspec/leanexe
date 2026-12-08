# /// script
# requires-python = ">=3.12"
# ///
"""The interval affine map by error inflation of liblinalginflatedaffine against exact rational
arithmetic and against the outward-rounded intervalAffine of liblinalgaffine.

Calls the export intervalAffineInflated of MODULE and the export intervalAffine of REFERENCE in the
Wasmtime host on one deterministic corpus, with the arrays passed as files, and compares each
result with the exact values that Python's fractions compute from the binary64 inputs: the
validity of the input, the exact coordinate ranges W+ l + W- u + b and W+ u + W- l + b, and the
magnitude S_i = sum_j |W_ij| max(|l_j|, |u_j|) of each row.  It requires every clause of
intervalAffineInflated_master: status 0, 1, or 3; status 3 exactly for invalid input; empty arrays
unless the status is 0; for status 0, m finite ordered ends that bracket the exact ranges and lie
within 2 g_n S_i (1 + 2^-17) + (S_i + |b_i|) 2^-49 + (n + 2) 2^-1071 of them, g_n = n / (2^53 - n);
acceptance when every row has S_i <= 2^1021 (1 - 2^-20) and S_i + |b_i| <= 2^1023, so status 1
only for valid input with a row beyond one of these; and status 1 for valid input with a row of
S_i > 2^1021.  It reports,
against intervalAffine on the same inputs, the statuses, the excess widths of the coordinates
accepted by both, the a priori error bound of each row against the error of its sums rounded to
nearest, the shared magnitude envelope against each end's own, the host's allocation counters, and
the time of a call on layers up to 512 by 512.
Usage: uv run tests/linalginflatedaffine/check.py [--jobs N] HOST MODULE REFERENCE.  It runs N
calls at a time with --jobs N and four without.  Fails on any violated clause of
intervalAffineInflated_master."""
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
ACCEPT = Fraction(2**1021) * (1 - Fraction(1, 2**20))
REJECT = Fraction(2**1021)
BIAS = Fraction(2**1023)


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls of the exports with file arguments, run `jobs` at a time on modules that the host
    compiles once to their names with the suffix .cwasm."""

    def __init__(self, host: str, work: Path, jobs: int):
        self.host, self.work, self.jobs = host, work, jobs
        self.compile_seconds: dict[str, float] = {}
        self.calls: list[list[str]] = []
        self.files = 0

    def load(self, module: str) -> str:
        out = str(Path(module).with_suffix(".cwasm"))
        start = time.perf_counter()
        subprocess.run([self.host, "compile", module, out], check=True)
        self.compile_seconds[Path(module).name] = time.perf_counter() - start
        return out

    def file(self, xs) -> str:
        self.files += 1
        p = self.work / f"a{self.files}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, module, export, arrays, *dims, mode="call"):
        return ([self.host, mode, module, export, "list:i64,array-u64,array-u64"] +
                [self.file(xs) for xs in arrays] + [f"i64:{d}" for d in dims])

    def add(self, module, export, arrays, *dims) -> int:
        self.calls.append(self.command(module, export, arrays, *dims))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def parse(words: list[int]):
    """The status and the two arrays of the host's output, whose arrays hold equally many words."""
    status, rest = words[0], words[1:]
    k = len(rest) // 2
    return status, [unbits(w) for w in rest[:k]], [unbits(w) for w in rest[k:]]


def exact(W, b, lo, hi, m, n):
    """Validity, and for valid input each row's exact ends with the bias, S_i, |b_i|, the ends
    without the bias, and the sums of the magnitudes of the products with each end's points."""
    valid = (m < 2**32 and n < 2**32 and len(W) == m * n and len(lo) == n and len(hi) == n and
             len(b) == m and all(math.isfinite(x) for x in W + b) and
             all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(lo, hi)))
    if not valid:
        return False, None
    fl, fu = [Fraction(x) for x in lo], [Fraction(x) for x in hi]
    rows = []
    for i in range(m):
        low = high = mag = pl = ph = Fraction(0)
        for j in range(n):
            w = Fraction(W[i * n + j])
            a, c = (fl[j], fu[j]) if w >= 0 else (fu[j], fl[j])
            low += w * a
            high += w * c
            mag += abs(w) * max(abs(fl[j]), abs(fu[j]))
            pl += abs(w * a)
            ph += abs(w * c)
        cb = Fraction(b[i])
        rows.append((low + cb, high + cb, mag, abs(cb), low, high, pl, ph))
    return True, rows


def nearest(W, lo, hi, m, n):
    """Each row's sign-split sums in binary64 rounded to nearest from 0, in the programs' order."""
    out = []
    for i in range(m):
        low = high = 0.0
        for j in range(n):
            w = W[i * n + j]
            low += w * (lo[j] if w >= 0 else hi[j])
            high += w * (hi[j] if w >= 0 else lo[j])
        out.append((low, high))
    return out


def gamma(n: int) -> Fraction:
    return Fraction(n, 2**53 - n)


def bound(n: int, mag: Fraction, cb: Fraction) -> Fraction:
    """The distance bound of intervalAffineInflated_master."""
    return (2 * gamma(n) * mag * (1 + Fraction(1, 2**17)) + (mag + cb) / 2**49
            + Fraction(n + 2, 2**1071))


def rnd(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def layer(rng, m, n, wexp=(-8, 8), zexp=(-8, 8), width=True, zero_frac=0.0, wide=False):
    W = [0.0 if rng.random() < zero_frac else rnd(rng, *wexp) for _ in range(m * n)]
    b = [rnd(rng, *wexp) for _ in range(m)]
    c = [rnd(rng, *zexp) for _ in range(n)]
    if wide:
        r = [abs(x) * rng.uniform(0.1, 3.0) for x in c]
    else:
        r = [abs(rnd(rng, -40, 0)) * abs(x) if width else 0.0 for x in c]
    return W, b, [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)], m, n


def corpus(rng: random.Random):
    """The kinds of input of the check of intervalAffine, wide boxes, rows of half-unit ties, rows
    at the thresholds of acceptance and rejection, biases up to and beyond 2^1023 - S_i, and
    invalid shapes."""
    cases = []
    for size in (1, 4, 32, 128):
        for k in range(3):
            cases.append((f"{size} channels", *layer(rng, size, size, width=k > 0, zero_frac=0.2 * k)))
    for m, n in ((1, 128), (128, 1), (7, 33), (64, 16), (3, 200)):
        cases.append((f"{m} x {n}", *layer(rng, m, n)))
    for size in (4, 32, 128):
        cases.append(("wide boxes", *layer(rng, size, size, wide=True)))
    for k in range(6):
        n = rng.randint(2, 40)
        big = [rnd(rng, 30, 40) for _ in range(n)]
        W = big + [-x for x in big] + [1.0]
        z = [1.0] * (2 * n) + [rnd(rng, -5, 5)]
        cases.append(("cancelling row", W, [0.0], z, z, 1, 2 * n + 1))
    for n in (128, 1024):
        cases.append(("half-unit ties", [1.0] * n, [0.0], [1.0] + [2.0**-53] * (n - 1),
                      [1.0] + [2.0**-53] * (n - 1), 1, n))
    for k in range(6):
        cases.append(("near the overflow", *layer(rng, 3, 3, wexp=(500, 511), zexp=(500, 511))))
    for k in range(4):
        cases.append(("tiny products", *layer(rng, 4, 6, wexp=(-1074, -1000), zexp=(-30, 0))))
    acc = float(ACCEPT)
    cases += [
        ("row at the acceptance threshold", [acc], [0.0], [-1.0], [1.0], 1, 1),
        ("row and bias at the threshold", [acc / 2], [acc / 2], [1.0], [1.0], 1, 1),
        ("row at 2^1021", [2.0**1021], [0.0], [1.0], [1.0], 1, 1),
        ("row cancelling above 2^1021", [1.0, 1.0, 2.0**1021, -2.0**1021], [0.0, 0.0],
         [0.5, 0.5], [0.5, 0.5], 2, 2),
        ("large bias", [1.0], [MAXF / 2], [1.0], [1.0], 1, 1),
        ("bias at 2^1023 - S", [1.0], [2.0**1023 - 2.0**970], [2.0**970], [2.0**970], 1, 1),
        ("negative bias at 2^1023 - S", [1.0], [-(2.0**1023 - 2.0**970)], [-2.0**970],
         [2.0**970], 1, 1),
        ("bias 2^1023 on a zero row", [0.0], [2.0**1023], [1.0], [1.0], 1, 1),
        ("row at the threshold, bias to 2^1023", [acc], [2.0**1023 - acc], [1.0], [1.0], 1, 1),
        ("row at the threshold, negative bias to 2^1023", [acc], [-(2.0**1023 - acc)], [-1.0],
         [1.0], 1, 1),
        ("one row of three with a bias near 2^1023", [1.0, -2.0, 0.5, 1.0, -1.0, 2.0],
         [1.0, -(2.0**1023 - 2.0**970), 0.5], [-1.0, 0.5], [1.0, 1.5], 3, 2),
        ("bias 1.5 * 2^1023", [1.0], [1.5 * 2.0**1023], [1.0], [1.0], 1, 1),
        ("largest finite bias", [1.0], [MAXF], [1.0], [1.0], 1, 1),
        ("largest finite bias on a zero row", [0.0], [-MAXF], [1.0], [1.0], 1, 1),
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
        ("b too short", [1.0, 2.0], [], [1.0], [1.0], 2, 1),
        ("lo too short", [1.0, 2.0], [0.0], [1.0], [1.0, 2.0], 1, 2),
        ("wrapping dimensions", [], [], [1.0, 2.0], [1.0, 2.0], 2**63, 2),
        ("dimension 2^32", [], [], [], [], 2**32, 0),
    ]
    return cases


def median(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2]


def timing(host: Host, modules, rng: random.Random) -> list[str]:
    lines = []
    for size in (0, 32, 128, 512):
        W, b, lo, hi, m, n = layer(rng, size, size)
        for module, export in modules:
            command = host.command(module, export, (W, b, lo, hi), m, n)
            seconds = []
            for _ in range(3):
                start = time.perf_counter()
                out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
                seconds.append(time.perf_counter() - start)
            lines.append(f"  {export}, {size} x {size}: {sorted(seconds)[1]:.3f} s, "
                         f"status {out.split()[0]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("reference")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        host = Host(args.host, Path(d), args.jobs)
        inflated = host.load(args.module)
        reference = host.load(args.reference)
        rng = random.Random(20261206)
        cases = corpus(rng)
        keys = [(host.add(inflated, "intervalAffineInflated", (W, b, lo, hi), m, n),
                 host.add(reference, "intervalAffine", (W, b, lo, hi), m, n))
                for _, W, b, lo, hi, m, n in cases]
        results = host.run()
        failures: list[str] = []
        counts = {0: 0, 1: 0, 3: 0}
        ref_counts = {0: 0, 1: 0, 3: 0}
        differ = []
        ratio = []
        by_kind: dict[str, list[float]] = {}
        rows_out: dict[str, list[dict]] = {}
        coords = 0
        for (label, W, b, lo, hi, m, n), (ki, kr) in zip(cases, keys):
            status, rlo, rhi = parse(results[ki])
            ref_status, qlo, qhi = parse(results[kr])
            valid, rows = exact(W, b, lo, hi, m, n)
            if status not in counts:
                failures.append(f"{label}: status {status}")
                continue
            counts[status] += 1
            ref_counts[ref_status] = ref_counts.get(ref_status, 0) + 1
            if (status == 3) != (not valid):
                failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
            if status != 0 and (rlo or rhi):
                failures.append(f"{label}: arrays with status {status}")
            if valid:
                over = [r for r in rows if r[2] > ACCEPT or r[2] + r[3] > BIAS]
                if not over and status != 0:
                    failures.append(f"{label}: status {status} with every row of S_i at most "
                                    "2^1021 (1 - 2^-20) and S_i + |b_i| at most 2^1023")
                if any(r[2] > REJECT for r in rows) and status != 1:
                    failures.append(f"{label}: status {status} with a row of S_i > 2^1021")
                if status != ref_status:
                    differ.append((label, max((float(r[2] + r[3]) for r in rows), default=0.0),
                                   status, ref_status))
            if status != 0:
                continue
            if len(rlo) != m or len(rhi) != m:
                failures.append(f"{label}: {len(rlo)} and {len(rhi)} ends for {m} rows")
                continue
            nv = nearest(W, lo, hi, m, n)
            for i, (low, high, mag, cb, l0, h0, pl, ph) in enumerate(rows):
                a, c = rlo[i], rhi[i]
                coords += 1
                if not (math.isfinite(a) and math.isfinite(c) and a <= c):
                    failures.append(f"{label} row {i}: ends {a!r}, {c!r}")
                    continue
                if not (Fraction(a) <= low and high <= Fraction(c)):
                    failures.append(f"{label} row {i}: [{a!r}, {c!r}] misses [{float(low)}, {float(high)}]")
                bd = bound(n, mag, cb)
                dist = max(low - Fraction(a), Fraction(c) - high)
                if dist > bd:
                    failures.append(f"{label} row {i}: distance {float(dist):.3g} over bound {float(bd):.3g}")
                ratio.append(float(dist / bd))
                kind = label.split(" #")[0]
                by_kind.setdefault(kind, []).append(float(dist / bd))
                if ref_status == 0 and n > 0:
                    excess = (Fraction(c) - Fraction(a)) - (high - low)
                    ref_excess = (Fraction(qhi[i]) - Fraction(qlo[i])) - (high - low)
                    budget = gamma(n) * mag + Fraction(n, 2**1074)
                    sl, sh = nv[i]
                    err = max(abs(Fraction(sl) - l0), abs(Fraction(sh) - h0))
                    own = min(gamma(n) * pl, gamma(n) * ph) + Fraction(n, 2**1074)
                    rows_out.setdefault(kind, []).append({
                        "w": float(excess / ref_excess) if ref_excess > 0 else None,
                        "b": float(budget / err) if err > 0 else None,
                        "e": float(budget / own),
                        "s": float(excess / mag) if mag > 0 else None})
        allocs = subprocess.run(host.command(inflated, "intervalAffineInflated",
                                             ([1.0, -2.0], [0.5], [0.0, 1.0], [1.0, 3.0]), 1, 2,
                                             mode="call-stats"),
                                capture_output=True, text=True, check=True).stdout.split("\n")
        print(f"intervalAffineInflated: {len(cases)} inputs, status 0 in {counts[0]}, 1 in "
              f"{counts[1]}, 3 in {counts[3]}; {coords} accepted coordinates")
        print(f"intervalAffine on the same inputs: status 0 in {ref_counts.get(0, 0)}, 1 in "
              f"{ref_counts.get(1, 0)}, 3 in {ref_counts.get(3, 0)}")
        print("valid inputs with different statuses (largest S_i + |b_i|, intervalAffineInflated, "
              "intervalAffine):")
        for label, mag, s1, s2 in differ:
            print(f"  {label}: {mag:.4g}, {s1}, {s2}")
        print("compiling the modules: " + ", ".join(f"{k} {v:.3f} s"
                                                    for k, v in host.compile_seconds.items()))
        print("call-stats of intervalAffineInflated on one row of two columns: "
              + " ".join(x for x in allocs if x.startswith("stats")))
        if ratio:
            print(f"largest distance over the bound of intervalAffineInflated_master: {max(ratio):.6g}")
        print("largest distance over the bound by kind:")
        for kind in sorted(by_kind):
            print(f"  {kind}: {max(by_kind[kind]):.4g} ({len(by_kind[kind])} coordinates)")
        print("coordinates accepted by both, by kind: median and largest ratio of the excess width "
              "over intervalAffine's; median ratio of g_n S_i + n 2^-1074 over the larger error of "
              "the row's sums rounded to nearest; median and largest ratio of the bound with S_i over "
              "the bound with the smaller end's own magnitude sum; median excess width over S_i")
        for kind in sorted(rows_out):
            g = rows_out[kind]
            w = [r["w"] for r in g if r["w"] is not None]
            bb = [r["b"] for r in g if r["b"] is not None]
            e = [r["e"] for r in g]
            s = [r["s"] for r in g if r["s"] is not None]
            parts = [f"  {kind} ({len(g)}):"]
            parts.append(f"width {median(w):.3g}, {max(w):.3g}" if w else "width -")
            parts.append(f"bound/error {median(bb):.3g}" if bb else "bound/error -")
            parts.append(f"envelope {median(e):.4g}, {max(e):.4g}")
            parts.append(f"excess/S {median(s):.3g}" if s else "excess/S -")
            print(" ".join(parts))
        print("time of one call, process start and module load included:")
        for line in timing(host, ((inflated, "intervalAffineInflated"),
                                  (reference, "intervalAffine")), rng):
            print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
