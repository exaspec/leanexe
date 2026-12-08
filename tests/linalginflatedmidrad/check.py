# /// script
# requires-python = ">=3.12"
# ///
"""The midpoint-radius product of interval matrices of liblinalginflatedmidrad against exact
rational arithmetic, against established interval matrix products computed exactly, and against
the other products of the library.

Calls the export midRadMul of MIDRAD in the Wasmtime host on a deterministic corpus of products of
an interval matrix [Alo, Ahi] (m x k) with an interval matrix [Blo, Bhi] (k x p), all stored by rows
and passed as files, and compares each result with the exact values that Python's fractions compute
from the binary64 inputs: the validity of the input, the hull of each entry of X Y over the
admissible pairs (the sums over t of the least and the greatest product of the ends), the exact
midpoints mu = (l + u) / 2 and radii rho = (u - l) / 2, the complete uncertainty expression
G = sum_t |muA| rhoB + rhoA (|muB| + rhoB), S = sum_t |A| |B| with |A| = max(|l|, |u|), and
S^ = sum_t (|A| + 2^-1022)(|B| + 2^-1022).  It requires every clause of midRadMul_master: status 0, 1,
or 3; status 3 exactly for invalid input; empty arrays unless the status is 0; for status 0, four
arrays of m p finite words, ends beyond the hull, ends beyond c - R and c + R, |c - (muA muB)_ij| + G
<= R <= G + (3 k + 96) 2^-52 S^ + (k + 1) 2^-1068, ordered ends, and for k >= 1 the midpoint word
equal to the
left-to-right sum rounded to nearest of the products of the midpoints l * 0.5 + u * 0.5, the lower
end the word after c - R rounded to nearest, toward minus infinity, and the upper end the word after
c + R, toward plus infinity; status 1 only for valid input with an input end above 2^1022 or an
entry of S > 2^1021 (1 - 2^-19); acceptance otherwise; status 1 for valid input with an entry whose
midpoint words have sum_t |mA| |mB| > 2^1021; the value 0 in every word for k = 0; and status 0
for valid input without entries.

It compares the widths with the hull and with two established products emulated exactly with
directed rounding: the classical product of the scalar interval operations, and Rump's
midpoint-radius product of Fast Interval Matrix Multiplication (2012), Algorithm 4.5 (IImul4).
On products of a point matrix with an interval matrix it compares the statuses and widths with
intervalMatMul of MATMUL, intervalAffineBatch of AFFINE, and intervalAffineInflated of INFLATED,
and it times one call of each product, and of matMul of LINALG64, on a sweep of square sizes,
process start and module load included.
Usage: uv run tests/linalginflatedmidrad/check.py [--jobs N] HOST MIDRAD MATMUL AFFINE INFLATED
LINALG64.  It runs N calls at a time with --jobs N and four without.  Fails on any violated clause
of midRadMul_master."""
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
ACCEPT = Fraction(2**1021) * (1 - Fraction(1, 2**19))
ENDS = Fraction(2**1022)
REJECT = Fraction(2**1021)
PAD = Fraction(1, 2**1022)
RESULT = {"midRadMul": "list:i64,array-u64,array-u64,array-u64,array-u64",
          "intervalMatMul": "list:i64,array-u64,array-u64,array-u64,array-u64",
          "intervalAffineBatch": "list:i64,array-u64,array-u64",
          "intervalAffineInflated": "list:i64,array-u64,array-u64",
          "matMul": "array-u64"}


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls with file arguments, run `jobs` at a time on modules that the host compiles once."""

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
        return ([self.host, mode, module, export, RESULT[export]] +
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


def split(words: list[int], parts: int):
    """The status and the arrays of the host's output, whose arrays hold equally many words."""
    status, rest = words[0], words[1:]
    k = len(rest) // parts
    return status, [[unbits(w) for w in rest[q * k:(q + 1) * k]] for q in range(parts)]


def down(q: Fraction) -> float:
    """The largest binary64 value at most q."""
    try:
        x = float(q)
    except OverflowError:
        return MAXF if q > 0 else -INF
    if math.isinf(x):
        return MAXF if x > 0 else -INF
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    """The smallest binary64 value at least q."""
    return -down(-q)


def valid_input(Alo, Ahi, Blo, Bhi, m, k, p):
    return (m < 2**32 and k < 2**32 and p < 2**32 and len(Alo) == m * k and len(Ahi) == m * k and
            len(Blo) == k * p and len(Bhi) == k * p and
            all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(Alo, Ahi)) and
            all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(Blo, Bhi)))


def midword(lo: float, hi: float) -> float:
    """The midpoint word l * 0.5 + u * 0.5, each operation rounded to nearest."""
    return lo * 0.5 + hi * 0.5


def exact(Alo, Ahi, Blo, Bhi, m, k, p):
    """For valid input, each entry's hull, exact midpoint product, G, S, S^, and the magnitude of
    the midpoint words, row by row."""
    fal, fah = [Fraction(x) for x in Alo], [Fraction(x) for x in Ahi]
    fbl, fbh = [Fraction(x) for x in Blo], [Fraction(x) for x in Bhi]
    mwa = [Fraction(midword(a, c)) for a, c in zip(Alo, Ahi)]
    mwb = [Fraction(midword(a, c)) for a, c in zip(Blo, Bhi)]
    out = []
    for i in range(m):
        for j in range(p):
            lo = hi = mid = gam = s = sh = pm = Fraction(0)
            for t in range(k):
                a1, a2 = fal[i * k + t], fah[i * k + t]
                b1, b2 = fbl[t * p + j], fbh[t * p + j]
                prods = (a1 * b1, a1 * b2, a2 * b1, a2 * b2)
                lo += min(prods)
                hi += max(prods)
                ma, ra, mb, rb = (a1 + a2) / 2, (a2 - a1) / 2, (b1 + b2) / 2, (b2 - b1) / 2
                mid += ma * mb
                gam += abs(ma) * rb + ra * (abs(mb) + rb)
                aa, ab = max(abs(a1), abs(a2)), max(abs(b1), abs(b2))
                s += aa * ab
                sh += (aa + PAD) * (ab + PAD)
                pm += abs(mwa[i * k + t]) * abs(mwb[t * p + j])
            out.append((lo, hi, mid, gam, s, sh, pm))
    return out


def mid_fold(Alo, Ahi, Blo, Bhi, k, p, i, j) -> float:
    """midFold of the specification in binary64."""
    acc = 0.0
    for t in range(k):
        acc = acc + midword(Alo[i * k + t], Ahi[i * k + t]) * midword(Blo[t * p + j], Bhi[t * p + j])
    return acc


def classical(Alo, Ahi, Blo, Bhi, k, p, i, j):
    """The classical product: the scalar interval products of the ends rounded outward, added with
    directed rounding in the order of t."""
    lo = hi = 0.0
    for t in range(k):
        a1, a2 = Fraction(Alo[i * k + t]), Fraction(Ahi[i * k + t])
        b1, b2 = Fraction(Blo[t * p + j]), Fraction(Bhi[t * p + j])
        prods = (a1 * b1, a1 * b2, a2 * b1, a2 * b2)
        lo = down(Fraction(lo) + Fraction(down(min(prods))))
        hi = up(Fraction(hi) + Fraction(up(max(prods))))
    return lo, hi


def rump_iimul4(Alo, Ahi, Blo, Bhi, k, p, i, j):
    """Rump's Algorithm 4.5 (IImul4) with directed rounding: mA = up((A1 + A2) / 2),
    rA = up(mA - A1), rC = up(|mA| rB + rA (|mB| + rB)), C2 = up(mA mB + rC), C1 = down(mA mB - rC),
    every operation rounded in the stated direction and the products' sums taken in the order
    of t."""
    def conv(a, c):
        m = up(Fraction(up(Fraction(a) + Fraction(c))) / 2)
        return m, up(Fraction(m) - Fraction(a))
    s1 = s2 = lo = hi = 0.0
    for t in range(k):
        ma, ra = conv(Alo[i * k + t], Ahi[i * k + t])
        mb, rb = conv(Blo[t * p + j], Bhi[t * p + j])
        s1 = up(Fraction(s1) + Fraction(up(Fraction(abs(ma)) * Fraction(rb))))
        s2 = up(Fraction(s2) + Fraction(up(Fraction(ra) * Fraction(up(Fraction(abs(mb)) + Fraction(rb))))))
        hi = up(Fraction(hi) + Fraction(up(Fraction(ma) * Fraction(mb))))
        lo = down(Fraction(lo) + Fraction(down(Fraction(ma) * Fraction(mb))))
    rc = up(Fraction(s1) + Fraction(s2))
    return down(Fraction(lo) - Fraction(rc)), up(Fraction(hi) + Fraction(rc))


def rnd(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    mant = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(mant, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def intervals(rng, n, exps=(-8, 8), width="narrow", rel=None, sparse=0.0):
    """n intervals of centers of the exponents exps: of relative radius rel, of radius between
    2^-40 and 2 relative to the center ("narrow"), points, or wide intervals around the center."""
    c = [0.0 if rng.random() < sparse else rnd(rng, *exps) for _ in range(n)]
    if width == "point":
        r = [0.0] * n
    elif width == "wide":
        r = [abs(x) * rng.uniform(0.5, 3.0) + 2.0 ** exps[0] for x in c]
    elif rel is not None:
        r = [abs(x) * rel for x in c]
    else:
        r = [abs(rnd(rng, -40, 0)) * abs(x) for x in c]
    lo = [x - y for x, y in zip(c, r)]
    hi = [x + y for x, y in zip(c, r)]
    return [min(a, b) for a, b in zip(lo, hi)], [max(a, b) for a, b in zip(lo, hi)]


def product(rng, m, k, p, a=None, b=None, **kw):
    a = a or {}
    b = b or {}
    A = intervals(rng, m * k, **{**kw, **a})
    B = intervals(rng, k * p, **{**kw, **b})
    return A[0], A[1], B[0], B[1], m, k, p


def corpus(rng: random.Random):
    """Interval products of a sweep of sizes and shapes, of relative precisions from 2^-50 to
    intervals that contain 0, of point operands, sparse, cancelling, and wide-range matrices,
    subnormal products, thresholds, and invalid shapes."""
    cases = []
    for n in (1, 2, 4, 8, 16, 32):
        cases.append((f"square {n}", *product(rng, n, n, n)))
    for m, k, p in ((1, 64, 1), (64, 1, 64), (3, 50, 7), (40, 5, 20)):
        cases.append((f"{m} x {k} x {p}", *product(rng, m, k, p)))
    for e in (2.0**-50, 2.0**-40, 2.0**-27, 2.0**-14, 2.0**-7, 0.1, 0.5, 1.0, 2.0):
        cases.append((f"relative radius {e:.3g}", *product(rng, 16, 16, 16, rel=e)))
    cases.append(("point A", *product(rng, 24, 24, 24, a={"width": "point"})))
    cases.append(("point B", *product(rng, 24, 24, 24, b={"width": "point"})))
    cases.append(("point A and B", *product(rng, 24, 24, 24, width="point")))
    cases.append(("point A, wide B", *product(rng, 24, 24, 24, a={"width": "point"},
                                              b={"width": "wide"})))
    for s in (0.5, 0.9):
        cases.append((f"sparse {s}", *product(rng, 24, 24, 24, sparse=s)))
    cases.append(("wide", *product(rng, 24, 24, 24, width="wide")))
    for k in (9, 33):
        Alo, Ahi, rows = [], [], 8
        for i in range(rows):
            big = [rnd(rng, 40, 60) for _ in range((k - 1) // 2)]
            row = big + [-x for x in big] + [1.0]
            rng.shuffle(row)
            Alo += row
            Ahi += [x + abs(x) * 2.0**-45 for x in row]
        B = [1.0 if rng.random() < 0.9 else rnd(rng, -5, 5) for _ in range(k * 4)]
        cases.append((f"cancellation k={k}", Alo, Ahi, B, B, rows, k, 4))
    cases.append(("dynamic range", *product(rng, 16, 16, 16, a={"exps": (-500, 500)},
                                            b={"exps": (-500, 400)})))
    cases.append(("subnormal products", *product(rng, 8, 8, 8, a={"exps": (-1074, -1000)},
                                                 b={"exps": (-30, 0)})))
    acc = float(ACCEPT)
    cases += [
        ("entry at the acceptance threshold", [acc], [acc], [-1.0], [1.0], 1, 1, 1),
        ("entry at 2^1021", [2.0**1021, 1.0], [2.0**1021, 1.0], [1.0], [1.0], 2, 1, 1),
        ("ends at 2^1022", [2.0**1022, -2.0**1022], [2.0**1022, 2.0**1022], [0.0, 0.0],
         [2.0**-60, 2.0**-60], 1, 2, 1),
        ("radius above the largest value", [-MAXF], [MAXF], [1.0], [1.0], 1, 1, 1),
        ("point at the largest value", [MAXF], [MAXF], [0.0], [0.0], 1, 1, 1),
        ("near the overflow", *product(rng, 3, 3, 3, exps=(505, 510))),
        ("no rows", [], [], [1.0, 2.0], [1.0, 2.0], 0, 1, 2),
        ("no inner terms", [], [], [], [], 3, 0, 2),
        ("no columns", [1.0, 2.0], [1.0, 2.0], [], [], 1, 2, 0),
        ("no rows, large B", [], [], [-MAXF], [MAXF], 0, 1, 1),
        ("NaN end", [NAN], [1.0], [1.0], [1.0], 1, 1, 1),
        ("infinite end", [1.0], [1.0], [-INF], [1.0], 1, 1, 1),
        ("reversed ends", [1.0], [1.0], [2.0], [1.0], 1, 1, 1),
        ("Alo too long", [1.0, 2.0, 3.0], [1.0, 2.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
        ("Bhi too short", [1.0, 2.0], [1.0, 2.0], [1.0, 2.0], [1.0], 1, 2, 1),
        ("wrapping dimensions", [], [], [], [], 2**63, 0, 2),
        ("dimension 2^32", [], [], [], [], 2**32, 0, 0),
    ]
    return cases


def check(label, words, Alo, Ahi, Blo, Bhi, m, k, p, failures, stats):
    status, (rlo, rhi, rmid, rrad) = split(words, 4)
    valid = valid_input(Alo, Ahi, Blo, Bhi, m, k, p)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return None
    stats["status"][status] += 1
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
    if status != 0 and (rlo or rhi or rmid or rrad):
        failures.append(f"{label}: arrays with status {status}")
    if not valid:
        return None
    ents = exact(Alo, Ahi, Blo, Bhi, m, k, p)
    big_end = any(max(abs(Fraction(a)), abs(Fraction(c))) > ENDS
                  for a, c in list(zip(Alo, Ahi)) + list(zip(Blo, Bhi)))
    over = any(e[4] > ACCEPT for e in ents)
    if status == 1 and not (big_end or over):
        failures.append(f"{label}: status 1 within the acceptance conditions")
    if status != 0 and not (big_end or over):
        failures.append(f"{label}: status {status} within the acceptance conditions")
    if m * p == 0 and status != 0:
        failures.append(f"{label}: status {status} without entries")
    if any(e[6] > REJECT for e in ents) and status != 1:
        failures.append(f"{label}: status {status} with an entry of sum |mA| |mB| > 2^1021")
    if status != 0:
        return None
    if not all(len(a) == m * p for a in (rlo, rhi, rmid, rrad)):
        failures.append(f"{label}: arrays of {[len(a) for a in (rlo, rhi, rmid, rrad)]} for {m * p}")
        return None
    worst = stats.setdefault("worst", {})
    for e, (lo, hi, mid, gam, s, sh, pm) in enumerate(ents):
        a, c, cm, R = rlo[e], rhi[e], rmid[e], rrad[e]
        if not all(math.isfinite(x) for x in (a, c, cm, R)):
            failures.append(f"{label} entry {e}: words {a!r} {c!r} {cm!r} {R!r}")
            continue
        fa, fc, fm, fr = Fraction(a), Fraction(c), Fraction(cm), Fraction(R)
        if not (fa <= lo and hi <= fc):
            failures.append(f"{label} entry {e}: [{a!r}, {c!r}] misses the hull")
        if fa > fc:
            failures.append(f"{label} entry {e}: ends out of order")
        if not (fa <= fm - fr and fm + fr <= fc):
            failures.append(f"{label} entry {e}: an end lies inside c -+ R")
        low_r = abs(fm - mid) + gam
        allow = Fraction(3 * k + 96, 2**52) * sh + Fraction(k + 1, 2**1068)
        if low_r > fr:
            failures.append(f"{label} entry {e}: |c - muA muB| + G = {float(low_r):.6g} > R = {R!r}")
        elif fr > 0:
            worst["(|c - muA muB| + G) / R"] = max(worst.get("(|c - muA muB| + G) / R", 0.0),
                                                   float(low_r / fr))
        if fr > gam + allow:
            failures.append(f"{label} entry {e}: R exceeds G by {float(fr - gam):.6g} > {float(allow):.6g}")
        else:
            worst["(R - G) / allowance"] = max(worst.get("(R - G) / allowance", 0.0),
                                               float((fr - gam) / allow))
        if hi > lo and gam > 0:
            stats.setdefault("over", []).append((label, float(gam / ((hi - lo) / 2)),
                                                 float(fr / ((hi - lo) / 2))))
        i, j = divmod(e, p)
        if k > 0:
            cf = mid_fold(Alo, Ahi, Blo, Bhi, k, p, i, j)
            if bits(cm) != bits(cf):
                failures.append(f"{label} entry {e}: midpoint {cm!r} is not midFold {cf!r}")
            if bits(a) != bits(math.nextafter(cm - R, -INF)) or bits(c) != bits(math.nextafter(cm + R, INF)):
                failures.append(f"{label} entry {e}: ends are not outSub and outAdd of c and R")
        elif (a, c, cm, R) != (0.0, 0.0, 0.0, 0.0):
            failures.append(f"{label} entry {e}: nonzero words for k = 0")
    return status, rlo, rhi, ents


def median(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2] if xs else float("nan")


def transpose(xs, k, p):
    """The k x p matrix xs stored by columns: p inputs of k elements."""
    return [xs[t * p + j] for j in range(p) for t in range(k)]


def timed(command, runs=3):
    seconds = []
    out = ""
    for _ in range(runs):
        start = time.perf_counter()
        out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
        seconds.append(time.perf_counter() - start)
    return sorted(seconds)[len(seconds) // 2], out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("midrad")
    parser.add_argument("matmul")
    parser.add_argument("affine")
    parser.add_argument("inflated")
    parser.add_argument("linalg64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        host = Host(args.host, Path(d), args.jobs)
        mr = host.load(args.midrad)
        mm = host.load(args.matmul)
        aff = host.load(args.affine)
        inf = host.load(args.inflated)
        l64 = host.load(args.linalg64)
        rng = random.Random(20261208)
        cases = corpus(rng)
        keys = []
        for label, Alo, Ahi, Blo, Bhi, m, k, p in cases:
            kr = host.add(mr, "midRadMul", (Alo, Ahi, Blo, Bhi), m, k, p)
            point_a = (len(Alo) == len(Ahi) == m * k and len(Blo) == len(Bhi) == k * p and
                       all(x == y for x, y in zip(Alo, Ahi)) and max(m, k, p) < 2**16 and
                       m * p > 0)
            km = host.add(mm, "intervalMatMul", (Alo, Blo, Bhi), m, k, p) if point_a else None
            ka = host.add(aff, "intervalAffineBatch",
                          (Alo, [0.0] * m, transpose(Blo, k, p), transpose(Bhi, k, p)), m, k, p) \
                if point_a else None
            kc = [host.add(inf, "intervalAffineInflated",
                           (Alo, [0.0] * m, [Blo[t * p + j] for t in range(k)],
                            [Bhi[t * p + j] for t in range(k)]), m, k)
                  for j in range(p)] if point_a and p <= 64 else None
            keys.append((kr, km, ka, kc))
        results = host.run()
        failures: list[str] = []
        stats: dict = {"status": {0: 0, 1: 0, 3: 0}}
        ref = {"error-inflated matrix product": {}, "interval affine map": {},
               "error-inflated affine map": {}}
        est: dict[str, list[tuple]] = {}
        pointcmp: dict[str, list[tuple]] = {}
        entries = 0
        for (label, Alo, Ahi, Blo, Bhi, m, k, p), (kr, km, ka, kc) in zip(cases, keys):
            res = check(label, results[kr], Alo, Ahi, Blo, Bhi, m, k, p, failures, stats)
            sm = split(results[km], 4) if km is not None else None
            sa = split(results[ka], 2) if ka is not None else None
            sc = [split(results[x], 2) for x in kc] if kc is not None else None
            if sm is not None:
                ref["error-inflated matrix product"][sm[0]] = \
                    ref["error-inflated matrix product"].get(sm[0], 0) + 1
            if sa is not None:
                ref["interval affine map"][sa[0]] = ref["interval affine map"].get(sa[0], 0) + 1
            if sc is not None:
                sc_status = 0 if all(x[0] == 0 for x in sc) else \
                    (3 if any(x[0] == 3 for x in sc) else 1)
                ref["error-inflated affine map"][sc_status] = \
                    ref["error-inflated affine map"].get(sc_status, 0) + 1
            if res is None:
                continue
            _, rlo, rhi, ents = res
            entries += len(ents)
            kind = label.split(" k=")[0]
            for e, (lo, hi, *_rest) in enumerate(ents):
                i, j = divmod(e, p)
                if hi > lo and k <= 64:
                    cl, ch = classical(Alo, Ahi, Blo, Bhi, k, p, i, j)
                    rl, rh = rump_iimul4(Alo, Ahi, Blo, Bhi, k, p, i, j)
                    w = hi - lo
                    est.setdefault(kind, []).append(
                        (float((Fraction(rhi[e]) - Fraction(rlo[e])) / w),
                         float((Fraction(ch) - Fraction(cl)) / w) if math.isfinite(cl - ch) else None,
                         float((Fraction(rh) - Fraction(rl)) / w) if math.isfinite(rl - rh) else None))
            if sm is not None and sm[0] == 0 and sa is not None and sa[0] == 0 and \
                    sc is not None and all(x[0] == 0 for x in sc):
                mlo, mhi = sm[1][0], sm[1][1]
                alo, ahi = sa[1]
                for i in range(m):
                    for j in range(p):
                        e = i * p + j
                        lo, hi = ents[e][0], ents[e][1]
                        ex = (Fraction(rhi[e]) - Fraction(rlo[e])) - (hi - lo)
                        exm = (Fraction(mhi[e]) - Fraction(mlo[e])) - (hi - lo)
                        exa = (Fraction(ahi[j * m + i]) - Fraction(alo[j * m + i])) - (hi - lo)
                        exc = (Fraction(sc[j][1][1][i]) - Fraction(sc[j][1][0][i])) - (hi - lo)
                        pointcmp.setdefault(kind, []).append(
                            tuple(float(ex / x) if x > 0 else None for x in (exm, exa, exc)))
        print(f"midRadMul: {len(cases)} products, status 0 in {stats['status'][0]}, 1 in "
              f"{stats['status'][1]}, 3 in {stats['status'][3]}; {entries} accepted entries")
        for name, cnt in ref.items():
            print(f"  {name} on the products with a point matrix A: " +
                  ", ".join(f"status {s} in {n}" for s, n in sorted(cnt.items())))
        print("largest ratios of the clauses of midRadMul_master:")
        for name, v in stats.get("worst", {}).items():
            print(f"  {name}: {v:.6g}")
        over = stats.get("over", [])
        if over:
            print(f"overestimation of the hull's radius, over {len(over)} entries of positive width: "
                  f"G / rho median {median([o[1] for o in over]):.6g}, largest "
                  f"{max(o[1] for o in over):.6g}; R / rho median {median([o[2] for o in over]):.6g}, "
                  f"largest {max(o[2] for o in over):.6g}")
        print("widths over the hull's width, by kind (entries of positive hull width, k <= 64): "
              "midRadMul, the classical product, and Rump's IImul4, each median and largest")
        for kind in est:
            g = est[kind]
            cols = []
            for q in range(3):
                xs = [x[q] for x in g if x[q] is not None]
                cols.append(f"{median(xs):.6g}, {max(xs):.6g}" if xs else "-")
            print(f"  {kind} ({len(g)}): {cols[0]}; {cols[1]}; {cols[2]}")
        print("products of a point matrix A accepted by all: excess width of midRadMul over that of "
              "intervalMatMul, intervalAffineBatch, and intervalAffineInflated, "
              "median and largest")
        for kind in pointcmp:
            g = pointcmp[kind]
            cols = []
            for q in range(3):
                xs = [x[q] for x in g if x[q] is not None]
                cols.append(f"{median(xs):.4g}, {max(xs):.4g}" if xs else "-")
            print(f"  {kind} ({len(g)}): {cols[0]}; {cols[1]}; {cols[2]}")
        print("compiling the modules: " + ", ".join(f"{n} {s:.3f} s"
                                                    for n, s in host.compile_seconds.items()))
        print("time of one call, process start included, median of three, and the allocation bound "
              "of the master theorem:")
        for n in (16, 64, 128, 256):
            Alo, Ahi, Blo, Bhi, *_ = product(rng, n, n, n)
            t_mr, out = timed(host.command(mr, "midRadMul", (Alo, Ahi, Blo, Bhi), n, n, n))
            t_mrp, _ = timed(host.command(mr, "midRadMul", (Ahi, Ahi, Blo, Bhi), n, n, n))
            t_mm, _ = timed(host.command(mm, "intervalMatMul", (Ahi, Blo, Bhi), n, n, n))
            t_af, _ = timed(host.command(aff, "intervalAffineBatch",
                                         (Ahi, [0.0] * n, transpose(Blo, n, n), transpose(Bhi, n, n)),
                                         n, n, n))
            t_64, _ = timed(host.command(l64, "matMul", (Ahi, Blo), n, n, n))
            bound = 16 * (n * n + n * n) + 72 * n * n + 504
            print(f"  {n} x {n} x {n}: midRadMul {t_mr:.4f} s (status {out.split()[0].strip('[,')}), "
                  f"with a point A {t_mrp:.4f} s; intervalMatMul {t_mm:.4f} s; intervalAffineBatch "
                  f"{t_af:.4f} s; matMul {t_64:.4f} s; bound of midRadMul {bound} bytes, of "
                  f"intervalMatMul {72 * n * n + 280} bytes")
        stats_cmd = host.command(mr, "midRadMul", ([1.0, -2.0], [1.5, -1.0], [0.5, 1.0], [1.0, 3.0]),
                                 1, 2, 1, mode="call-stats")
        out = subprocess.run(stats_cmd, capture_output=True, text=True, check=True).stdout.split("\n")
        print("call-stats of midRadMul on one row of two columns: " +
              " ".join(x for x in out if x.startswith("stats")))
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
