# /// script
# requires-python = ">=3.12"
# ///
"""The certified weighted sums of the module liblinalgcontraction against exact rational arithmetic.

Calls the exports weightedSum and complexWeightedSum of build/verified/liblinalgcontraction.wasm in
the Wasmtime host on a deterministic corpus and compares each result with the exact values that
Python's fractions compute from the binary64 inputs.  For weightedSum these are the validity of the
input, the exact ends sumLow and sumHigh of sum_j w_j f_j over the boxes of weights and values, the
magnitude S, and the remainder r; for complexWeightedSum the ends reLow, reHigh, imLow, and imHigh
of the parts of sum_j w_j f_j over the complex boxes and the magnitudes reMag and imMag.  It
requires every clause of weightedSum_master and complexWeightedSum_master that the exact values
decide: the statuses (3 exactly for invalid input), the inclusion of the widened exact range in
each accepted interval, the distance bound of its ends, status 1 only above 2^898, and acceptance
at or below it.

It also computes binary64's ordinary sums of the products rounded to nearest, with the complex
product (ac - bd, ad + bc), and counts the valid point inputs whose ordinary sum misses the exact
sum.  Its quadrature cases compose the remainder of a rule with the sum: the three-point
Gauss-Legendre rule on x^4, which it integrates exactly, and on x^6, whose remainder 8/175 the
fractions compute; and the eight-point rule on the complex integrand e^(i x) e^((1 + i) x / 2) of
[-1, 1], with the oscillating factor in the weights, nodes enclosed by the signs of the Legendre
polynomial, weights enclosed by the formula 2 / ((1 - x^2) P_8'(x)^2), values by Taylor series with
remainder, and the remainder bounded by Eq. (10) of Hsiang, George, and Anandkumar
(arXiv:2611.09038v1, Appendix B.1), a premise that Lean does not prove.  For each, it requires that
the accepted intervals contain the integral.
Usage: uv run tests/linalgcontraction/check.py [--jobs N] HOST MODULE.  It runs N calls at a time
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
INF = math.inf
NAN = math.nan
LIMIT = Fraction(2) ** 898
TINY = Fraction(1, 2**1071)
IV = "list:i64,f64,f64"
CIV = "list:i64,f64,f64,i64,f64,f64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def f64(x: float) -> str:
    return f"f64:{bits(x)}"


class Host:
    """Calls collected and run with the host's call mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []

    def command(self, export, kind, args, mode="call"):
        return [self.host, mode, self.module, export, kind] + args

    def add(self, export, kind, args) -> int:
        self.calls.append(self.command(export, kind, args))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


# Exact values.

def corners(a, b, c, d):
    """The least and greatest products of [a, b] and [c, d], and the magnitude of the product."""
    p = (a * c, a * d, b * c, b * d)
    return min(p), max(p), max(abs(a), abs(b)) * max(abs(c), abs(d))


def valid_sum(wlo, whi, flo, fhi, r) -> bool:
    n = len(wlo)
    return (len(whi) == n and len(flo) == n and len(fhi) == n and math.isfinite(r) and r >= 0
            and all(math.isfinite(x) for xs in (wlo, whi, flo, fhi) for x in xs)
            and all(a <= b for a, b in zip(wlo, whi)) and all(c <= d for c, d in zip(flo, fhi)))


def exact_sum(wlo, whi, flo, fhi, r):
    """sumLow, sumHigh, and sumMag for valid input, or None."""
    if not valid_sum(wlo, whi, flo, fhi, r):
        return None
    low = high = mag = Fraction(0)
    for a, b, c, d in zip(wlo, whi, flo, fhi):
        lo, hi, m = corners(Fraction(a), Fraction(b), Fraction(c), Fraction(d))
        low, high, mag = low + lo, high + hi, mag + m
    return low, high, mag


def exact_complex(wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim):
    """(reLow, reHigh, reMag) and (imLow, imHigh, imMag) for valid input, or None."""
    if not (len(wil) == len(wrl) and valid_sum(wrl, wrh, frl, frh, rre)
            and valid_sum(wil, wih, fil, fih, rim)):
        return None
    rl = rh = rm = il = ih = im = Fraction(0)
    for xs in zip(wrl, wrh, wil, wih, frl, frh, fil, fih):
        a, b, c, d, e, f, g, h = map(Fraction, xs)
        p1, q1, m1 = corners(a, b, e, f)
        p2, q2, m2 = corners(c, d, g, h)
        p3, q3, m3 = corners(a, b, g, h)
        p4, q4, m4 = corners(c, d, e, f)
        rl, rh, rm = rl + p1 - q2, rh + q1 - p2, rm + m1 + m2
        il, ih, im = il + p3 + p4, ih + q3 + q4, im + m3 + m4
    return (rl, rh, rm), (il, ih, im)


def check_part(label, n, part, ends, r, failures):
    """The clauses of a master theorem for one interval `part` = (status, lo, hi), with `ends` the
    exact (low, high, magnitude) of valid input or None, and `r` the remainder."""
    status, lo_bits, hi_bits = part
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (ends is None):
        failures.append(f"{label}: status {status} for {'invalid' if ends is None else 'valid'} input")
        return
    if ends is None:
        return
    low, high, mag = ends
    R = Fraction(r)
    if status == 0:
        lo, hi = unbits(lo_bits), unbits(hi_bits)
        if not (math.isfinite(lo) and math.isfinite(hi)):
            failures.append(f"{label}: accepted with a nonfinite end")
            return
        if not (Fraction(lo) <= low - R and high + R <= Fraction(hi)):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses [{float(low - R)!r}, {float(high + R)!r}]")
        bound = (n + 1) * ((mag + R) / 2**49 + TINY)
        d = max(low - R - Fraction(lo), Fraction(hi) - high - R)
        if d > bound:
            failures.append(f"{label}: distance {float(d):.3g} over the bound {float(bound):.3g}")
    if status == 1 and not mag + R > LIMIT:
        failures.append(f"{label}: status 1 with magnitude plus remainder {float(mag + R):.3g}")
    if mag + R <= LIMIT and status != 0:
        failures.append(f"{label}: magnitude plus remainder {float(mag + R):.3g} but status {status}")


def contains(part, x: Fraction) -> bool:
    status, lo_bits, hi_bits = part
    return status == 0 and Fraction(unbits(lo_bits)) <= x <= Fraction(unbits(hi_bits))


def contains_box(part, lo: Fraction, hi: Fraction) -> bool:
    status, lo_bits, hi_bits = part
    return status == 0 and Fraction(unbits(lo_bits)) <= lo and hi <= Fraction(unbits(hi_bits))


# Ordinary contractions.

def ordinary_sum(w, f) -> float:
    s = 0.0
    for a, b in zip(w, f):
        s += a * b
    return s


def ordinary_complex(w, f) -> tuple[float, float]:
    """sum_j w_j f_j in binary64, each product (ac - bd, ad + bc) with every operation rounded."""
    re = im = 0.0
    for (a, b), (c, d) in zip(w, f):
        re += a * c - b * d
        im += a * d + b * c
    return re, im


# Corpora.

def random_float(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def box(rng, centers, point):
    widths = [0.0 if point else abs(random_float(rng, -60, 0)) * abs(x) for x in centers]
    return [x - r for x, r in zip(centers, widths)], [x + r for x, r in zip(centers, widths)]


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


def real_corpus(rng):
    """Named cases and random ones: (label, wlo, whi, flo, fhi, r)."""
    def pts(label, w, f, r=0.0):
        return (label, w, w, f, f, r)
    tenth = (down(Fraction(1, 10)), up(Fraction(1, 10)))
    cases = [
        pts("empty", [], []),
        pts("empty, remainder 1", [], [], 1.0),
        pts("exact dyadic sum", [0.5, 0.25, 0.125], [3.0, 5.0, 7.0]),
        pts("1 + 2^-54", [1.0, 1.0], [1.0, 2.0**-54]),
        pts("2^53 + 1 - 2^53", [1.0] * 3, [2.0**53, 1.0, -2.0**53]),
        ("signed boxes", [-2.0, 0.5], [1.0, 0.5], [-1.0, -4.0], [3.0, 4.0], 0.25),
        ("weight 1/10 between adjacent floats", [tenth[0]] * 2, [tenth[1]] * 2, [3.0, -7.0],
         [3.0, -7.0], 0.0),
        pts("remainder -0", [1.0], [2.0], -0.0),
        pts("remainder 2^-30", [1.0], [2.0], 2.0**-30),
        pts("remainder of the smallest subnormal", [MIN_SUB, MIN_SUB], [0.5, -0.5], MIN_SUB),
        pts("negative remainder", [1.0], [2.0], -1.0),
        pts("negative subnormal remainder", [1.0], [2.0], -MIN_SUB),
        pts("NaN remainder", [1.0], [2.0], NAN),
        pts("infinite remainder", [1.0], [2.0], INF),
        pts("largest finite remainder", [1.0], [1.0], MAXF),
        pts("remainder at the acceptance limit", [2.0**897], [1.0], 2.0**897),
        pts("product overflow", [MAXF], [2.0]),
        pts("sum overflow", [MAXF, MAXF], [1.0, 1.0]),
        pts("products near the overflow, cancelling", [2.0**511, -2.0**511], [2.0**511, 2.0**511]),
        ("NaN value", [1.0], [1.0], [NAN], [1.0], 0.0),
        ("infinite weight", [INF], [INF], [1.0], [1.0], 0.0),
        ("reversed weight", [2.0], [1.0], [1.0], [1.0], 0.0),
        ("reversed value", [1.0], [1.0], [2.0], [1.0], 0.0),
        ("short whi", [1.0, 2.0], [1.0], [1.0, 2.0], [1.0, 2.0], 0.0),
        ("empty fhi", [1.0], [1.0], [1.0], [], 0.0),
    ]
    for n in (1, 2, 5, 20, 100, 1000):
        for k in range(10):
            wlo, whi = box(rng, [random_float(rng, -20, 20) for _ in range(n)], k % 3 == 0)
            flo, fhi = box(rng, [random_float(rng, -20, 20) for _ in range(n)], k % 3 == 1)
            r = 0.0 if k % 2 == 0 else abs(random_float(rng, -60, 10))
            cases.append((f"random n={n}", wlo, whi, flo, fhi, r))
    for n in (3, 10, 100):
        for k in range(10):
            big = [random_float(rng, 40, 60) for _ in range(n)]
            f = big + [-x for x in big] + [random_float(rng, -10, 10)]
            rng.shuffle(f)
            cases.append((f"cancellation n={2 * n + 1}", [1.0] * len(f), [1.0] * len(f), f, f, 0.0))
    for k in range(10):
        n = rng.randint(1, 4)
        w = [random_float(rng, 440, 448) for _ in range(n)]
        f = [random_float(rng, 440, 448) for _ in range(n)]
        cases.append(("products near 2^898", w, w, f, f, 0.0))
    return cases


def complex_corpus(rng):
    """Named cases and random ones: (label, wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim)."""
    def pts(label, w, f, rre=0.0, rim=0.0):
        a, b = [x for x, _ in w], [y for _, y in w]
        c, d = [x for x, _ in f], [y for _, y in f]
        return (label, a, a, b, b, c, c, d, d, rre, rim)
    t = 2.0**53
    cases = [
        pts("empty", [], []),
        pts("empty, remainders 1 and 1/2", [], [], 1.0, 0.5),
        pts("(1 + i)(1 - i)", [(1.0, 1.0)], [(1.0, -1.0)]),
        pts("parts cancel across terms", [(t, 1.0), (-t, 1.0)], [(1.0, 1.0), (1.0, -1.0)]),
        pts("2^-54 in the imaginary part", [(1.0, 2.0**-54), (1.0, 0.0)], [(1.0, 1.0), (-1.0, 0.0)]),
        pts("ac - bd = 2^53 + 1", [(t + 2.0, 1.0)], [(1.0, 1.0)]),
        ("interval boxes", [-1.0, 0.5], [2.0, 0.5], [0.0, -3.0], [1.0, -2.0], [1.0, -4.0],
         [2.0, 4.0], [-1.0, 0.0], [1.0, 0.0], 0.125, 0.25),
        pts("real part overflows", [(MAXF, 0.0)], [(2.0, 0.0)]),
        pts("real part overflows through bd", [(0.0, MAXF)], [(0.0, 2.0)]),
        pts("imaginary part overflows", [(MAXF, 0.0)], [(0.0, 2.0)]),
        pts("real remainder overflows", [(1.0, 1.0)], [(1.0, 1.0)], MAXF, 0.0),
        pts("negative real remainder", [(1.0, 1.0)], [(1.0, 1.0)], -1.0, 0.0),
        pts("NaN imaginary remainder", [(1.0, 1.0)], [(1.0, 1.0)], 0.0, NAN),
        pts("remainders -0", [(1.0, 1.0)], [(1.0, 1.0)], -0.0, -0.0),
        pts("NaN imaginary weight", [(1.0, NAN)], [(1.0, 1.0)]),
        ("reversed imaginary weight", [1.0], [1.0], [2.0], [1.0], [1.0], [1.0], [1.0], [1.0], 0.0, 0.0),
        ("long imaginary weights", [1.0], [1.0], [1.0, 2.0], [1.0, 2.0], [1.0], [1.0], [1.0], [1.0],
         0.0, 0.0),
        ("empty fih", [1.0], [1.0], [1.0], [1.0], [1.0], [1.0], [1.0], [], 0.0, 0.0),
    ]
    for n in (1, 2, 5, 20, 100, 500):
        for k in range(8):
            parts = []
            for j in range(4):
                parts += box(rng, [random_float(rng, -20, 20) for _ in range(n)], (k + j) % 3 == 0)
            rre = 0.0 if k % 2 == 0 else abs(random_float(rng, -60, 10))
            rim = 0.0 if k % 4 < 2 else abs(random_float(rng, -60, 10))
            cases.append((f"random n={n}", *parts, rre, rim))
    for n in (2, 10, 50):
        for k in range(8):
            w = [(random_float(rng, 20, 40), random_float(rng, 20, 40)) for _ in range(n)]
            f = [(random_float(rng, 20, 40), random_float(rng, 20, 40)) for _ in range(n)]
            pairs = list(zip(w, f)) + [((-a, -b), (c, d)) for (a, b), (c, d) in zip(w, f)]
            pairs.append(((random_float(rng, -5, 5), random_float(rng, -5, 5)),
                          (random_float(rng, -5, 5), random_float(rng, -5, 5))))
            rng.shuffle(pairs)
            cases.append(pts(f"cancellation n={2 * n + 1}", [p for p, _ in pairs], [q for _, q in pairs]))
    return cases


# Enclosures for the quadrature cases.

def alternating(terms):
    """Bounds of a convergent alternating series whose terms decrease in magnitude from the last
    two given: the partial sums through the last two terms."""
    s = sum(terms[:-1], Fraction(0))
    t = s + terms[-1]
    return min(s, t), max(s, t)


def cos_bounds(q: Fraction):
    terms, t = [], Fraction(1)
    for j in range(40):
        terms.append(t)
        t = -t * q * q / ((2 * j + 1) * (2 * j + 2))
    return alternating(terms)


def sin_bounds(q: Fraction):
    terms, t = [], q
    for j in range(40):
        terms.append(t)
        t = -t * q * q / ((2 * j + 2) * (2 * j + 3))
    return alternating(terms)


def exp_bounds(q: Fraction):
    """For 0 <= q <= 8: the partial sum of 100 terms and that sum plus twice the next term, which
    exceeds the tail because the ratio of consecutive terms is then below 1/2."""
    assert 0 <= q <= 8
    s, t = Fraction(0), Fraction(1)
    for j in range(100):
        s += t
        t = t * q / (j + 1)
    return s, s + 2 * t


def exp_bounds_signed(q: Fraction):
    if q >= 0:
        return exp_bounds(q)
    lo, hi = exp_bounds(-q)
    return 1 / hi, 1 / lo


def imul(x, y):
    p = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return min(p), max(p)


def iadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def monotone(f_bounds, x):
    """The range of a function monotone on the interval x, from rational bounds at its ends."""
    a, b = f_bounds(x[0]), f_bounds(x[1])
    return min(a[0], b[0]), max(a[1], b[1])


def legendre(n):
    """The coefficients of P_n, lowest degree first, by (k + 1) P_(k+1) = (2k + 1) x P_k - k P_(k-1)."""
    p0, p1 = [Fraction(1)], [Fraction(0), Fraction(1)]
    for k in range(1, n):
        nxt = [Fraction(0)] * (k + 2)
        for i, c in enumerate(p1):
            nxt[i + 1] += (2 * k + 1) * c / (k + 1)
        for i, c in enumerate(p0):
            nxt[i] -= k * c / (k + 1)
        p0, p1 = p1, nxt
    return p1


def peval(p, x):
    s = Fraction(0)
    for c in reversed(p):
        s = s * x + c
    return s


def ieval(p, x):
    """An enclosure of p over the interval x by Horner's rule in interval arithmetic."""
    s = (Fraction(0), Fraction(0))
    for c in reversed(p):
        s = iadd(imul(s, x), (c, c))
    return s


def gauss_legendre(n, width_bits=90):
    """Enclosures of the nodes and weights of the n-point Gauss-Legendre rule on [-1, 1]: the
    nodes bracket the n sign changes of P_n, refined by bisection to width 2^-width_bits, and
    the weights enclose 2 / ((1 - x^2) P_n'(x)^2) over each bracket."""
    p = legendre(n)
    dp = [i * c for i, c in enumerate(p)][1:]
    grid = [Fraction(k - 4096, 4096) for k in range(8193)]
    brackets = []
    for a, b in zip(grid, grid[1:]):
        fa, fb = peval(p, a), peval(p, b)
        assert fa != 0 and fb != 0
        if (fa < 0) != (fb < 0):
            while b - a > Fraction(1, 2**width_bits):
                m = (a + b) / 2
                fm = peval(p, m)
                assert fm != 0
                if (fm < 0) == (fa < 0):
                    a, fa = m, fm
                else:
                    b = m
            brackets.append((a, b))
    assert len(brackets) == n
    weights = []
    for x in brackets:
        d = ieval(dp, x)
        assert d[0] > 0 or d[1] < 0
        d2 = imul(d, d)
        x2 = imul(x, x)
        one = (1 - x2[1], 1 - x2[0])
        den = imul(one, d2)
        assert den[0] > 0
        weights.append((2 / den[1], 2 / den[0]))
    return brackets, weights


def gl3_cases():
    """The three-point rule: nodes 0 and +-sqrt(3/5), weights 8/9 and 5/9, values of x^4 and x^6,
    with the exact remainders: 0 for x^4 and 2/7 - 6/25 = 8/175 for x^6."""
    w = [Fraction(5, 9), Fraction(8, 9), Fraction(5, 9)]
    x2 = [Fraction(3, 5), Fraction(0), Fraction(3, 5)]
    out = []
    for power, integral in ((4, Fraction(2, 5)), (6, Fraction(2, 7))):
        f = [x ** (power // 2) for x in x2]
        remainder = integral - sum(a * b for a, b in zip(w, f))
        wlo, whi = [down(a) for a in w], [up(a) for a in w]
        flo, fhi = [down(b) for b in f], [up(b) for b in f]
        out.append((f"x^{power}", wlo, whi, flo, fhi, up(abs(remainder)), integral, remainder))
        if remainder != 0:
            out.append((f"x^{power}, remainder 0.9 of the true one", wlo, whi, flo, fhi,
                        down(abs(remainder) * Fraction(9, 10)), integral, remainder))
    return out


def gl8_complex():
    """The eight-point rule on e^(i x) e^((1 + i) x / 2) over [-1, 1].  The weights are
    w_j e^(i x_j) and the values e^((1 + i) x_j / 2); the integral is 2 sinh(z) / z for
    z = 1/2 + 3i/2.  Eq. (10) of Hsiang, George, and Anandkumar (arXiv:2611.09038v1, Appendix
    B.1), with the half-width h = 1 of [-1, 1] and the radius R = 4 h of a disk about its center,
    bounds the remainder by (16/3) M 4^-16, where M = e^(2 sqrt 10) bounds |e^(z x)| on the disk
    |x| <= 4."""
    nodes, weights = gauss_legendre(8)
    wre, wim, fre, fim = [], [], [], []
    for x, w in zip(nodes, weights):
        assert x[1] < 0 or x[0] > 0
        c = monotone(cos_bounds, x)
        s = monotone(sin_bounds, x)
        half = (x[0] / 2, x[1] / 2)
        e = monotone(exp_bounds_signed, half)
        ch = monotone(cos_bounds, half)
        sh = monotone(sin_bounds, half)
        wre.append(imul(w, c))
        wim.append(imul(w, s))
        fre.append(imul(e, ch))
        fim.append(imul(e, sh))
    total = (sum(w[0] for w in weights), sum(w[1] for w in weights))
    assert total[0] <= 2 <= total[1]
    a, b = Fraction(1, 2), Fraction(3, 2)
    ep, em = exp_bounds(a), exp_bounds_signed(-a)
    sinh = ((ep[0] - em[1]) / 2, (ep[1] - em[0]) / 2)
    cosh = ((ep[0] + em[0]) / 2, (ep[1] + em[1]) / 2)
    cb, sb = cos_bounds(b), sin_bounds(b)
    k = (Fraction(4, 5), Fraction(4, 5))
    re = imul(k, iadd(imul((a, a), imul(sinh, cb)), imul((b, b), imul(cosh, sb))))
    im = imul(k, iadd(imul((a, a), imul(cosh, sb)), imul((-b, -b), imul(sinh, cb))))
    sqrt10 = Fraction(316228, 100000)
    assert sqrt10 * sqrt10 >= 10
    M = exp_bounds(2 * sqrt10)[1]
    remainder = Fraction(16, 3) * M / Fraction(4) ** 16
    arrays = [[down(lo) for lo, _ in xs] if i % 2 == 0 else [up(hi) for _, hi in xs]
              for xs in (wre, wim, fre, fim) for i in (0, 1)]
    return arrays, re, im, remainder


def timing(host: Host, rng: random.Random) -> list[str]:
    """Seconds of one call of weightedSum on 0, 10^5, and 10^6 terms read from files, the median
    of three runs."""
    lines = []
    with tempfile.TemporaryDirectory() as d:
        for n in (0, 100_000, 1_000_000):
            c = [rng.uniform(-1, 1) for _ in range(2 * n)]
            arrays = (c[:n], [x + 2.0**-20 for x in c[:n]], c[n:], [x + 2.0**-20 for x in c[n:]])
            paths = []
            for name, xs in zip(("wlo", "whi", "flo", "fhi"), arrays):
                p = Path(d) / f"{name}.bin"
                p.write_bytes(struct.pack(f"<{n}Q", *map(bits, xs)))
                paths.append(f"file-u64:{p}")
            command = host.command("weightedSum", IV, paths + [f64(2.0**-30)])
            seconds = []
            for _ in range(3):
                start = time.perf_counter()
                out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
                seconds.append(time.perf_counter() - start)
            lines.append(f"  n = {n}: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    host = Host(args.host, args.module, args.jobs)
    rng = random.Random(20261204)
    failures = []

    reals = real_corpus(rng)
    real_keys = [host.add("weightedSum", IV, [arr(a), arr(b), arr(c), arr(d), f64(r)])
                 for _, a, b, c, d, r in reals]
    complexes = complex_corpus(rng)
    complex_keys = [host.add("complexWeightedSum", CIV, [arr(x) for x in case[1:9]]
                             + [f64(case[9]), f64(case[10])]) for case in complexes]
    gl3 = gl3_cases()
    gl3_keys = [host.add("weightedSum", IV, [arr(a), arr(b), arr(c), arr(d), f64(r)])
                for _, a, b, c, d, r, _, _ in gl3]
    gl8, gl8_re, gl8_im, gl8_rem = gl8_complex()
    rbar = up(gl8_rem)
    gl8_keys = [host.add("complexWeightedSum", CIV, [arr(x) for x in gl8] + [f64(r), f64(r)])
                for r in (rbar, 0.0)]
    stats = subprocess.run(host.command("complexWeightedSum", CIV,
                                        [arr([1.0])] * 8 + [f64(0.0), f64(0.0)], "call-stats"),
                           capture_output=True, text=True, check=True).stdout.split("\n")
    results = host.run()

    counts = {0: 0, 1: 0, 3: 0}
    ordinary_misses, ordinary_points = [], 0
    for (label, wlo, whi, flo, fhi, r), key in zip(reals, real_keys):
        part = results[key]
        counts[part[0]] = counts.get(part[0], 0) + 1
        ends = exact_sum(wlo, whi, flo, fhi, r)
        check_part(f"weightedSum {label}", len(wlo), part, ends, r, failures)
        if ends is not None and wlo == whi and flo == fhi and wlo:
            ordinary_points += 1
            s = ordinary_sum(wlo, flo)
            if math.isfinite(s) and Fraction(s) != ends[0]:
                ordinary_misses.append((label, s, ends[0], part))
    print(f"weightedSum: {len(reals)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"3 in {counts[3]}")

    ccounts = {0: 0, 1: 0, 3: 0}
    cmisses, cpoints = [], 0
    for case, key in zip(complexes, complex_keys):
        label, wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim = case
        res = results[key]
        ends = exact_complex(wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim)
        for part, e, r, name in ((res[:3], ends and ends[0], rre, "real"),
                                 (res[3:], ends and ends[1], rim, "imaginary")):
            ccounts[part[0]] = ccounts.get(part[0], 0) + 1
            check_part(f"complexWeightedSum {label}, {name} part", len(wrl), part, e, r, failures)
        if ends is not None and wrl == wrh and wil == wih and frl == frh and fil == fih and wrl:
            cpoints += 1
            re, im = ordinary_complex(list(zip(wrl, wil)), list(zip(frl, fil)))
            if math.isfinite(re) and math.isfinite(im) and (
                    Fraction(re) != ends[0][0] or Fraction(im) != ends[1][0]):
                cmisses.append((label, re, im, ends[0][0], ends[1][0]))
    print(f"complexWeightedSum: {len(complexes)} cases, parts with status 0: {ccounts[0]}, "
          f"1: {ccounts[1]}, 3: {ccounts[3]}")
    print(f"compiling the module: {host.compile_seconds:.3f} s; call-stats of complexWeightedSum "
          f"on one term: {' '.join(s for s in stats if s.startswith('stats'))}")

    print(f"binary64's ordinary sums miss the exact sum in {len(ordinary_misses)} of {ordinary_points} "
          f"valid nonempty real point cases with finite sums, among them:")
    shown = set()
    for label, s, exact, part in ordinary_misses:
        key = label.split(" n=")[0]
        if key in shown or len(shown) >= 4:
            continue
        shown.add(key)
        print(f"  {label}: ordinary {s!r}, exact minus ordinary {float(exact - Fraction(s)):.3g}; "
              f"weightedSum status {part[0]} [{unbits(part[1])!r}, {unbits(part[2])!r}]")
    print(f"binary64's ordinary complex sums miss the exact sum in {len(cmisses)} of {cpoints} valid "
          f"nonempty complex point cases with finite sums, among them:")
    shown = set()
    for label, re, im, ere, eim in cmisses:
        key = label.split(" n=")[0]
        if key in shown or len(shown) >= 4:
            continue
        shown.add(key)
        print(f"  {label}: ordinary ({re!r}, {im!r}), exact minus ordinary "
              f"({float(ere - Fraction(re)):.3g}, {float(eim - Fraction(im)):.3g})")

    print("three-point Gauss-Legendre rule with weights 5/9 and 8/9 enclosed by adjacent floats:")
    for (label, *_, r, integral, remainder), key in zip(gl3, gl3_keys):
        part = results[key]
        inside = contains(part, integral)
        print(f"  {label}: remainder {float(remainder):.6g}, widening {r!r}; status {part[0]}, "
              f"[{unbits(part[1])!r}, {unbits(part[2])!r}] {'contains' if inside else 'misses'} "
              f"the integral {float(integral)!r}")
        if Fraction(r) >= abs(remainder) and not inside:
            failures.append(f"Gauss-Legendre {label}: the accepted interval misses the integral")

    print("eight-point Gauss-Legendre rule on e^(i x) e^((1 + i) x / 2) over [-1, 1], remainder "
          f"from Cauchy's estimate {float(gl8_rem):.3g}:")
    for (r, name), key in zip(((rbar, "from Cauchy's estimate"), (0.0, "zero")), gl8_keys):
        res = results[key]
        re_in, im_in = contains_box(res[:3], *gl8_re), contains_box(res[3:], *gl8_im)
        print(f"  remainder {name}: real part status {res[0]} [{unbits(res[1])!r}, {unbits(res[2])!r}] "
              f"{'contains' if re_in else 'misses'} {float(gl8_re[0])!r}; imaginary part status "
              f"{res[3]} [{unbits(res[4])!r}, {unbits(res[5])!r}] {'contains' if im_in else 'misses'} "
              f"{float(gl8_im[0])!r}")
        if r > 0 and not (re_in and im_in):
            failures.append("Gauss-Legendre complex sum: an accepted part misses the integral")
        if r > 0:
            width = max(Fraction(unbits(res[2])) - Fraction(unbits(res[1])),
                        Fraction(unbits(res[5])) - Fraction(unbits(res[4])))
            print(f"  widest part {float(width):.6g}, of which the remainder contributes "
                  f"{2 * float(Fraction(r)):.6g}")
    mids = [[(Fraction(lo) + Fraction(hi)) / 2 for lo, hi in zip(gl8[i], gl8[i + 1])]
            for i in (0, 2, 4, 6)]
    ore, oim = ordinary_complex(list(zip(map(float, mids[0]), map(float, mids[1]))),
                                list(zip(map(float, mids[2]), map(float, mids[3]))))
    print(f"  the ordinary complex sum of the midpoints, ({ore!r}, {oim!r}), lies "
          f"{float(abs(Fraction(ore) - gl8_re[0])):.3g} and {float(abs(Fraction(oim) - gl8_im[0])):.3g} "
          "from the parts of the integral")

    print("time of one call of weightedSum in the host, process start and module load included:")
    for line in timing(host, rng):
        print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
