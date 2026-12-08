# /// script
# requires-python = ">=3.12"
# ///
"""The Fourier coefficients of the module libfouriercoeff against exact rational arithmetic.

Calls the exports fourierCoeff and fourierCoeffs of build/verified/libfouriercoeff.wasm in the
Wasmtime host.  The coefficient is zhat_k = (1/L) * integral over [0, L] of z(s) exp(-2 pi i k s/L).
The script encloses pi by Machin's formula and sin and cos by Taylor series with their remainders,
in Python's fractions, and from them the values of each input function on the cells of a mesh,
rounded outward to binary64; these are the inputs of the exports.  It requires:

- status 3 exactly for invalid input or |k| > 2^53 (K > 2^53), both intervals of fourierCoeff with
  one status, status 1 for an integrand that overflows, and status 0 within the conditions of
  fourierCoeff_accepts: |k| <= 2^53, 2^-400 <= L <= 2^400, and cells' intervals at most 2^400 in
  magnitude, including inputs at these thresholds;
- the inclusion of the exact coefficients of constants, of cos(2 pi m s/L) and sin(2 pi m s/L), of
  s (L - s), whose coefficients involve pi^2 and are enclosed with pi, and of the aliasing example
  sin(2 pi x) + (eps/2)(1 - cos(2 pi N x)) with eps = 1/5 and N = 8 (Hsiang, George, and
  Anandkumar, arXiv:2611.09038v1, Section 1), whose perturbation vanishes at the nodes j/8 but has
  the mean 1/10;
- for k = 0, the inclusion of the exact range [sum h_i zlo_i, sum h_i zhi_i] / L of the mean and
  of 0 in the imaginary interval; for a real input, intervals of modes k and -k that both meet the
  conjugate relation zhat_{-k} = conj zhat_k;
- that entry j of fourierCoeffs is fourierCoeff at the mode j - K, word for word;
- that each accepted interval of 1/(1 + s) on [0, 1] contains an independent enclosure of the
  coefficient by the midpoint rule on 1024 cells with its second-order remainder, evaluated with
  the enclosures of pi, sin, and cos;
- that every accepted interval within the conditions of fourierCoeff_width is at most the bound
  coeffWidth of Width.lean wide, computed exactly.

It reports the widths against the bound as the mesh is refined and as the mode grows, and the time
of calls as N and K grow.  Usage: uv run tests/fouriercoeff/check.py [--jobs J] HOST MODULE.  It
runs J calls at a time with --jobs J and four without.  Fails on any violated status or
inclusion."""
import argparse
import concurrent.futures
import functools
import math
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
INF = math.inf
NAN = math.nan
PAIR = "list:i64,f64,f64,i64,f64,f64"
VEC = "list:i64,array-u64,array-u64,array-u64,array-u64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


# Enclosures of pi, sin, and cos.

def arctan_inv(n: int, terms: int) -> tuple[Fraction, Fraction]:
    """arctan(1/n) between two partial sums of its alternating series."""
    s, x = Fraction(0), Fraction(1, n)
    for j in range(terms):
        s += (-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
    t = s + (-1) ** terms * x ** (2 * terms + 1) / (2 * terms + 1)
    return min(s, t), max(s, t)


def pi_bounds() -> tuple[Fraction, Fraction]:
    """pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    a, b = arctan_inv(5, 40), arctan_inv(239, 20)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


PI_LO, PI_HI = pi_bounds()
assert abs(PI_LO - Fraction(math.pi)) < Fraction(1, 2 ** 50) and PI_HI - PI_LO < Fraction(1, 2 ** 150)
GRID = 2 ** 110


def sincos_point(t: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """sin t and cos t to within the returned error, for |t| <= 6."""
    assert abs(t) <= 6
    s = c = Fraction(0)
    term = Fraction(1)
    n = 0
    while True:
        if n % 4 == 0:
            c += term
        elif n % 4 == 1:
            s += term
        elif n % 4 == 2:
            c -= term
        else:
            s -= term
        n += 1
        term = term * t / n
        if n > 8 and abs(term) < Fraction(1, 2 ** 120):
            return s, c, abs(term) * 2


def sincos(lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Intervals of sin and cos on [lo, hi]: the values at a dyadic point near the middle, after a
    reduction by a multiple of 2 pi with pi enclosed, widened by the distance to the ends."""
    n = round(float((lo + hi) / 2) / (2 * math.pi))
    if n >= 0:
        rlo, rhi = lo - 2 * n * PI_HI, hi - 2 * n * PI_LO
    else:
        rlo, rhi = lo - 2 * n * PI_LO, hi - 2 * n * PI_HI
    m = Fraction(round((rlo + rhi) / 2 * GRID), GRID)
    r = max(rhi - m, m - rlo)
    s, c, e = sincos_point(m)
    w = r + e
    return max(s - w, -1), min(s + w, 1), max(c - w, -1), min(c + w, 1)


def angle(m: int, L: Fraction, x: Fraction, y: Fraction) -> tuple[Fraction, Fraction]:
    """The interval of 2 pi m s / L for s in [x, y], m >= 0, 0 <= x <= y."""
    return 2 * PI_LO * m * x / L, 2 * PI_HI * m * y / L


# Input functions: exact interval values on a cell and exact coefficients.

def const(c: Fraction):
    return lambda x, y: (c, c)


def cos_m(m: int, L: Fraction):
    def f(x, y):
        _, _, lo, hi = sincos(*angle(m, L, x, y))
        return lo, hi
    return f


def sin_m(m: int, L: Fraction):
    def f(x, y):
        lo, hi, _, _ = sincos(*angle(m, L, x, y))
        return lo, hi
    return f


EPS, NODES = Fraction(1, 5), 8


def aliasing_pair(with_r: bool):
    """sin(2 pi x) + (eps/2)(1 - cos(2 pi N x)) on [0, 1], or sin(2 pi x) alone."""
    def f(x, y):
        a0, a1, _, _ = sincos(*angle(1, Fraction(1), x, y))
        if not with_r:
            return a0, a1
        _, _, c0, c1 = sincos(*angle(NODES, Fraction(1), x, y))
        return a0 + EPS / 2 * (1 - c1), a1 + EPS / 2 * (1 - c0)
    return f


def parabola(L: Fraction):
    """s (L - s), which is greatest at L/2."""
    def f(x, y):
        vals = [x * (L - x), y * (L - y)]
        if x <= L / 2 <= y:
            vals.append(L * L / 4)
        return min(vals), max(vals)
    return f


def recip(x, y):
    return 1 / (1 + y), 1 / (1 + x)


Box = tuple[Fraction, Fraction, Fraction, Fraction]
ZERO: Box = (Fraction(0),) * 4


def exact_const(c):
    return lambda k: (c, c, Fraction(0), Fraction(0)) if k == 0 else ZERO


def exact_cos(m):
    return lambda k: (Fraction(1, 2),) * 2 + (Fraction(0),) * 2 if abs(k) == m else ZERO


def exact_sin(m):
    def e(k):
        if k == m:
            return Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(-1, 2)
        if k == -m:
            return Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)
        return ZERO
    return e


def exact_aliasing_pair(with_r: bool):
    def e(k):
        if with_r and k == 0:
            return EPS / 2, EPS / 2, Fraction(0), Fraction(0)
        if with_r and abs(k) == NODES:
            return -EPS / 4, -EPS / 4, Fraction(0), Fraction(0)
        return exact_sin(1)(k)
    return e


def exact_parabola(L):
    def e(k):
        if k == 0:
            return L * L / 6, L * L / 6, Fraction(0), Fraction(0)
        return -L * L / (2 * PI_LO ** 2 * k * k), -L * L / (2 * PI_HI ** 2 * k * k), \
            Fraction(0), Fraction(0)
    return e


def mesh(L: float, n: int) -> list[float]:
    return [L * i / n if i < n else L for i in range(n + 1)]


def cells(f, xs) -> tuple[list[float], list[float]]:
    lo, hi = [], []
    for x, y in zip(xs, xs[1:]):
        a, b = f(Fraction(x), Fraction(y))
        lo.append(down(a))
        hi.append(up(b))
    return lo, hi


# The host.

class Host:
    """Calls with file arguments, run `jobs` at a time on the module that the host compiles once to
    MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, work: Path, jobs: int):
        self.host, self.module, self.work = host, str(Path(module).with_suffix(".cwasm")), work
        self.jobs = jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []
        self.count = 0

    def file(self, xs) -> str:
        self.count += 1
        p = self.work / f"a{self.count}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, export, xs, zlo, zhi, L, k):
        kind = PAIR if export == "fourierCoeff" else VEC
        return [self.host, "call", self.module, export, kind, self.file(xs), self.file(zlo),
                self.file(zhi), f"f64:{bits(L)}", f"i64:{k % 2 ** 64}"]

    def add(self, export, *args) -> int:
        self.calls.append(self.command(export, *args))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))

    def time(self, export, *args) -> float:
        command = self.command(export, *args)
        start = time.perf_counter()
        subprocess.run(command, capture_output=True, check=True)
        return time.perf_counter() - start


def valid(xs, zlo, zhi, L) -> bool:
    n = len(zlo)
    return (math.isfinite(L) and L > 0 and len(xs) == n + 1 and len(zhi) == n and len(xs) > 0
            and all(math.isfinite(x) for x in xs + zlo + zhi) and xs[0] == 0 and xs[-1] == L
            and all(xs[i] <= xs[i + 1] for i in range(n)) and all(l <= h for l, h in zip(zlo, zhi)))


def meets_accept(xs, zlo, zhi, L, k) -> bool:
    """The conditions of fourierCoeff_accepts: valid input, |k| <= 2^53, 2^-400 <= L <= 2^400,
    and cells' intervals at most 2^400 in magnitude."""
    return (valid(xs, zlo, zhi, L) and abs(k) <= 2 ** 53 and 2.0 ** -400 <= L <= 2.0 ** 400
            and all(abs(z) <= 2.0 ** 400 for z in zlo + zhi))


@functools.cache
def trig_mag(kappa: int, x: Fraction, L: Fraction) -> tuple[Fraction, Fraction]:
    """Upper bounds of |cos t| and |sin t| at t = 2 pi kappa x / L, from the enclosures of pi."""
    if kappa == 0 or x == 0:
        return Fraction(1), Fraction(0)
    s0, s1, c0, c1 = sincos(*angle(kappa, L, x, x))
    return max(abs(c0), abs(c1)), max(abs(s0), abs(s1))


def coeff_width(xs, zlo, zhi, L, kappa: int, part: int) -> Fraction:
    """coeffWidth trig xs zlo zhi L kappa, with trig = cos for part 0 and sin for part 1:
    (1/L) sum h_i (d_i min(1, |trig(2 pi kappa x_i / L)| + a_i + 2^-46) + M_i min(a_i, 2))
    + (N + 6) 2^-46 (1/L) sum h_i M_i + 2^-1070 (1/L) sum M_i + 2^-590, with
    a_i = 6.31 kappa h_i / L + kappa 2^-43, the left ends x_i and widths h_i of the cells, the
    widths d_i and magnitudes M_i of the cells' intervals of z, and N cells.  The magnitude of the
    sinusoid is bounded above, so the result is at least the exact bound."""
    FL = Fraction(L)
    first = mag = total = Fraction(0)
    for x, y, a, b in zip(xs, xs[1:], zlo, zhi):
        h = Fraction(y) - Fraction(x)
        M = max(abs(Fraction(a)), abs(Fraction(b)))
        ai = Fraction(631, 100) * kappa * h / FL + Fraction(kappa, 2 ** 43)
        t = trig_mag(kappa, Fraction(x), FL)[part]
        first += h * ((Fraction(b) - Fraction(a)) * min(Fraction(1), t + ai + Fraction(1, 2 ** 46))
                      + M * min(ai, Fraction(2)))
        mag += h * M
        total += M
    return (first / FL + Fraction(len(zlo) + 6, 2 ** 46) * mag / FL + total / 2 ** 1070 / FL
            + Fraction(1, 2 ** 590))


def widths(iv) -> tuple[Fraction, Fraction]:
    """The exact widths of the real and the imaginary interval."""
    return Fraction(iv[1]) - Fraction(iv[0]), Fraction(iv[3]) - Fraction(iv[2])


ratios: list[tuple[Fraction, str]] = []


def within_bound(iv, bounds: tuple[Fraction, Fraction], what: str) -> bool:
    """The real and the imaginary interval of iv are at most bounds[0] and bounds[1] wide; records
    the ratios of width to bound."""
    ok = True
    for w, b, part in zip(widths(iv), bounds, ("re", "im")):
        ratios.append((w / b, f"{what}, {part}"))
        ok = ok and w <= b
    return ok


def bounds_of(xs, zlo, zhi, L, kappa: int) -> tuple[Fraction, Fraction]:
    return coeff_width(xs, zlo, zhi, L, kappa, 0), coeff_width(xs, zlo, zhi, L, kappa, 1)


def coeffs(words: list[int], K: int):
    """The status and the intervals (relo, rehi, imlo, imhi) of the modes -K..K."""
    status, rest = words[0], words[1:]
    if status != 0:
        assert rest == [], words
        return status, {}
    m = 2 * K + 1
    assert len(rest) == 4 * m
    v = [unbits(w) for w in rest]
    return 0, {j - K: (v[j], v[m + j], v[2 * m + j], v[3 * m + j]) for j in range(m)}


failures: list[str] = []


def require(ok: bool, what: str):
    if not ok:
        failures.append(what)


def contains(iv, box: Box) -> bool:
    """The intervals iv = (relo, rehi, imlo, imhi) contain the box of real and imaginary parts."""
    return (Fraction(iv[0]) <= box[0] and box[1] <= Fraction(iv[1])
            and Fraction(iv[2]) <= box[2] and box[3] <= Fraction(iv[3]))


def width(iv) -> float:
    return max(iv[1] - iv[0], iv[3] - iv[2])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    host_path, module = args.host, args.module
    with tempfile.TemporaryDirectory() as tmp:
        host = Host(host_path, module, Path(tmp), args.jobs)
        known = []
        for n in (8, 32, 128):
            for L in (1.0, 6.0):
                xs = mesh(L, n)
                FL = Fraction(L)
                known += [(f"constant 3/2, L={L}, N={n}", xs, L, const(Fraction(3, 2)),
                           exact_const(Fraction(3, 2)), 3),
                          (f"cos(2 pi 2 s/L), L={L}, N={n}", xs, L, cos_m(2, FL), exact_cos(2), 3),
                          (f"sin(2 pi s/L), L={L}, N={n}", xs, L, sin_m(1, FL), exact_sin(1), 3),
                          (f"s(L-s), L={L}, N={n}", xs, L, parabola(FL), exact_parabola(FL), 3)]
        # The aliasing pair (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Section 1).
        for n in (64, 256, 1024):
            xs = mesh(1.0, n)
            known += [(f"aliasing pair a + r, N={n}", xs, 1.0, aliasing_pair(True),
                       exact_aliasing_pair(True), 9),
                      (f"aliasing pair a, N={n}", xs, 1.0, aliasing_pair(False),
                       exact_aliasing_pair(False), 9)]
        jobs = []
        for name, xs, L, f, exact, K in known:
            zlo, zhi = cells(f, xs)
            jobs.append((name, xs, zlo, zhi, L, exact, K, host.add("fourierCoeffs", xs, zlo, zhi, L, K),
                         {k: host.add("fourierCoeff", xs, zlo, zhi, L, k) for k in (-K, -1, 0, 1, K)}))
        # The independent quadrature of 1/(1 + s).
        rx = mesh(1.0, 256)
        rlo, rhi = cells(recip, rx)
        rcall = host.add("fourierCoeffs", rx, rlo, rhi, 1.0, 3)
        # Statuses.
        u4 = mesh(1.0, 4)
        one4 = [1.0] * 4
        status_cases = [
            ("k = 2^53", u4, one4, one4, 1.0, 2 ** 53), ("k = -2^53", u4, one4, one4, 1.0, -2 ** 53),
            ("k = 2^53 + 1", u4, one4, one4, 1.0, 2 ** 53 + 1), ("k = -2^63", u4, one4, one4, 1.0, -2 ** 63),
            ("overflowing z", [0.0, 1.0], [-MAXF], [MAXF], 1.0, 1),
            ("frequency overflow", [0.0, 5e-324], [1.0], [1.0], 5e-324, 1),
            ("L = 0", [0.0], [], [], 0.0, 0), ("L < 0", [0.0, -1.0], [1.0], [1.0], -1.0, 0),
            ("L NaN", [0.0, 1.0], [1.0], [1.0], NAN, 0), ("L inf", [0.0, INF], [1.0], [1.0], INF, 0),
            ("first point", [0.5, 1.0], [1.0], [1.0], 1.0, 0), ("last point", [0.0, 1.0], [1.0], [1.0], 2.0, 0),
            ("descending", [0.0, 0.75, 0.5, 1.0], [1.0] * 3, [1.0] * 3, 1.0, 0),
            ("zlo > zhi", [0.0, 1.0], [2.0], [1.0], 1.0, 0), ("NaN z", [0.0, 1.0], [NAN], [1.0], 1.0, 0),
            ("sizes", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], 1.0, 0), ("zhi short", [0.0, 1.0], [1.0], [], 1.0, 0),
            ("cell of length 0", [0.0, 0.5, 0.5, 1.0], [1.0, -1e300, 1.0], [1.0, 1e300, 1.0], 1.0, 1),
            ("L = 2^400, |z| = 2^400", [0.0, 2.0 ** 399, 2.0 ** 400], [-2.0 ** 400, 0.0],
             [2.0 ** 400, 2.0 ** 400], 2.0 ** 400, 2 ** 53),
            ("L = 2^-400", [0.0, 2.0 ** -401, 2.0 ** -400], [-2.0 ** 400, 1.0], [1.0, 2.0 ** 400],
             2.0 ** -400, -2 ** 53),
            ("|z| = 2^1000", [0.0, 1.0], [-2.0 ** 1000], [2.0 ** 1000], 1.0, 1)]
        scalls = [host.add("fourierCoeff", xs, zlo, zhi, L, k) for _, xs, zlo, zhi, L, k in status_cases]
        kcalls = [host.add("fourierCoeffs", u4, one4, one4, 1.0, K) for K in (2 ** 53 + 1, 2 ** 64 - 1)]
        start = time.perf_counter()
        out = host.run()
        print(f"{len(host.calls)} calls in {time.perf_counter() - start:.1f} s")

        for (name, xs, zlo, zhi, L, k), i in zip(status_cases, scalls):
            w = out[i]
            s1, s2 = w[0], w[3]
            require(s1 == s2, f"{name}: statuses {s1} and {s2}")
            invalid = not valid(xs, zlo, zhi, L) or abs(k) > 2 ** 53
            require((s1 == 3) == invalid, f"{name}: status {s1}, invalid {invalid}")
            if name in ("overflowing z", "frequency overflow"):
                require(s1 == 1, f"{name}: status {s1}")
            if meets_accept(xs, zlo, zhi, L, k):
                require(s1 == 0, f"{name}: status {s1} within the acceptance conditions")
                if s1 == 0:
                    iv = tuple(unbits(x) for x in (w[1], w[2], w[4], w[5]))
                    require(within_bound(iv, bounds_of(xs, zlo, zhi, L, abs(k)), name),
                            f"{name}: width {[float(x) for x in widths(iv)]} above the bound")
            if name == "cell of length 0":
                require(s1 == 0, f"{name}: status {s1}")
        for i in kcalls:
            require(out[i] == [3], f"K > 2^53: {out[i]}")
        print(f"statuses: {len(status_cases)} inputs of fourierCoeff, "
              f"{sum(meets_accept(*c[1:]) for c in status_cases)} within the acceptance conditions, "
              "and 2 counts of fourierCoeffs")

        checked = bounded = 0
        for name, xs, zlo, zhi, L, exact, K, mcall, singles in jobs:
            status, iv = coeffs(out[mcall], K)
            require(status == 0 or not meets_accept(xs, zlo, zhi, L, 0), f"{name}: status {status}")
            if status != 0:
                continue
            for k, box in iv.items():
                require(contains(box, exact(k)), f"{name}: mode {k} {box} misses {exact(k)}")
                checked += 1
                if meets_accept(xs, zlo, zhi, L, k):
                    require(within_bound(box, bounds_of(xs, zlo, zhi, L, abs(k)), f"{name}, k={k}"),
                            f"{name}: mode {k} width {[float(x) for x in widths(box)]} above the bound")
                    bounded += 1
            for k, i in singles.items():
                w = out[i]
                j = k + K
                m = 2 * K + 1
                mw = out[mcall][1:]
                require(w == [0, mw[j], mw[m + j], 0, mw[2 * m + j], mw[3 * m + j]],
                        f"{name}: fourierCoeff at {k} differs from entry {j} of fourierCoeffs")
            FL = Fraction(L)
            low = sum((Fraction(y) - Fraction(x)) * Fraction(a) for x, y, a in zip(xs, xs[1:], zlo)) / FL
            high = sum((Fraction(y) - Fraction(x)) * Fraction(b) for x, y, b in zip(xs, xs[1:], zhi)) / FL
            require(contains(iv[0], (low, high, Fraction(0), Fraction(0))), f"{name}: mode 0 range")
            for k in range(1, K + 1):
                a, b = iv[k], iv[-k]
                require(max(a[0], b[0]) <= min(a[1], b[1]) and max(a[2], -b[3]) <= min(a[3], -b[2]),
                        f"{name}: modes {k} and {-k} contradict conjugate symmetry")
        print(f"known coefficients: {checked} modes of {len(jobs)} inputs contain the exact values; "
              "mode 0 contains the exact range of the mean; modes k and -k meet the conjugate "
              "relation; fourierCoeff equals the entries of fourierCoeffs; "
              f"{bounded} modes are at most coeffWidth wide")

        # The perturbation that vanishes at the grid points.
        for name, xs, zlo, zhi, L, exact, K, mcall, singles in jobs:
            if name.startswith("aliasing pair"):
                _, iv = coeffs(out[mcall], K)
                r0 = iv[0]
                print(f"  {name}: zhat_0 in [{r0[0]:.6f}, {r0[1]:.6f}], contains 0: "
                      f"{r0[0] <= 0 <= r0[1]}, contains 1/10: {r0[0] <= 0.1 <= r0[1]}")
                if name == "aliasing pair a + r, N=1024":
                    require(r0[0] > 0, "the zero mode of a + r does not exclude 0")
                if name == "aliasing pair a, N=1024":
                    require(r0[1] < 0.1, "the zero mode of a does not exclude 1/10")
        print("  r(j/8) = (eps/2)(1 - cos(2 pi j)) = 0 at the nodes j/8, so the samples of a and a + r "
              "agree, while the exact mean of r is 1/10")

        # The independent quadrature: midpoint rule on 1024 cells with the remainder
        # h^2 M2 / 24, M2 = |z''| + 2 |z'| w + |z| w^2 <= 2 + 2 w + w^2 for w = 2 pi |k|, and 0 for
        # the sine's integrand at k = 0, which vanishes.
        status, iv = coeffs(out[rcall], 3)
        require(status == 0, f"1/(1+s): status {status}")
        n = 1024
        h = Fraction(1, n)
        for k in range(-3, 4):
            re_lo = re_hi = im_lo = im_hi = Fraction(0)
            for i in range(n):
                t = (i + Fraction(1, 2)) * h
                z = 1 / (1 + t)
                a0, a1 = (2 * PI_LO * k * t, 2 * PI_HI * k * t) if k >= 0 else \
                    (2 * PI_HI * k * t, 2 * PI_LO * k * t)
                s0, s1, c0, c1 = sincos(a0, a1)
                re_lo += h * z * c0
                re_hi += h * z * c1
                im_lo -= h * z * s1
                im_hi -= h * z * s0
            w = 2 * PI_HI * abs(k)
            rem = h * h * (2 + 2 * w + w * w) / 24
            rem_sin = rem if k != 0 else Fraction(0)
            box = (re_lo - rem, re_hi + rem, im_lo - rem_sin, im_hi + rem_sin)
            require(contains(iv[k], box),
                    f"1/(1+s): mode {k} {iv[k]} misses the quadrature {[float(b) for b in box]}")
            bound = bounds_of(rx, rlo, rhi, 1.0, abs(k))
            require(within_bound(iv[k], bound, f"1/(1+s), k={k}"),
                    f"1/(1+s): mode {k} width above the bound")
            print(f"  1/(1+s), k={k:+d}: program widths {float(widths(iv[k])[0]):.3e} and "
                  f"{float(widths(iv[k])[1]):.3e}, bounds {float(bound[0]):.3e} and "
                  f"{float(bound[1]):.3e}, quadrature width "
                  f"{float(max(box[1] - box[0], box[3] - box[2])):.3e}, contains the quadrature: "
                  f"{contains(iv[k], box)}")

        # Widths under refinement and as the mode grows, for the input a + r of the aliasing pair.
        print("widths of the aliasing pair's a + r on [0, 1], N cells, against the bounds "
              "coeffWidth for the real and the imaginary part, the larger of modes k and -k:")
        print("       N    k    re width    re bound   ratio    im width    im bound   ratio")
        wcalls = []
        for n in (64, 256, 1024, 4096):
            xs = mesh(1.0, n)
            zlo, zhi = cells(aliasing_pair(True), xs)
            wcalls.append((n, xs, zlo, zhi, host.add("fourierCoeffs", xs, zlo, zhi, 1.0, 32)))
        wout = host.run()
        for n, xs, zlo, zhi, i in wcalls:
            status, iv = coeffs(wout[i], 32)
            require(status == 0, f"widths N={n}: status {status}")
            for k in (0, 1, 8, 32):
                bound = bounds_of(xs, zlo, zhi, 1.0, k)
                wr = max(widths(iv[k])[0], widths(iv[-k])[0])
                wi = max(widths(iv[k])[1], widths(iv[-k])[1])
                require(within_bound(iv[k], bound, f"a + r, N={n}, k={k}")
                        and within_bound(iv[-k], bound, f"a + r, N={n}, k={-k}"),
                        f"widths N={n}: mode {k} above the bound")
                print(f"  {n:6d} {k:4d} {float(wr):11.3e} {float(bound[0]):11.3e} "
                      f"{float(bound[0] / wr):7.3f} {float(wi):11.3e} {float(bound[1]):11.3e} "
                      + (f"{float(bound[1] / wi):7.3f}" if wi > Fraction(1, 2 ** 900) else "      -"))
        top, what = max(ratios)
        print(f"width checks: {len(ratios)} intervals of accepted results within the conditions of "
              f"the width theorem; the largest ratio of width to bound is 1 - {float(1 - top):.3e}, "
              f"at {what}")

        # Time of calls of fourierCoeffs as N and K grow.
        print("time of a call of fourierCoeffs, process start included, median of three:")
        for n, K in ((1024, 16), (4096, 16), (16384, 16), (4096, 4), (4096, 64)):
            xs = mesh(1.0, n)
            zlo, zhi = [0.0] * n, [1.0] * n
            t = sorted(host.time("fourierCoeffs", xs, zlo, zhi, 1.0, K) for _ in range(3))[1]
            print(f"  N={n:6d}, K={K:3d} ({2 * K + 1:3d} modes): {t:.3f} s")

    if failures:
        print(f"{len(failures)} failures:")
        for f in failures[:40]:
            print("  " + f)
        sys.exit(1)
    print("no failures")


if __name__ == "__main__":
    main()
