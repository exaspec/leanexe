# /// script
# requires-python = ">=3.12"
# ///
"""The bridge from the radix-2 transform to the Fourier coefficients, module fftbridge, against
exact rational arithmetic, and its comparison with the direct enclosures of libfouriercoeff.

Calls the export fftCoeffs of build/verified/fftbridge.wasm, and fourierCoeffs of
build/verified/libfouriercoeff.wasm, in the Wasmtime host.  The coefficient is
zhat_k = (1/L) * integral over [0, L] of z(s) exp(-2 pi i k s/L).  The script encloses pi by
Machin's formula and sin and cos by Taylor series with their remainders, in Python's fractions; the
samples z(jL/N) of each input function are the binary64 values nearest to the midpoints of their
enclosures, and eta is a binary64 bound of the distance from each sample to the enclosure's ends.
For every input it requires:

- status 3 exactly for invalid input (a length other than 2 * 2^m, a NaN or an infinity, L not
  finite and positive, M2 or eta not finite and nonnegative, or 2K > N), empty arrays unless the
  status is 0, and status 0 for valid input with mass at most 2^500 and L, M2, eta at most 2^100,
  the premise of fftCoeffs_accepts, including inputs at these thresholds;
- with status 0, 2K + 1 entries of finite ordered intervals, and in each the exact coefficients of
  every function of the stated class whose samples the input holds: trigonometric polynomials with
  frequencies below and above N/2, among them pairs with the same samples that alias one mode onto
  another, 1/(2 + cos 2 pi s), whose coefficients are (sqrt 3 - 2)^|k| / sqrt 3, the polynomial
  p + iq with p = s^2 (1 - s)^2 and q = p (1 - 2s), whose samples are exact and whose modes k and -k
  differ, and the aliasing pair sin 2 pi s and sin 2 pi s + (eps/2)(1 - cos 16 pi s),
  whose samples at the nodes j/8 agree;
- the radius that the README states: each accepted interval contains the exact discrete transform
  X_k/N of the input widened by L^2 M2/(3 N^2) + eta, and is at most twice the radius
  r = L^2 M2/(3 N^2) + eta + (m (5/2^49) M + 2^-1000)/N wide, to within a relative 2^-30;
- TightBridge: on input that meets ModerateBridge, every end lies within
  tightSlack = (r + f)(1 + 2^-16) + M/(2^40 N) + 2^-900 of the part of X_k/N, with f the last term
  of r;

It compares the intervals with those of fourierCoeffs from the cells' intervals of the same
functions on N cells: both contain the exact coefficients, and it reports the widths of both as N
grows, and the time of a call.  With --fault NAME the script corrupts the results that it reads,
as a wrong program would: radius shrinks every interval to a quarter of its width, alias removes
the term L^2 M2/(3 N^2) from both ends, slot exchanges the entries of the modes k and -k, status
reports status 3 for valid input, accept reports status 1 for input that meets the acceptance
premise, fft removes the transform's error term from both ends, and wide widens every interval
tenfold for N >= 512; it succeeds when the checks detect the fault.
Usage: uv run tests/fftbridge/check.py [--jobs J] HOST BRIDGE.wasm COEFF.wasm [--fault NAME].  It
runs J calls at a time with --jobs J and four without.  Fails on any violated status, inclusion,
or radius."""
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

INF = math.inf
NAN = math.nan
VEC = "list:i64,array-u64,array-u64,array-u64,array-u64"
MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


# Enclosures of pi, sin, and cos.

def arctan_inv(n: int, terms: int) -> tuple[Fraction, Fraction]:
    s, x = Fraction(0), Fraction(1, n)
    for j in range(terms):
        s += (-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
    t = s + (-1) ** terms * x ** (2 * terms + 1) / (2 * terms + 1)
    return min(s, t), max(s, t)


def pi_bounds() -> tuple[Fraction, Fraction]:
    a, b = arctan_inv(5, 40), arctan_inv(239, 20)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


PI_LO, PI_HI = pi_bounds()
assert PI_HI - PI_LO < Fraction(1, 2 ** 150)
GRID = 2 ** 110


def sincos_point(t: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    assert abs(t) <= 7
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
    """Intervals of sin and cos on [lo, hi], after a reduction by a multiple of 2 pi."""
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


TABLES: dict[int, list[tuple[Fraction, Fraction, Fraction, Fraction]]] = {}


def roots(n: int):
    """For t < n, intervals (sin lo, sin hi, cos lo, cos hi) of the angle 2 pi t / n."""
    if n not in TABLES:
        TABLES[n] = [sincos(2 * PI_LO * t / n, 2 * PI_HI * t / n) for t in range(n)]
    return TABLES[n]


# Rational intervals.

def imul(a: Fraction, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    return (a * lo, a * hi) if a >= 0 else (a * hi, a * lo)


Box = tuple[Fraction, Fraction, Fraction, Fraction]


def box_contains(iv, box: Box) -> bool:
    return (Fraction(iv[0]) <= box[0] and box[1] <= Fraction(iv[1])
            and Fraction(iv[2]) <= box[2] and box[3] <= Fraction(iv[3]))


# Input functions.  A function is given by its sample enclosures at the nodes jL/N, its exact
# coefficients, and a bound M2 of |z''| on [0, L].

class Tones:
    """z(s) = sum c_f exp(2 pi i f s / L) with complex rational c_f = (re, im)."""

    def __init__(self, terms: dict[int, tuple[Fraction, Fraction]], L: Fraction):
        self.terms, self.L = terms, L

    def samples(self, n: int) -> list[Box]:
        tab = roots(n)
        out = []
        for j in range(n):
            rl = rh = il = ih = Fraction(0)
            for f, (a, b) in self.terms.items():
                sl, sh, cl, ch = tab[(f * j) % n]
                # (a + ib)(c + is) = (ac - bs) + i(as + bc)
                p = imul(a, cl, ch)
                q = imul(-b, sl, sh)
                r = imul(a, sl, sh)
                t = imul(b, cl, ch)
                rl, rh = rl + p[0] + q[0], rh + p[1] + q[1]
                il, ih = il + r[0] + t[0], ih + r[1] + t[1]
            out.append((rl, rh, il, ih))
        return out

    def exact(self, k: int) -> Box:
        a, b = self.terms.get(k, (Fraction(0), Fraction(0)))
        return a, a, b, b

    def m2(self) -> Fraction:
        return sum((abs(a) + abs(b)) * (2 * PI_HI * abs(f) / self.L) ** 2
                   for f, (a, b) in self.terms.items())

    def cells(self, xs: list[float]) -> tuple[list[float], list[float]]:
        """Intervals of the real part on the cells of a mesh, for real inputs only."""
        assert all(b == 0 for (_, b) in self.terms.values()) or self.real_sym()
        lo, hi = [], []
        for x, y in zip(xs, xs[1:]):
            a, b = Fraction(x), Fraction(y)
            total_lo = total_hi = Fraction(0)
            for f, (c, d) in self.terms.items():
                ang = (2 * PI_LO * f * a / self.L, 2 * PI_HI * f * b / self.L) if f >= 0 else \
                    (2 * PI_HI * f * b / self.L, 2 * PI_LO * f * a / self.L)
                sl, sh, cl, ch = sincos(*ang)
                p = imul(c, cl, ch)
                q = imul(-d, sl, sh)
                total_lo += p[0] + q[0]
                total_hi += p[1] + q[1]
            lo.append(down(total_lo))
            hi.append(up(total_hi))
        return lo, hi

    def real_sym(self) -> bool:
        return all(self.terms.get(-f, (None, None)) == (a, -b) for f, (a, b) in self.terms.items())


def sqrt3() -> tuple[Fraction, Fraction]:
    s = math.isqrt(3 * 4 ** 80)
    return Fraction(s, 2 ** 80), Fraction(s + 1, 2 ** 80)


S3_LO, S3_HI = sqrt3()


class Recip:
    """z(s) = 1 / (2 + cos 2 pi s) on [0, 1]: zhat_k = (sqrt 3 - 2)^|k| / sqrt 3, and
    z'' = 4 pi^2 (cos/(2 + cos)^2 + 2 sin^2/(2 + cos)^3), at most 12 pi^2 < 120."""
    L = Fraction(1)

    def samples(self, n: int) -> list[Box]:
        out = []
        for t in range(n):
            _, _, cl, ch = roots(n)[t]
            out.append((1 / (2 + ch), 1 / (2 + cl), Fraction(0), Fraction(0)))
        return out

    def exact(self, k: int) -> Box:
        a = abs(k)
        mlo, mhi = (2 - S3_HI) ** a, (2 - S3_LO) ** a
        if a % 2 == 1:
            lo, hi = -mhi / S3_LO, -mlo / S3_HI
        else:
            lo, hi = mlo / S3_HI, mhi / S3_LO
        return lo, hi, Fraction(0), Fraction(0)

    def m2(self) -> Fraction:
        return Fraction(120)

    def cells(self, xs):
        lo, hi = [], []
        for x, y in zip(xs, xs[1:]):
            _, _, cl, ch = sincos(2 * PI_LO * Fraction(x), 2 * PI_HI * Fraction(y))
            lo.append(down(1 / (2 + ch)))
            hi.append(up(1 / (2 + cl)))
        return lo, hi


def poly_eval(c, s):
    return sum(a * s ** n for n, a in enumerate(c))


def poly_der(c):
    return [n * a for n, a in enumerate(c)][1:]


def poly_abs_max(c, cells: int = 256) -> Fraction:
    """A bound of |c(s)| on [0, 1] by interval Horner on equal cells."""
    best = Fraction(0)
    for t in range(cells):
        a, b = Fraction(t, cells), Fraction(t + 1, cells)
        lo = hi = Fraction(c[-1]) if c else Fraction(0)
        for coef in reversed(c[:-1]):
            prods = [lo * a, lo * b, hi * a, hi * b]
            lo, hi = min(prods) + coef, max(prods) + coef
        best = max(best, abs(lo), abs(hi))
    return best


class Poly:
    """z(s) = p(s) + i q(s) on [0, 1] for polynomials with rational coefficients, lowest degree
    first, with z(0) = z(1) and z'(0) = z'(1).  Repeated integration by parts gives
    zhat_k = sum_j (-1)^j (z^(j)(1) - z^(j)(0)) / (-2 pi i k)^(j+1) for k /= 0, and
    |z''| <= sqrt(max|p''|^2 + max|q''|^2)."""
    L = Fraction(1)

    def __init__(self, p, q):
        self.p, self.q = [Fraction(a) for a in p], [Fraction(a) for a in q]
        assert poly_eval(self.p, 1) == poly_eval(self.p, 0)
        assert poly_eval(self.q, 1) == poly_eval(self.q, 0)
        assert poly_eval(poly_der(self.p), 1) == poly_eval(poly_der(self.p), 0)
        assert poly_eval(poly_der(self.q), 1) == poly_eval(poly_der(self.q), 0)
        b = (poly_abs_max(poly_der(poly_der(self.p))) ** 2
             + poly_abs_max(poly_der(poly_der(self.q))) ** 2)
        m = up(Fraction(math.sqrt(float(b))))
        while Fraction(m) ** 2 < b:
            m = math.nextafter(m, INF)
        self.bound = Fraction(m)

    def samples(self, n: int) -> list[Box]:
        out = []
        for j in range(n):
            a, b = poly_eval(self.p, Fraction(j, n)), poly_eval(self.q, Fraction(j, n))
            out.append((a, a, b, b))
        return out

    def exact(self, k: int) -> Box:
        if k == 0:
            a = sum(c / (n + 1) for n, c in enumerate(self.p))
            b = sum(c / (n + 1) for n, c in enumerate(self.q))
            return a, a, b, b
        rl = rh = il = ih = Fraction(0)
        dp, dq = self.p, self.q
        j = 0
        while dp or dq:
            # D = (-1)^j (z^(j)(1) - z^(j)(0)) = x + i y
            x = (-1) ** j * (poly_eval(dp, 1) - poly_eval(dp, 0))
            y = (-1) ** j * (poly_eval(dq, 1) - poly_eval(dq, 0))
            # 1/(-2 pi i k)^(j+1) = i^(j+1) / (2 pi k)^(j+1)
            e = j + 1
            tlo = 1 / (2 * PI_HI * abs(k)) ** e
            thi = 1 / (2 * PI_LO * abs(k)) ** e
            sgn = 1 if k > 0 or e % 2 == 0 else -1
            # i^e (x + i y) = (re, im)
            re, im = [(x, y), (-y, x), (-x, -y), (y, -x)][e % 4]
            for part, (lo_acc, hi_acc) in (("re", (rl, rh)), ("im", (il, ih))):
                c = sgn * (re if part == "re" else im)
                lo, hi = imul(c, tlo, thi)
                if part == "re":
                    rl, rh = lo_acc + lo, hi_acc + hi
                else:
                    il, ih = lo_acc + lo, hi_acc + hi
            dp, dq = poly_der(dp), poly_der(dq)
            j += 1
        return rl, rh, il, ih

    def m2(self) -> Fraction:
        return self.bound


EPS = Fraction(1, 5)


def aliasing_pair(with_r: bool) -> Tones:
    """sin 2 pi s, plus (eps/2)(1 - cos 16 pi s) with eps = 1/5, on [0, 1]."""
    terms = {1: (Fraction(0), Fraction(-1, 2)), -1: (Fraction(0), Fraction(1, 2))}
    if with_r:
        terms[0] = (EPS / 2, Fraction(0))
        terms[8] = (-EPS / 4, Fraction(0))
        terms[-8] = (-EPS / 4, Fraction(0))
    return Tones(terms, Fraction(1))


def sampled(fn, n: int) -> tuple[list[float], float]:
    """The samples nearest to the midpoints of the enclosures, and eta."""
    xs, eta = [], Fraction(0)
    for rl, rh, il, ih in fn.samples(n):
        a, b = float((rl + rh) / 2), float((il + ih) / 2)
        xs += [a, b]
        d = max(abs(Fraction(a) - rl), abs(rh - Fraction(a))) + \
            max(abs(Fraction(b) - il), abs(ih - Fraction(b)))
        eta = max(eta, d)
    return xs, up(eta)


# The specification's predicates.

def levels(n: int) -> int | None:
    return n.bit_length() - 1 if n > 0 and n & (n - 1) == 0 else None


def valid(xs, L, K, M2, eta) -> bool:
    n = len(xs) // 2
    return (len(xs) % 2 == 0 and levels(n) is not None and all(math.isfinite(x) for x in xs)
            and math.isfinite(L) and L > 0 and math.isfinite(M2) and M2 >= 0
            and math.isfinite(eta) and eta >= 0 and 2 * K <= n)


def mass(xs) -> Fraction:
    return sum((abs(Fraction(x)) for x in xs), Fraction(0))


def moderate(xs, L, K, M2, eta) -> bool:
    return (valid(xs, L, K, M2, eta) and mass(xs) <= 2 ** 500 and L <= 2.0 ** 100
            and M2 <= 2.0 ** 100 and eta <= 2.0 ** 100)


def alias_term(L, M2, n) -> Fraction:
    return Fraction(L) ** 2 * Fraction(M2) / (3 * n * n)


def fft_term(xs) -> Fraction:
    """The transform's error bound over N, (m (5/2^49) M + 2^-1000)/N: fftTerm of Spec.lean."""
    n = len(xs) // 2
    return (levels(n) * Fraction(5, 2 ** 49) * mass(xs) + Fraction(1, 2 ** 1000)) / n


def tight_slack(xs, L, M2, eta) -> Fraction:
    """tightSlack of Spec.lean: (r + f)(1 + 2^-16) + M/(2^40 N) + 2^-900."""
    return (radius(xs, L, M2, eta) + fft_term(xs)) * (1 + Fraction(1, 2 ** 16)) + \
        mass(xs) / (2 ** 40 * (len(xs) // 2)) + Fraction(1, 2 ** 900)


def radius(xs, L, M2, eta) -> Fraction:
    n = len(xs) // 2
    m = levels(n)
    return alias_term(L, M2, n) + Fraction(eta) + \
        (m * Fraction(5, 2 ** 49) * mass(xs) + Fraction(1, 2 ** 1000)) / n


def dft(xs, k: int) -> Box:
    """The exact X_k / N of the input, enclosed."""
    n = len(xs) // 2
    tab = roots(n)
    rl = rh = il = ih = Fraction(0)
    for j in range(n):
        a, b = Fraction(xs[2 * j]), Fraction(xs[2 * j + 1])
        sl, sh, cl, ch = tab[(j * k) % n]
        # (a + ib)(c - is) = (ac + bs) + i(bc - as)
        p, q = imul(a, cl, ch), imul(b, sl, sh)
        r, t = imul(b, cl, ch), imul(-a, sl, sh)
        rl, rh = rl + p[0] + q[0], rh + p[1] + q[1]
        il, ih = il + r[0] + t[0], ih + r[1] + t[1]
    return rl / n, rh / n, il / n, ih / n


# The host.

class Host:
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

    def bridge(self, xs, L, K, M2, eta) -> list[str]:
        return [self.host, "call", self.module, "fftCoeffs", VEC, self.file(xs), f"f64:{bits(L)}",
                f"i64:{K % 2 ** 64}", f"f64:{bits(M2)}", f"f64:{bits(eta)}"]

    def direct(self, mesh, zlo, zhi, L, K) -> list[str]:
        return [self.host, "call", self.module, "fourierCoeffs", VEC, self.file(mesh),
                self.file(zlo), self.file(zhi), f"f64:{bits(L)}", f"i64:{K}"]

    def add(self, command) -> int:
        self.calls.append(command)
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.calls = []
        return out

    def time(self, command) -> float:
        start = time.perf_counter()
        subprocess.run(command, capture_output=True, check=True)
        return time.perf_counter() - start


def parse(words: list[int], K: int):
    status, rest = words[0], words[1:]
    if status != 0:
        return status, rest, None
    m = 2 * K + 1
    if len(rest) != 4 * m:
        return status, rest, None
    v = [unbits(w) for w in rest]
    return 0, rest, {j - K: (v[j], v[m + j], v[2 * m + j], v[3 * m + j]) for j in range(m)}


def corrupt(fault, case, words: list[int]) -> list[int]:
    xs, L, K, M2, eta = case
    if fault == "status" and valid(*case) and words[0] == 0:
        return [3]
    if fault == "accept" and moderate(*case) and words[0] == 0:
        return [1]
    if words[0] != 0 or fault not in ("radius", "alias", "slot", "fft", "wide"):
        return words
    if fault == "wide" and len(xs) // 2 < 512:
        return words
    m = 2 * K + 1
    v = [unbits(w) for w in words[1:]]
    ends = [(v[j], v[m + j]) for j in range(m)] + [(v[2 * m + j], v[3 * m + j]) for j in range(m)]
    if fault == "radius":
        ends = [((lo + hi) / 2 - (hi - lo) / 8, (lo + hi) / 2 + (hi - lo) / 8) for lo, hi in ends]
    elif fault == "alias":
        a = float(alias_term(L, M2, len(xs) // 2))
        ends = [(lo + a, hi - a) if lo + a <= hi - a else ((lo + hi) / 2,) * 2 for lo, hi in ends]
    elif fault == "fft":
        f = float(fft_term(xs))
        ends = [(lo + f, hi - f) if lo + f <= hi - f else ((lo + hi) / 2,) * 2 for lo, hi in ends]
    elif fault == "wide":
        ends = [((lo + hi) / 2 - 5 * (hi - lo), (lo + hi) / 2 + 5 * (hi - lo)) for lo, hi in ends]
    else:
        ends = ends[:m][::-1] + ends[m:][::-1]
    re, im = ends[:m], ends[m:]
    out = [lo for lo, _ in re] + [hi for _, hi in re] + [lo for lo, _ in im] + [hi for _, hi in im]
    return [0] + [bits(x) for x in out]


failures: list[str] = []
TIGHT = [0]


def require(ok: bool, what: str):
    if not ok:
        failures.append(what)


def check_result(name, case, words, functions) -> dict | None:
    """The clauses of BridgeSpec for one result; functions lists the input functions whose
    samples the input holds, each with its M2 bound, for the containment clause."""
    xs, L, K, M2, eta = case
    status, rest, iv = parse(words, K)
    require(status in (0, 1, 3), f"{name}: status {status}")
    require((status == 3) == (not valid(*case)), f"{name}: status {status}, valid {valid(*case)}")
    if status != 0:
        require(rest == [], f"{name}: status {status} with {len(rest)} words")
    if moderate(*case):
        require(status == 0, f"{name}: status {status} on input that meets ModerateBridge")
    if status != 0:
        return None
    require(iv is not None, f"{name}: {len(rest)} words for 2K + 1 = {2 * K + 1} entries")
    if iv is None:
        return None
    r = radius(xs, L, M2, eta)
    for k, e in iv.items():
        require(all(math.isfinite(x) for x in e) and e[0] <= e[1] and e[2] <= e[3],
                f"{name}: entry {k} {e}")
        for lo, hi in ((e[0], e[1]), (e[2], e[3])):
            mid = abs(Fraction(lo) + Fraction(hi)) / 2
            require(Fraction(hi) - Fraction(lo) <= 2 * r * (1 + Fraction(1, 2 ** 30))
                    + mid / 2 ** 40 + Fraction(1, 2 ** 1000),
                    f"{name}: mode {k} width {hi - lo:.3e} above 2r = {float(2 * r):.3e}")
    for fname, fn in functions:
        if Fraction(M2) < fn.m2() or Fraction(L) != fn.L:
            continue
        for k, e in iv.items():
            require(box_contains(e, fn.exact(k)),
                    f"{name}: mode {k} {e} misses zhat_k of {fname}, {[float(b) for b in fn.exact(k)]}")
    return iv


def check_radius(name, case, iv):
    """lo <= X_k/N - (alias + eta) and hi >= X_k/N + (alias + eta), the radius that the README
    states, and for input that meets ModerateBridge every end within tightSlack of the part of
    X_k/N, the clause TightBridge."""
    xs, L, K, M2, eta = case
    a = alias_term(L, M2, len(xs) // 2) + Fraction(eta)
    slack = tight_slack(xs, L, M2, eta)
    for k, e in iv.items():
        d = dft(xs, k)
        require(Fraction(e[0]) <= d[1] - a and Fraction(e[1]) >= d[0] + a
                and Fraction(e[2]) <= d[3] - a and Fraction(e[3]) >= d[2] + a,
                f"{name}: mode {k} {e} does not cover X_k/N widened by {float(a):.3e}")
        if moderate(*case):
            TIGHT[0] += 1
            for end, lo_d, hi_d in ((e[0], d[0], d[1]), (e[1], d[0], d[1]),
                                    (e[2], d[2], d[3]), (e[3], d[2], d[3])):
                require(max(abs(Fraction(end) - lo_d), abs(Fraction(end) - hi_d)) <= slack,
                        f"{name}: mode {k} end {end} not within tightSlack of X_k/N")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("bridge")
    parser.add_argument("coeff")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host_path, bridge_mod, coeff_mod, fault = args.host, args.bridge, args.coeff, args.fault
    rng = random.Random(15)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bridge = Host(host_path, bridge_mod, work, args.jobs)
        direct = Host(host_path, coeff_mod, work, args.jobs)
        cases = []  # (name, case, functions, check radius)

        # Known functions.
        cos1 = Tones({1: (Fraction(1, 2), Fraction(0)), -1: (Fraction(1, 2), Fraction(0))}, Fraction(1))
        for n in (4, 8, 16, 64, 256):
            xs, eta = sampled(cos1, n)
            cases.append((f"cos 2 pi s, N={n}", (xs, 1.0, min(8, n // 2), 40.0, eta),
                          [("cos 2 pi s", cos1)], n <= 256))
        rec = Recip()
        for n in (8, 32, 128):
            xs, eta = sampled(rec, n)
            cases.append((f"1/(2 + cos 2 pi s), N={n}", (xs, 1.0, min(6, n // 2), 120.0, eta),
                          [("1/(2 + cos)", rec)], True))
        # Aliased pairs: c e^(2 pi i k s/L) and c e^(2 pi i (k + N) s/L) share their samples.
        for n, k, L in ((8, 1, 1.0), (16, -3, 2.5), (32, 5, 6.0)):
            FL = Fraction(L)
            c = (Fraction(1, 2), Fraction(-1, 4))
            low, high = Tones({k: c}, FL), Tones({k + n: c}, FL)
            xs, eta = sampled(low, n)
            M2 = up(high.m2())
            cases.append((f"alias {k} and {k + n}, N={n}, L={L}", (xs, L, n // 2, M2, eta),
                          [(f"mode {k}", low), (f"mode {k + n}", high)], True))
        # z = p + i q with p = s^2 (1 - s)^2 and q = p (1 - 2s): exact samples, distinct modes k
        # and -k, and a small radius.
        poly = Poly([0, 0, 1, -2, 1], [0, 0, 1, -4, 5, -2])
        for n in (16, 64, 256):
            xs, eta = sampled(poly, n)
            cases.append((f"p + iq, N={n}", (xs, 1.0, 4, float(poly.m2()), eta),
                          [("p + iq", poly)], True))
        # The aliasing pair of the introduction of Hsiang, George, and Anandkumar,
        # arXiv:2611.09038v1, Section 1: equal samples at j/8.
        for n in (8, 64, 1024):
            a, ar = aliasing_pair(False), aliasing_pair(True)
            xs, eta = sampled(ar, n)
            M2 = up(ar.m2())
            fns = [("a + r", ar)] + ([("a", a)] if n == 8 else [])
            cases.append((f"aliasing pair a + r, N={n}", (xs, 1.0, 8 if n > 8 else 4, M2, eta),
                          fns, n <= 64))
        # Random trigonometric polynomials with frequencies up to 3N/2.
        for t in range(40):
            n = rng.choice((4, 8, 16, 32, 64))
            L = rng.choice((1.0, 2.5, 6.0, 0.125))
            FL = Fraction(L)
            terms = {}
            for _ in range(rng.randint(1, 4)):
                f = rng.randint(-3 * n // 2, 3 * n // 2)
                terms[f] = (Fraction(rng.randint(-64, 64), 32), Fraction(rng.randint(-64, 64), 32))
            fn = Tones(terms, FL)
            xs, eta = sampled(fn, n)
            K = rng.randint(0, n // 2)
            M2 = up(fn.m2() * Fraction(rng.choice((1, 1, 2, 10))))
            cases.append((f"random {t}, N={n}, L={L}, frequencies {sorted(terms)}",
                          (xs, L, K, M2, eta), [("the polynomial", fn)], True))
        # Statuses and thresholds.
        big = 2.0 ** 100
        heavy = [2.0 ** 496] * 16
        status_cases = [
            ("L = M2 = eta = 2^100", (sampled(cos1, 8)[0], big, 2, big, big)),
            ("mass 2^500", (heavy, 1.0, 2, 1.0, 0.0)),
            ("mass 2^500 + 2^449", (heavy[:-1] + [2.0 ** 496 + 2.0 ** 449], 1.0, 2, 1.0, 0.0)),
            ("L = 2^101", (sampled(cos1, 8)[0], 2.0 ** 101, 2, 40.0, 0.0)),
            ("L = M2 = 1e300", (sampled(cos1, 8)[0], 1e300, 2, 1e300, 0.0)),
            ("mass 2e301", ([1e301, 0.0, 1e301, 0.0], 1.0, 1, 0.0, 0.0)),
            ("largest float", ([MAXF, 0.0, 0.0, 0.0], 1.0, 1, 0.0, 0.0)),
            ("N = 1, K = 0", ([3.0, -1.0], 1.0, 0, 0.0, 0.0)),
            ("K = N/2", (sampled(cos1, 16)[0], 1.0, 8, 40.0, 1e-15)),
            ("M2 = -0", (sampled(cos1, 4)[0], 1.0, 1, -0.0, 0.0)),
            ("empty", ([], 1.0, 0, 1.0, 0.0)),
            ("length 6", ([1.0, 0.0] * 3, 1.0, 1, 1.0, 0.0)),
            ("odd length", ([1.0, 0.0, 2.0], 1.0, 0, 1.0, 0.0)),
            ("NaN sample", ([1.0, 0.0, NAN, 0.0], 1.0, 1, 1.0, 0.0)),
            ("infinite sample", ([1.0, 0.0, -INF, 0.0], 1.0, 1, 1.0, 0.0)),
            ("L = 0", (sampled(cos1, 4)[0], 0.0, 1, 1.0, 0.0)),
            ("L = -1", (sampled(cos1, 4)[0], -1.0, 1, 1.0, 0.0)),
            ("L NaN", (sampled(cos1, 4)[0], NAN, 1, 1.0, 0.0)),
            ("L inf", (sampled(cos1, 4)[0], INF, 1, 1.0, 0.0)),
            ("M2 = -1", (sampled(cos1, 4)[0], 1.0, 1, -1.0, 0.0)),
            ("M2 NaN", (sampled(cos1, 4)[0], 1.0, 1, NAN, 0.0)),
            ("eta < 0", (sampled(cos1, 4)[0], 1.0, 1, 1.0, -1e-300)),
            ("eta inf", (sampled(cos1, 4)[0], 1.0, 1, 1.0, INF)),
            ("2K > N", (sampled(cos1, 4)[0], 1.0, 3, 1.0, 0.0)),
            ("K = 2^64 - 1", (sampled(cos1, 4)[0], 1.0, 2 ** 64 - 1, 1.0, 0.0)),
            ("K = 2^63", (sampled(cos1, 4)[0], 1.0, 2 ** 63, 1.0, 0.0))]
        calls = [bridge.add(bridge.bridge(*case)) for _, case, _, _ in cases]
        scalls = [bridge.add(bridge.bridge(*case)) for _, case in status_cases]
        start = time.perf_counter()
        out = bridge.run()
        print(f"{len(calls) + len(scalls)} calls in {time.perf_counter() - start:.1f} s")

        contained = radius_checked = 0
        for (name, case, fns, rad), i in zip(cases, calls):
            words = corrupt(fault, case, out[i])
            iv = check_result(name, case, words, fns)
            if iv is not None:
                contained += len(iv) * sum(1 for _, f in fns if Fraction(case[3]) >= f.m2())
                if rad:
                    check_radius(name, case, iv)
                    radius_checked += len(iv)
        statuses: dict[int, int] = {}
        for (name, case), i in zip(status_cases, scalls):
            words = corrupt(fault, case, out[i])
            check_result(name, case, words, [])
            statuses[words[0]] = statuses.get(words[0], 0) + 1
            print(f"  {name}: status {words[0]}, valid {valid(*case)}, ModerateBridge {moderate(*case)}")
        print(f"statuses of the status inputs: {dict(sorted(statuses.items()))}")
        print(f"containment: {contained} entries of {len(cases)} inputs contain the exact "
              f"coefficients of their functions; radius: {radius_checked} entries cover X_k/N "
              f"widened by L^2 M2/(3N^2) + eta, {TIGHT[0]} of them on input that meets "
              "ModerateBridge with every end within tightSlack of X_k/N; every accepted entry "
              "is at most 2r wide")

        # The aliasing pair on 8 nodes.
        for (name, case, fns, rad), i in zip(cases, calls):
            if name.startswith("aliasing pair"):
                _, _, iv = parse(corrupt(fault, case, out[i]), case[2])
                if iv:
                    r0 = iv[0]
                    print(f"  {name}: zhat_0 in [{r0[0]:.6g}, {r0[1]:.6g}], contains 0: "
                          f"{r0[0] <= 0 <= r0[1]}, contains 1/10: {r0[0] <= 0.1 <= r0[1]}")

        # The comparison with the direct enclosures of libfouriercoeff.
        print("widths against fourierCoeffs of libfouriercoeff, the larger of the two parts, K = 8:")
        print("  function            N   bridge k=0   k=1      k=8    direct k=0   k=1      k=8")
        comp = []
        functions = [("1/(2 + cos 2 pi s)", rec, 120.0), ("cos 16 pi s", Tones(
            {8: (Fraction(1, 2), Fraction(0)), -8: (Fraction(1, 2), Fraction(0))}, Fraction(1)),
            up(Tones({8: (Fraction(1, 2), Fraction(0)), -8: (Fraction(1, 2), Fraction(0))},
                     Fraction(1)).m2()))]
        for fname, fn, M2 in functions:
            for n in (16, 64, 256, 1024, 4096):
                xs, eta = sampled(fn, n)
                mesh = [i / n if i < n else 1.0 for i in range(n + 1)]
                zlo, zhi = fn.cells(mesh)
                comp.append((fname, fn, n, (xs, 1.0, 8, M2, eta), bridge.add(bridge.bridge(xs, 1.0, 8, M2, eta)),
                             direct.add(direct.direct(mesh, zlo, zhi, 1.0, 8)), (mesh, zlo, zhi)))
        bout = bridge.run()
        dout = direct.run()
        rows = []
        for fname, fn, n, case, bi, di, inputs in comp:
            words = corrupt(fault, case, bout[bi])
            biv = check_result(f"{fname}, N={n}", case, words, [(fname, fn)])
            ds, _, div = parse(dout[di], 8)
            require(ds == 0 and div is not None, f"{fname}, N={n}: fourierCoeffs status {ds}")
            if biv is None or div is None:
                continue
            for k in range(-8, 9):
                require(box_contains(div[k], fn.exact(k)), f"{fname}, N={n}: direct mode {k} misses")
                b, d = biv[k], div[k]
                require(max(b[0], d[0]) <= min(b[1], d[1]) and max(b[2], d[2]) <= min(b[3], d[3]),
                        f"{fname}, N={n}: the two enclosures of mode {k} are disjoint")
            wb = [max(biv[k][1] - biv[k][0], biv[k][3] - biv[k][2]) for k in (0, 1, 8)]
            wd = [max(div[k][1] - div[k][0], div[k][3] - div[k][2]) for k in (0, 1, 8)]
            print(f"  {fname:18s} {n:5d}  " + " ".join(f"{w:.2e}" for w in wb) + "   "
                  + " ".join(f"{w:.2e}" for w in wd))
            rows.append((fname, n, case, inputs))
        print("time of a call, process start included, median of three, K = 8:")
        for fname, n, case, (mesh, zlo, zhi) in rows:
            if fname.startswith("1/") and n in (256, 4096):
                tb = sorted(bridge.time(bridge.bridge(*case)) for _ in range(3))[1]
                td = sorted(direct.time(direct.direct(mesh, zlo, zhi, 1.0, 8)) for _ in range(3))[1]
                print(f"  N={n:5d}: bridge {tb:.3f} s, direct {td:.3f} s")
        xs, eta = sampled(rec, 4096)
        for K in (8, 64, 512, 2048):
            tb = sorted(bridge.time(bridge.bridge(xs, 1.0, K, 120.0, eta)) for _ in range(3))[1]
            print(f"  bridge, N=4096, K={K:4d} ({2 * K + 1:4d} modes): {tb:.3f} s")
        mesh = [i / 4096 if i < 4096 else 1.0 for i in range(4097)]
        zlo, zhi = rec.cells(mesh)
        for K in (8, 64):
            td = sorted(direct.time(direct.direct(mesh, zlo, zhi, 1.0, K)) for _ in range(3))[1]
            print(f"  direct, N=4096, K={K:4d} ({2 * K + 1:4d} modes): {td:.3f} s")

    if fault:
        kinds = {"misses zhat": 0, "does not cover": 0, "tightSlack": 0, "width": 0, "status": 0,
                 "other": 0}
        for message in failures:
            kind = next((k for k in kinds if k in message), "other")
            kinds[kind] += 1
        print(f"seeded fault {fault}: {len(failures)} failures: {kinds}")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
