# /// script
# requires-python = ">=3.12"
# ///
"""The panel integrator of the module libintegration against exact rational arithmetic.

Calls the exports integratePanels and integratePolynomial of build/verified/libintegration.wasm
in the Wasmtime host on a deterministic corpus and compares each result with the exact values that
Python's fractions compute from the binary64 inputs.  For integratePanels these are the validity
of the mesh and the cells' intervals, the exact ends panelLow = sum_i h_i flo[i] and
panelHigh = sum_i h_i fhi[i] for the widths h_i of the cells, the magnitudes S = sum_i h_i m_i and
Z = sum_i m_i with m_i = max(|flo[i]|, |fhi[i]|), and, where the case names an integrand whose
values lie in the cells' intervals, its exact integral.  For integratePolynomial they are the
validity, the exact integral of the polynomial, and the bound T = polyBound of the master theorem.
The script requires every clause of integratePanels_master and integratePolynomial_master that
these values determine: the statuses (3 exactly for invalid input), the bracket of
[panelLow, panelHigh] and the inclusion of the integral in each accepted result, the distance
bounds, status 1 only beyond the stated thresholds, and acceptance below them.

For integrateMidpoint they are the validity of the sample points and Lipschitz constants and the
remainder Rm = sum_i lip[i] ((t_i - x_i)^2 + (x_{i+1} - t_i)^2) / 2, and the script requires the
clauses of integrateMidpoint_master: the statuses, the bracket of [panelLow - Rm, panelHigh + Rm]
and the distance of the ends from it,
the inclusion of the integral of x^2 with the sampled values and the Lipschitz constants
2 max(|x_i|, |x_{i+1}|), and acceptance within the stated bounds.

It also reports how the enclosure of the integral of x^2 over [0, 1] narrows as the mesh is
refined: with the cells' intervals [x_i^2, x_{i+1}^2] rounded outward, with the intervals that
integratePolynomial computes by the polynomial library's interval Horner rule, and with the
midpoint rule at computed midpoints; and the time of a call on 10^5 and 10^6 cells.
Usage: uv run tests/integration/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with
--jobs N and four without.  Fails on any violated status, inclusion, acceptance, or distance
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


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


class Host:
    """Calls collected and run with the host's call mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []

    def command(self, export, args, mode="call"):
        return [self.host, mode, self.module, export, IV] + args

    def add(self, export, args) -> int:
        self.calls.append(self.command(export, args))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


# Exact values.

def valid_nodes(xs, a, b) -> bool:
    return (len(xs) > 0 and math.isfinite(a) and math.isfinite(b)
            and all(math.isfinite(x) for x in xs) and xs[0] == a and xs[-1] == b
            and all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1)))


def valid_mesh(xs, flo, fhi, a, b) -> bool:
    n = len(flo)
    return (len(xs) == n + 1 and len(fhi) == n and valid_nodes(xs, a, b)
            and all(math.isfinite(x) for x in flo + fhi)
            and all(l <= h for l, h in zip(flo, fhi)))


def panel_values(xs, flo, fhi):
    """panelLow, panelHigh, panelMag, and valueMag."""
    low = high = mag = z = Fraction(0)
    for i in range(len(flo)):
        h = Fraction(xs[i + 1]) - Fraction(xs[i])
        l, u = Fraction(flo[i]), Fraction(fhi[i])
        m = max(abs(l), abs(u))
        low, high, mag, z = low + h * l, high + h * u, mag + h * m, z + m
    return low, high, mag, z


def check_panels(label, case, res, failures):
    xs, flo, fhi, a, b, integral = case
    status, lo_bits, hi_bits = res
    valid = valid_mesh(xs, flo, fhi, a, b)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        return
    if not valid:
        return
    low, high, S, Z = panel_values(xs, flo, fhi)
    n = len(flo)
    BA = Fraction(b) - Fraction(a)
    accept = BA <= 2**899 and S + Z / 2**1073 <= Fraction(2) ** 897
    if status == 0:
        lo, hi = unbits(lo_bits), unbits(hi_bits)
        if not (math.isfinite(lo) and math.isfinite(hi) and lo <= hi):
            failures.append(f"{label}: accepted with ends {lo!r}, {hi!r}")
            return
        L, U = Fraction(lo), Fraction(hi)
        if not (L <= low and high <= U):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses [{float(low)!r}, {float(high)!r}]")
        D = (n + 2) * (S / 2**48 + Fraction(1, 2**1071)) + Z / 2**1073
        if abs(L - low) > D or abs(U - high) > D:
            failures.append(f"{label}: distance {float(max(abs(L - low), abs(U - high))):.3g} "
                            f"over the bound {float(D):.3g}")
        if integral is not None and not (L <= integral <= U):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral {float(integral)!r}")
    if status == 1 and accept:
        failures.append(f"{label}: status 1 below the acceptance thresholds")
    if accept and status != 0:
        failures.append(f"{label}: status {status} below the acceptance thresholds")


def valid_midpoint(xs, ts, flo, fhi, lip, a, b) -> bool:
    n = len(flo)
    return (valid_mesh(xs, flo, fhi, a, b) and len(ts) == n and len(lip) == n
            and all(math.isfinite(t) and xs[i] <= t <= xs[i + 1] for i, t in enumerate(ts))
            and all(math.isfinite(m) and m >= 0 for m in lip))


def check_midpoint(label, case, res, failures):
    xs, ts, flo, fhi, lip, a, b, integral = case
    status, lo_bits, hi_bits = res
    valid = valid_midpoint(xs, ts, flo, fhi, lip, a, b)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        return
    if not valid:
        return
    low, high, S, Z = panel_values(xs, flo, fhi)
    Rm = sum((Fraction(m) * ((Fraction(t) - Fraction(xs[i])) ** 2 +
                             (Fraction(xs[i + 1]) - Fraction(t)) ** 2) / 2
              for i, (t, m) in enumerate(zip(ts, lip))), Fraction(0))
    bounds = (abs(Fraction(a)) <= 2**100 and abs(Fraction(b)) <= 2**100
              and all(Fraction(m) <= 2**100 for m in lip) and S + Z / 2**1073 <= Fraction(2) ** 896)
    if status == 0:
        lo, hi = unbits(lo_bits), unbits(hi_bits)
        if not (math.isfinite(lo) and math.isfinite(hi) and lo <= hi):
            failures.append(f"{label}: accepted with ends {lo!r}, {hi!r}")
            return
        if not (Fraction(lo) <= low - Rm and high + Rm <= Fraction(hi)):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses [{float(low - Rm)!r}, {float(high + Rm)!r}]")
        n = len(flo)
        if (abs(Fraction(a)) <= 2**100 and abs(Fraction(b)) <= 2**100
                and all(Fraction(m) <= 2**100 for m in lip)):
            Dm = ((n + 2) * ((S + 2 * Rm) / 2**48 + Fraction(1, 2**1071)) + Z / 2**1073
                  + Rm / 2**20 + Fraction(n, 2**850))
            d = max(abs(Fraction(lo) - (low - Rm)), abs(Fraction(hi) - (high + Rm)))
            if d > Dm:
                failures.append(f"{label}: distance {float(d):.3g} over the bound {float(Dm):.3g}")
        if integral is not None and not (Fraction(lo) <= integral <= Fraction(hi)):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral {float(integral)!r}")
    if status == 1 and bounds:
        failures.append(f"{label}: status 1 within the acceptance bounds")
    if bounds and status != 0:
        failures.append(f"{label}: status {status} within the acceptance bounds")


def square_mid(xs):
    """The midpoint rule's input for x^2: computed midpoints, outward intervals of their squares,
    and the Lipschitz constants 2 max(|x_i|, |x_{i+1}|) rounded up."""
    ts, flo, fhi, lip = [], [], [], []
    for x, y in zip(xs, xs[1:]):
        t = (x + y) / 2
        T = Fraction(t)
        ts.append(t)
        flo.append(down(T * T))
        fhi.append(up(T * T))
        lip.append(up(2 * max(abs(Fraction(x)), abs(Fraction(y)))))
    return ts, flo, fhi, lip


def midpoint_corpus():
    """(label, (xs, ts, flo, fhi, lip, a, b, integral or None)) for integrateMidpoint."""
    cases = []
    for a, b, n in ((0.0, 1.0, 4), (-1.0, 2.0, 9), (0.0, 0.1, 10), (-3.0, -1.0, 7)):
        u = uniform(a, b, n)
        ts, flo, fhi, lip = square_mid(u)
        cases.append((f"x^2 on [{a}, {b}], {n} cells", (u, ts, flo, fhi, lip, a, b,
                                                         (Fraction(b) ** 3 - Fraction(a) ** 3) / 3)))
    u = [0.0, 0.25, 1.0]
    cases.append(("x^2 sampled at the cells' left ends", (u, [0.0, 0.25], [0.0, 0.0625],
                                                           [0.0, 0.0625], [0.5, 2.0], 0.0, 1.0,
                                                           Fraction(1, 3))))
    cases += [
        ("cell of length 0 with a wide interval", ([0.0, 0.5, 0.5, 1.0], [0.25, 0.5, 0.75],
                                                   [1.0, -1e300, 1.0], [1.0, 1e300, 1.0],
                                                   [0.0, 0.0, 0.0], 0.0, 1.0, Fraction(1))),
        ("one point", ([0.0], [], [], [], [], 0.0, 0.0, Fraction(0))),
        ("Lipschitz constant at the largest float", ([0.0, 1.0], [0.5], [1.0], [1.0], [MAXF], 0.0,
                                                     1.0, None)),
        ("Lipschitz constant 2^100", ([0.0, 1.0], [0.5], [1.0], [1.0], [2.0**100], 0.0, 1.0, None)),
        ("endpoints at 2^100", ([-2.0**100, 2.0**100], [0.0], [1.0], [1.0], [1.0], -2.0**100,
                                2.0**100, None)),
        ("sample point outside the cell", ([0.0, 1.0], [1.5], [1.0], [1.0], [1.0], 0.0, 1.0, None)),
        ("negative Lipschitz constant", ([0.0, 1.0], [0.5], [1.0], [1.0], [-1.0], 0.0, 1.0, None)),
        ("NaN Lipschitz constant", ([0.0, 1.0], [0.5], [1.0], [1.0], [NAN], 0.0, 1.0, None)),
        ("-0 Lipschitz constant", ([0.0, 1.0], [0.5], [1.0], [1.0], [-0.0], 0.0, 1.0, Fraction(1))),
        ("too many sample points", ([0.0, 1.0], [0.5, 0.5], [1.0], [1.0], [1.0], 0.0, 1.0, None)),
        ("no Lipschitz constants", ([0.0, 1.0], [0.5], [1.0], [1.0], [], 0.0, 1.0, None)),
    ]
    return cases


def poly_integral(c, a, b) -> Fraction:
    A, B = Fraction(a), Fraction(b)
    return sum((Fraction(ck) * (B ** (k + 1) - A ** (k + 1)) / (k + 1) for k, ck in enumerate(c)),
               Fraction(0))


def poly_bound(c, a, b) -> Fraction:
    deg = max(len(c) - 1, 0)
    w = max(Fraction(1), abs(Fraction(a)), abs(Fraction(b)))
    raised = sum(((abs(Fraction(ck)) + Fraction(1, 2**1072)) * w ** k for k, ck in enumerate(c)),
                 Fraction(0))
    return (1 + Fraction(1, 2**51)) ** (2 * deg) * raised


def check_poly(label, case, res, failures):
    c, xs, a, b = case
    status, lo_bits, hi_bits = res
    valid = valid_nodes(xs, a, b) and all(math.isfinite(x) for x in c)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        return
    if not valid:
        return
    I = poly_integral(c, a, b)
    T = poly_bound(c, a, b)
    BA = Fraction(b) - Fraction(a)
    n = len(xs) - 1
    accept = T <= 2**899 and BA <= 2**899 and (BA + Fraction(n, 2**1073)) * T <= Fraction(2) ** 897
    if status == 0:
        lo, hi = unbits(lo_bits), unbits(hi_bits)
        if not (math.isfinite(lo) and math.isfinite(hi) and Fraction(lo) <= I <= Fraction(hi)):
            failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral {float(I)!r}")
        if T <= 2**899:
            E = 2 * BA * T + (n + 2) * (BA * T / 2**48 + Fraction(1, 2**1071)) + n * T / 2**1073
            if abs(Fraction(lo) - I) > E or abs(Fraction(hi) - I) > E:
                failures.append(f"{label}: distance over the bound {float(E):.3g}")
    if status == 1 and accept:
        failures.append(f"{label}: status 1 below the acceptance thresholds")
    if accept and status != 0:
        failures.append(f"{label}: status {status} below the acceptance thresholds")


# Corpora.

def uniform(a: float, b: float, n: int) -> list[float]:
    return [b if i == n else a + (b - a) * i / n for i in range(n + 1)]


def square_cells(xs):
    """Outward intervals of x^2 on the cells of a mesh: the exact range rounded outward."""
    flo, fhi = [], []
    for x, y in zip(xs, xs[1:]):
        X, Y = Fraction(x), Fraction(y)
        lo = Fraction(0) if X <= 0 <= Y else min(X * X, Y * Y)
        hi = max(X * X, Y * Y)
        flo.append(down(lo))
        fhi.append(up(hi))
    return flo, fhi


def random_float(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def panel_corpus(rng):
    """(label, (xs, flo, fhi, a, b, integral or None)) for integratePanels."""
    cases = []

    def add(label, xs, flo, fhi, a, b, integral=None):
        cases.append((label, (xs, flo, fhi, a, b, integral)))

    add("one point", [0.0], [], [], 0.0, 0.0, Fraction(0))
    add("constant 1 on [0, 1]", [0.0, 0.5, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0, Fraction(1))
    u = uniform(0.0, 1.0, 4)
    add("x on [0, 1], 4 cells", u, u[:-1], u[1:], 0.0, 1.0, Fraction(1, 2))
    add("x on [-2, -1]", [-2.0, -1.5, -1.0], [-2.0, -1.5], [-1.5, -1.0], -2.0, -1.0,
        Fraction(-3, 2))
    add("cell of length 0 with a wide interval", [0.0, 0.5, 0.5, 1.0], [0.0, -1e300, 0.5],
        [0.5, 1e300, 1.0], 0.0, 1.0, Fraction(1, 2))
    u = uniform(0.0, 0.1, 10)
    add("constant 3 on [0, 0.1], widths not representable", u, [3.0] * 10, [3.0] * 10, 0.0, 0.1,
        3 * Fraction(0.1))
    for n in (1, 3, 16):
        u = uniform(-1.0, 1.0, n)
        flo, fhi = square_cells(u)
        add(f"x^2 on [-1, 1], {n} cells", u, flo, fhi, -1.0, 1.0, Fraction(2, 3))
    add("width overflows", [-MAXF, MAXF], [1.0], [1.0], -MAXF, MAXF)
    add("sum overflows", [0.0, 1.0], [MAXF], [MAXF], 0.0, 1.0)
    add("magnitude at 2^897", [0.0, 1.0], [2.0**896], [2.0**896], 0.0, 1.0)
    add("empty mesh", [], [], [], 0.0, 0.0)
    add("last point is not b", [0.0, 1.0], [1.0], [1.0], 0.0, 2.0)
    add("first point is not a", [0.0, 1.0], [1.0], [1.0], -1.0, 1.0)
    add("points out of order", [0.0, 2.0, 1.0, 3.0], [1.0] * 3, [1.0] * 3, 0.0, 3.0)
    add("NaN point", [0.0, NAN, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0)
    add("infinite end", [0.0, INF], [1.0], [1.0], 0.0, INF)
    add("reversed interval", [0.0, 1.0], [2.0], [1.0], 0.0, 1.0)
    add("NaN interval end", [0.0, 1.0], [NAN], [1.0], 0.0, 1.0)
    add("too many intervals", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0)
    add("fhi shorter than flo", [0.0, 1.0], [1.0], [], 0.0, 1.0)
    add("-0 as a", [0.0, 1.0], [1.0], [1.0], -0.0, 1.0, Fraction(1))
    for n in (1, 5, 50, 500):
        for k in range(6):
            pts = sorted(random_float(rng, -10, 10) for _ in range(n + 1))
            if k % 3 == 0 and n > 1:
                pts[n // 2] = pts[n // 2 + 1]
            c = [random_float(rng, -20, 20) for _ in range(n)]
            r = [abs(random_float(rng, -40, 0)) * abs(x) for x in c]
            add(f"random n={n}", pts, [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)],
                pts[0], pts[-1])
    for k in range(6):
        pts = sorted(random_float(rng, 440, 448) for _ in range(3))
        c = [random_float(rng, 440, 450) for _ in range(2)]
        add("magnitudes near 2^897", pts, c, c, pts[0], pts[-1])
    return cases


def poly_corpus():
    """(label, (c, xs, a, b)) for integratePolynomial."""
    return [
        ("1 on [0, 1]", ([1.0], [0.0, 1.0], 0.0, 1.0)),
        ("x on [-1, 2]", ([0.0, 1.0], uniform(-1.0, 2.0, 3), -1.0, 2.0)),
        ("1 - 2x + 3x^2 on [0, 1]", ([1.0, -2.0, 3.0], uniform(0.0, 1.0, 8), 0.0, 1.0)),
        ("1/2 - x^2 + 4x^3 on [-1, 1]", ([0.5, 0.0, -1.0, 4.0], uniform(-1.0, 1.0, 64), -1.0, 1.0)),
        ("0.1 + 0.3 x^5 on [0, 0.7]", ([0.1, 0.0, 0.0, 0.0, 0.0, 0.3], uniform(0.0, 0.7, 32), 0.0, 0.7)),
        ("zero polynomial", ([], [0.0, 1.0], 0.0, 1.0)),
        ("cell of length 0", ([2.0, 1.0], [0.0, 0.25, 0.25, 1.0], 0.0, 1.0)),
        ("one point", ([5.0, 1.0], [3.0], 3.0, 3.0)),
        ("constant at the largest float", ([MAXF], [0.0, 2.0], 0.0, 2.0)),
        ("x^2 times the largest float", ([0.0, 0.0, MAXF], [0.0, 2.0], 0.0, 2.0)),
        ("NaN coefficient", ([1.0, NAN], [0.0, 1.0], 0.0, 1.0)),
        ("points out of order", ([1.0], [1.0, 0.0], 1.0, 0.0)),
        ("empty mesh", ([1.0], [], 0.0, 0.0)),
    ]


def timing(host: Host, rng: random.Random) -> list[str]:
    """Seconds of one call of integratePanels on 0, 10^5, and 10^6 cells read from files, the
    median of three runs."""
    lines = []
    with tempfile.TemporaryDirectory() as d:
        for n in (0, 100_000, 1_000_000):
            xs = uniform(0.0, 1.0, n) if n else [0.0]
            flo = [rng.uniform(-1, 1) for _ in range(n)]
            fhi = [x + 0.5 for x in flo]
            paths = []
            for name, values in (("xs", xs), ("flo", flo), ("fhi", fhi)):
                p = Path(d) / f"{name}.bin"
                p.write_bytes(struct.pack(f"<{len(values)}Q", *map(bits, values)))
                paths.append(f"file-u64:{p}")
            command = host.command("integratePanels", paths + [f64(0.0), f64(1.0 if n else 0.0)])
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
    panels = panel_corpus(rng)
    pkeys = [host.add("integratePanels", [arr(xs), arr(flo), arr(fhi), f64(a), f64(b)])
             for _, (xs, flo, fhi, a, b, _) in panels]
    polys = poly_corpus()
    qkeys = [host.add("integratePolynomial", [arr(c), arr(xs), f64(a), f64(b)])
             for _, (c, xs, a, b) in polys]
    mids = midpoint_corpus()
    mkeys = [host.add("integrateMidpoint", [arr(xs), arr(ts), arr(flo), arr(fhi), arr(lip),
                                            f64(a), f64(b)])
             for _, (xs, ts, flo, fhi, lip, a, b, _) in mids]
    refine = [1, 2, 4, 16, 64, 256, 1024, 4096]
    rkeys = []
    for n in refine:
        u = uniform(0.0, 1.0, n)
        flo, fhi = square_cells(u)
        ts, mlo, mhi, lip = square_mid(u)
        rkeys.append((host.add("integratePanels", [arr(u), arr(flo), arr(fhi), f64(0.0), f64(1.0)]),
                      host.add("integratePolynomial", [arr([0.0, 0.0, 1.0]), arr(u), f64(0.0),
                                                       f64(1.0)]),
                      host.add("integrateMidpoint", [arr(u), arr(ts), arr(mlo), arr(mhi), arr(lip),
                                                     f64(0.0), f64(1.0)]),
                      (u, flo, fhi, ts, mlo, mhi, lip)))
    stats = subprocess.run(host.command("integratePanels",
                                        [arr([0.0, 0.5, 1.0]), arr([1.0, 1.0]), arr([1.0, 1.0]),
                                         f64(0.0), f64(1.0)], "call-stats"),
                           capture_output=True, text=True, check=True).stdout.split("\n")
    results = host.run()

    counts = {0: 0, 1: 0, 3: 0}
    for (label, case), key in zip(panels, pkeys):
        counts[results[key][0]] = counts.get(results[key][0], 0) + 1
        check_panels(f"integratePanels {label}", case, results[key], failures)
    print(f"integratePanels: {len(panels)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"3 in {counts[3]}")
    counts = {0: 0, 1: 0, 3: 0}
    for (label, case), key in zip(polys, qkeys):
        counts[results[key][0]] = counts.get(results[key][0], 0) + 1
        check_poly(f"integratePolynomial {label}", case, results[key], failures)
    print(f"integratePolynomial: {len(polys)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"3 in {counts[3]}")
    counts = {0: 0, 1: 0, 3: 0}
    for (label, case), key in zip(mids, mkeys):
        counts[results[key][0]] = counts.get(results[key][0], 0) + 1
        check_midpoint(f"integrateMidpoint {label}", case, results[key], failures)
    print(f"integrateMidpoint: {len(mids)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
          f"3 in {counts[3]}")
    print(f"compiling the module: {host.compile_seconds:.3f} s; call-stats of integratePanels on "
          f"two cells: {' '.join(s for s in stats if s.startswith('stats'))}")

    print("the integral 1/3 of x^2 over [0, 1] on uniform meshes: the width of the result with the "
          "cells' exact ranges rounded outward, with hornerI's intervals, and with the midpoint rule")
    third = Fraction(1, 3)
    for n, (k1, k2, k3, (u, flo, fhi, ts, mlo, mhi, lip)) in zip(refine, rkeys):
        check_panels(f"refinement n={n}", (u, flo, fhi, 0.0, 1.0, third), results[k1], failures)
        check_poly(f"refinement n={n}", ([0.0, 0.0, 1.0], u, 0.0, 1.0), results[k2], failures)
        check_midpoint(f"refinement n={n}", (u, ts, mlo, mhi, lip, 0.0, 1.0, third), results[k3],
                       failures)
        w = [Fraction(unbits(results[k][2])) - Fraction(unbits(results[k][1])) for k in (k1, k2, k3)]
        print(f"  n = {n}: {float(w[0]):.6g}, {float(w[1]):.6g}, and {float(w[2]):.6g}; "
              f"n times each {float(n * w[0]):.4g}, {float(n * w[1]):.4g}, {float(n * w[2]):.4g}")

    print("time of one call of integratePanels in the host, process start and module load included:")
    for line in timing(host, rng):
        print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
