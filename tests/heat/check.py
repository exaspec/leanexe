# /// script
# requires-python = ">=3.12"
# ///
"""The heat checker's module against exact rational arithmetic.

Calls the export heatCheck of build/verified/heat.wasm in the Wasmtime host on known solutions,
perturbed candidates, a residual that vanishes at the grid points, a long horizon, random
polynomials, truncated series of a solution without a closed form, overflow, and invalid input.
The check evaluates the input check in Python's fractions from the binary64 inputs, and for status 0
and 2 it checks each claim of heatCheck_master that a computation can test: the residual bound
eps is at least the exact interval evaluation of the residual's exact coefficients over the exact
cells L k / nx, T k / nt in the program's two orders, the smaller of the two, since each
outward-rounded enclosure contains the exact evaluation in its order, and at least |residual| at
sample points; the bottom and side bounds likewise, in the program's orders; the bound B is at least
max(d0, db) + eps min(T, L^2 / (8 kappa)); status 0 exactly when B <= tol.  For a case with a known
polynomial solution u it checks |v - u| <= B at the sample points.  For the truncated series it
compares B with |v - u| at the sample points, with u summed in binary64 to 2000 terms, an
estimate and no enclosure.  Prints each case's bounds and the ratios of the bounds to the largest
sampled values.
Usage: uv run tests/heat/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with --jobs N
and four without.  Fails on any violated claim or unexpected status."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

LIMIT = 2**16


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Session:
    """Calls of heatCheck, run with the host's `call` mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def call(self, c: "Case") -> None:
        arr = lambda xs: "array-u64:" + ",".join(str(bits(x)) for x in xs)
        args = [f"f64:{bits(c.kappa)}", f"f64:{bits(c.L)}", f"f64:{bits(c.T)}",
                f"f64:{bits(c.tol)}"] + [f"i64:{w}" for w in (c.m, c.n, c.nx, c.nt)] + \
            [arr(c.v), arr(c.f), arr(c.g)]
        self.calls.append([self.host, "call", self.module, "heatCheck",
                           "list:i64,f64,f64,f64,f64"] + args)

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


class Case:
    def __init__(self, name, kappa, L, T, tol, m, n, nx, nt, v, f, g, u=None, series=None,
                 expect=None):
        self.name, self.kappa, self.L, self.T, self.tol = name, kappa, L, T, tol
        self.m, self.n, self.nx, self.nt = m, n, nx, nt
        self.v, self.f, self.g = v, f, g
        self.u = u              # coefficients of a known polynomial solution, m x n fractions
        self.series = series    # a function (x, t) -> float of a solution without closed form
        self.expect = expect    # an expected status, or None for 0 or 2


def finite(x: float) -> bool:
    return math.isfinite(x)


def valid(c: Case) -> bool:
    scalars = [c.kappa, c.L, c.T, c.tol]
    if not all(finite(x) for x in scalars):
        return False
    if not (c.kappa > 0 and c.L > 0 and c.T > 0):
        return False
    if not all(1 <= w <= LIMIT for w in (c.m, c.n, c.nx, c.nt)):
        return False
    size = c.m * c.n
    if not (len(c.v) == size and len(c.f) == size and len(c.g) == size):
        return False
    return all(finite(x) for x in c.v + c.f + c.g)


def coefficient(c: Case, a: list[float], i: int, j: int) -> Fraction:
    return Fraction(a[i * c.n + j]) if i < c.m and j < c.n else Fraction(0)


def residual_coefficients(c: Case) -> list[list[Fraction]]:
    k = Fraction(c.kappa)
    return [[(j + 1) * coefficient(c, c.v, i, j + 1) -
             k * (i + 2) * (i + 1) * coefficient(c, c.v, i + 2, j) - coefficient(c, c.f, i, j)
             for j in range(c.n)] for i in range(c.m)]


def gap_coefficients(c: Case) -> list[list[Fraction]]:
    return [[coefficient(c, c.v, i, j) - coefficient(c, c.g, i, j) for j in range(c.n)]
            for i in range(c.m)]


def peval(C: list[list[Fraction]], x: Fraction, t: Fraction) -> Fraction:
    total = Fraction(0)
    for row in reversed(C):
        r = Fraction(0)
        for a in reversed(row):
            r = r * t + a
        total = total * x + r
    return total


def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def horner(coefficients, X):
    """Horner's rule in exact interval arithmetic over intervals of coefficients, from the last."""
    acc = None
    for a in reversed(coefficients):
        acc = a if acc is None else (lambda p: (p[0] + a[0], p[1] + a[1]))(imul(X, acc))
    return acc


def box(C: list[list[Fraction]], X, T):
    """heatCheck's boxI in exact arithmetic: each row by Horner's rule in t, then in x."""
    return horner([horner([(a, a) for a in row], T) for row in C], X)


def box_columns(C: list[list[Fraction]], X, T):
    """heatCheck's boxC in exact arithmetic: each column by Horner's rule in x, then in t."""
    return horner([horner([(row[j], row[j]) for row in C], X) for j in range(len(C[0]))], T)


def mag(I) -> Fraction:
    return max(-I[0], I[1])


def cells(length: Fraction, count: int):
    return [(length * k / count, length * (k + 1) / count) for k in range(count)]


def samples(length: Fraction, count: int, per: int) -> list[Fraction]:
    return [length * k / (count * per) for k in range(count * per + 1)]


def check_case(c: Case, words: list[int]) -> tuple[bool, str]:
    status = words[0]
    eps, d0, db, B = (unbits(w) for w in words[1:5])
    if not valid(c):
        return status == 1, f"status {status}, expected 1"
    if c.expect is not None:
        return status == c.expect, f"status {status}, expected {c.expect}"
    if status not in (0, 2):
        return False, f"status {status} on valid input"
    if not all(finite(x) for x in (eps, d0, db, B)):
        return False, "nonfinite bound"
    E, D0, DB, BB = (Fraction(x) for x in (eps, d0, db, B))
    L, T, k = Fraction(c.L), Fraction(c.T), Fraction(c.kappa)
    R, D = residual_coefficients(c), gap_coefficients(c)
    xs, ts = cells(L, c.nx), cells(T, c.nt)
    zero, side = (Fraction(0), Fraction(0)), (L, L)
    exact_eps = max(min(mag(box(R, X, Tc)), mag(box_columns(R, X, Tc))) for X in xs for Tc in ts)
    exact_d0 = max(mag(box(D, X, zero)) for X in xs)
    exact_db = max(max(mag(box_columns(D, zero, Tc)), mag(box_columns(D, side, Tc))) for Tc in ts)
    per = max(1, 16 // max(c.nx, c.nt))
    px, pt = samples(L, c.nx, per), samples(T, c.nt, per)
    seps = max(abs(peval(R, x, t)) for x in px for t in pt)
    sd0 = max(abs(peval(D, x, 0)) for x in px)
    sdb = max(max(abs(peval(D, 0, t)), abs(peval(D, L, t))) for t in pt)
    problems = []
    if E < exact_eps or E < seps:
        problems.append("residual bound")
    if D0 < exact_d0 or D0 < sd0:
        problems.append("bottom bound")
    if DB < exact_db or DB < sdb:
        problems.append("side bound")
    if BB < max(D0, DB) + E * min(T, L * L / (8 * k)):
        problems.append("combination")
    if (status == 0) != (BB <= Fraction(c.tol)):
        problems.append("tolerance")
    note = f"eps {eps:.3e} ({float(E / seps) if seps else math.inf:.3g}x)  " \
        f"d0 {d0:.3e} ({float(D0 / sd0) if sd0 else math.inf:.3g}x)  " \
        f"db {db:.3e}  B {B:.3e}  status {status}"
    if c.u is not None:
        V = [[coefficient(c, c.v, i, j) for j in range(c.n)] for i in range(c.m)]
        err = max(abs(peval(V, x, t) - peval(c.u, x, t)) for x in px for t in pt)
        if BB < err:
            problems.append("solution error")
        note += f"  |v-u| {float(err):.3e} (B {float(BB / err) if err else math.inf:.3g}x)"
    if c.series is not None:
        V = [[coefficient(c, c.v, i, j) for j in range(c.n)] for i in range(c.m)]
        est = max(abs(float(peval(V, x, t)) - c.series(float(x), float(t)))
                  for x in px[::2] for t in pt[::2])
        if B < est * (1 - 1e-9):
            problems.append("solution error estimate")
        note += f"  |v-u| about {est:.3e} (B {B / est:.3g}x)"
    return not problems, ", ".join(problems) if problems else note


def fl(x) -> float:
    return float(x)


def square(tol, nx, nt) -> Case:
    v = [0.0, 2.0, 2.0**-8, 0.0, 1 - 2.0**-8, 0.0]
    g = [0.0, 2.0, 0.0, 0.0, 1.0, 0.0]
    u = [[Fraction(0), Fraction(2)], [Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    return Case(f"x^2+2t+x(1-x)/256 tol {tol} mesh {nx}x{nt}", 1.0, 1.0, 1.0, tol, 3, 2, nx, nt,
                v, [0.0] * 6, g, u=u)


def cubic(shift, tol, nx, nt) -> Case:
    g = [0.0, 0.0, 0.0, 3.0, 0.0, 0.0, 1.0, 0.0]
    v = [shift] + g[1:]
    u = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(3)], [Fraction(0), Fraction(0)],
         [Fraction(1), Fraction(0)]]
    return Case(f"x^3+6kxt shifted {shift} mesh {nx}x{nt}", 0.5, 2.0, 0.75, tol, 4, 2, nx, nt, v,
                [0.0] * 8, g, u=u)


def sourced(q, tol, nx, nt) -> Case:
    g = [0.0, 0.0, 1.0, 1.0, -1.0, -1.0]
    v = [0.0, q, 1.0, 1.0, -1.0, -1.0]
    f = [2.0, 2.0, 1.0, 0.0, -1.0, 0.0]
    u = [[Fraction(x) for x in g[2 * i:2 * i + 2]] for i in range(3)]
    return Case(f"x(1-x)(1+t) with source, plus {q} t, mesh {nx}x{nt}", 1.0, 1.0, 2.0, tol, 3, 2,
                nx, nt, v, f, g, u=u)


def hidden(nx) -> Case:
    v = [0.0, 0.0, 0.0, -1 / 384, 1 / 256, -1 / 640]
    return Case(f"residual zero at the nodes of 2 cells, mesh {nx}x2", 1.0, 1.0, 1.0, 1.0, 6, 1,
                nx, 2, v, [0.0] * 6, [0.0] * 6)


def long_horizon(tol) -> Case:
    c = 2.0**-12
    v = [0.0, 0.0, 0.0, c, 0.0, -c]
    u = [[Fraction(0)] * 2 for _ in range(3)]
    return Case(f"c t x(1-x), kappa 2^-10, T 64, tol {tol}", 2.0**-10, 1.0, 64.0, tol, 3, 2, 4, 8,
                v, [0.0] * 6, [0.0] * 6, u=u)


def series_solution(x: float, t: float) -> float:
    """Sum over odd modes of 8/(k pi)^3 exp(-(k pi)^2 t) sin(k pi x), the solution of u_t = u_xx
    with u = x(1 - x) at t = 0 and u = 0 at x = 0 and x = 1, in binary64."""
    return sum(8 / (k * math.pi)**3 * math.exp(-(k * math.pi)**2 * t) * math.sin(k * math.pi * x)
               for k in range(1, 4000, 2))


def truncated_series(modes: int, degree_x: int, degree_t: int, T: float, nx: int, nt: int,
                     tol: float) -> Case:
    """An untrusted candidate: the modes up to `modes` of the series, each factor replaced by its
    Taylor polynomial, sin(k pi x) about x = 1/2 and exp(-(k pi)^2 t) about t = T/2, expanded in
    monomials and rounded to binary64."""
    pi = Fraction(math.pi)
    half, mid = Fraction(1, 2), Fraction(T) / 2
    m, n = degree_x + 1, degree_t + 1
    acc = [[Fraction(0)] * n for _ in range(m)]
    for k in range(1, modes + 1, 2):
        b = Fraction(8) / (k * pi)**3
        sx = [Fraction(0)] * m
        for p in range(0, degree_x + 1, 2):
            a = (-1)**(p // 2) * (k * pi)**p / math.factorial(p) * (-1)**((k - 1) // 2)
            for i in range(p + 1):
                sx[i] += a * math.comb(p, i) * (-half)**(p - i)
        lam = (k * pi)**2
        scale = Fraction(math.exp(-float(lam * mid)))
        et = [Fraction(0)] * n
        for p in range(degree_t + 1):
            a = scale * (-lam)**p / math.factorial(p)
            for j in range(p + 1):
                et[j] += a * math.comb(p, j) * (-mid)**(p - j)
        for i in range(m):
            for j in range(n):
                acc[i][j] += b * sx[i] * et[j]
    v = [fl(acc[i][j]) for i in range(m) for j in range(n)]
    g = [0.0] * (m * n)
    g[1 * n] = 1.0
    g[2 * n] = -1.0
    return Case(f"series to mode {modes}, degrees {degree_x}x{degree_t}, mesh {nx}x{nt}, tol {tol}",
                1.0, 1.0, T, tol, m, n, nx, nt, v, [0.0] * (m * n), g, series=series_solution)


def dyadic(rng: random.Random) -> float:
    return rng.randint(-2**10, 2**10) / 2**rng.randint(6, 12)


def random_case(rng: random.Random, i: int) -> Case:
    m, n = rng.randint(1, 6), rng.randint(1, 5)
    v = [dyadic(rng) for _ in range(m * n)]
    f = [dyadic(rng) for _ in range(m * n)]
    g = [x + rng.choice([0.0, dyadic(rng) / 64]) for x in v]
    kappa = rng.choice([2.0**-6, 0.25, 1.0, 3.0])
    L, T = rng.choice([0.5, 1.0, 3.0]), rng.choice([0.25, 1.0, 4.0])
    return Case(f"random {i}: m {m} n {n}", kappa, L, T, rng.choice([1e-3, 1.0, 1e3]), m, n,
                rng.randint(1, 8), rng.randint(1, 8), v, f, g)


def cases() -> list[Case]:
    inf, nan = math.inf, math.nan
    z = lambda k: [0.0] * k
    out = [square(2.0**-7, 1, 1), square(2.0**-7, 4, 4), square(2.0**-7, 16, 8),
           square(2.0**-7, 64, 16), square(1e-3, 4, 4), square(0.0, 1, 1),
           cubic(0.0, 1e-3, 1, 1), cubic(0.0, 1e-3, 8, 8), cubic(0.0, 0.0, 4, 4),
           cubic(0.25, 0.5, 4, 4), cubic(-0.0, 1e-3, 2, 2),
           sourced(0.0, 1e-3, 3, 3), sourced(2.0**-13, 1e-3, 3, 3),
           sourced(-2.0**-13, 1.0, 8, 2),
           hidden(2), hidden(16), long_horizon(0.01), long_horizon(0.004),
           truncated_series(1, 12, 10, 0.05, 16, 4, 2e-2),
           truncated_series(1, 12, 10, 0.05, 64, 4, 2e-2),
           truncated_series(1, 12, 10, 0.05, 256, 4, 2e-2),
           truncated_series(3, 20, 14, 0.05, 16, 4, 1e-2),
           truncated_series(3, 20, 14, 0.05, 256, 4, 1e-2),
           Case("subnormal and signed-zero coefficients", 1.0, 1.0, 1.0, 1.0, 2, 2, 2, 2,
                [5e-324, -0.0, 2.2250738585072014e-308, -5e-324], z(4), z(4)),
           Case("large exact coefficients", 1.0, 1.0, 1.0, 1e300, 2, 2, 2, 2,
                [1e200, -1e200, 1e200, 0.0], z(4), z(4)),
           Case("subnormal kappa, L^2/(8 kappa) overflows", 5e-324, 1.0, 1.0, 1.0, 1, 1, 1, 1,
                [1.0], [0.0], [1.0]),
           Case("L = 1e160, L^2/(8 kappa) overflows", 1.0, 1e160, 1.0, 1.0, 1, 1, 2, 2, [1.0],
                [0.0], [1.0]),
           Case("overflow of x^1 on [0, 1e10]", 1.0, 1e10, 1.0, 1.0, 2, 1, 1, 1, [0.0, 1e300],
                z(2), z(2), expect=3),
           Case("overflow of kappa v_xx", 1e300, 1.0, 1.0, 1.0, 3, 1, 1, 1, [0.0, 0.0, 1e300],
                z(3), z(3), expect=3)]
    bad = [(0.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), z(6)),
           (-1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), z(6)),
           (1.0, -0.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), z(6)),
           (1.0, 1.0, nan, 1.0, 3, 2, 1, 1, z(6), z(6), z(6)),
           (1.0, 1.0, 1.0, inf, 3, 2, 1, 1, z(6), z(6), z(6)),
           (inf, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), z(6)),
           (1.0, 1.0, 1.0, 1.0, 0, 2, 1, 1, [], [], []),
           (1.0, 1.0, 1.0, 1.0, 3, 0, 1, 1, [], [], []),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 0, 1, z(6), z(6), z(6)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 0, z(6), z(6), z(6)),
           (1.0, 1.0, 1.0, 1.0, 65537, 1, 1, 1, [], [], []),
           (1.0, 1.0, 1.0, 1.0, 1, 1, 65537, 1, [0.0], [0.0], [0.0]),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(5), z(6), z(6)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(7), z(6)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), z(5)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, [0.0, 0.0, nan, 0.0, 0.0, 0.0], z(6), z(6)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), [0.0, inf, 0.0, 0.0, 0.0, 0.0], z(6)),
           (1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, z(6), z(6), [0.0, 0.0, 0.0, 0.0, 0.0, -inf]),
           (1.0, 1.0, 1.0, 1.0, 2**32, 2**32, 1, 1, [], [], [])]
    out += [Case(f"invalid {i}", *b) for i, b in enumerate(bad)]
    rng = random.Random(20261205)
    out += [random_case(rng, i) for i in range(120)]
    return out


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    host, module = args.host, args.module
    all_cases = cases()
    session = Session(host, module, args.jobs)
    for c in all_cases:
        session.call(c)
    results = session.run()
    failed = 0
    for c, words in zip(all_cases, results):
        ok, note = check_case(c, words)
        if not ok:
            failed += 1
            print(f"FAIL {c.name}: {note}")
        elif not c.name.startswith(("random", "invalid")):
            print(f"{c.name}: {note}")
    statuses = [w[0] for w in results]
    print(f"{len(all_cases)} cases: " +
          ", ".join(f"status {s} {statuses.count(s)}" for s in sorted(set(statuses))))
    if failed:
        print(f"{failed} failed")
        sys.exit(1)


if __name__ == "__main__":
    main()
