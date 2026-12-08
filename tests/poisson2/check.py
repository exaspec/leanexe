# /// script
# requires-python = ">=3.12"
# ///
"""The two-dimensional Poisson checker against exact rational arithmetic.

Calls the export poissonCheck2 of build/verified/libpoisson2.wasm in the Wasmtime host and checks
each report with Python's fractions, which read every binary64 word as its exact value.  The
problem is -u_xx - u_yy = a in (0, Lx) x (0, Ly) with u = g on the boundary, for bivariate
polynomials a and g, and the candidate is the bivariate polynomial v; an array of n^2 words holds
the coefficient of x^i y^j at index i n + j.  The checks transcribe CheckSpec2 of
Library/Numerics/Poisson/Rectangle/Checker/Spec.lean: status 1 exactly for invalid input
(Valid2); with status 0 or 2, finite words, a residual word at least |-Lap v - a| and a boundary
word at least |v - g| at sampled points and at the largest values that a search finds, the corners
included; with m = min(Lx, Ly), a bound at least delta + m^2/8 eps and at most
(1 + 2^-48)(delta + m^2/8 eps) + (1 + m + m^2) 2^-1070; status 0 only for a bound at most the
tolerance and 2 only above it; for a problem whose exact solution u is a polynomial that the corpus
supplies, a bound at least |v - u| at the sampled points and at the largest value found; and, for
valid input that meets ModerateInput2, which the check transcribes in exact rationals, status 0 or
2, a residual word at most residualMagnitude2, and a boundary word at most boundaryMagnitude2.

The corpus: on the unit square, the solution
u = x(1 - x) y(1 - y) of the forcing 2[x(1 - x) + y(1 - y)] with zero boundary data and the
candidates (1 + q) u, whose residual is at most |q| and whose error is at most |q|/16, on meshes of
1 to 128 cells per side; constant shifts, which test the boundary term; a candidate whose
boundary error lies at a corner; a residual that vanishes on the lines x = 0, 1/2, 1; harmonic
boundary data on a rectangle that is not a square; random problems built from random polynomial
solutions, with random candidates near them on random meshes; random problems whose solution is not
a polynomial, for which only the residual and boundary words are checked; inputs near each
threshold of ModerateInput2, on both sides; and invalid and overflowing input.  Prints the reports
of the unit-square example against the exact error and residual, the width of the bound and the time
of a call against the number of cells, the statuses, and the ratios of the two magnitudes to the
words that the module reports.  With --fault NAME the reports are corrupted before the checks, by a
bound halved (bound), a residual word divided by 4 (residual), a boundary word divided by 4
(boundary), status 0 in place of 2 (status), status 0 in place of 1 (valid), status 3 in place of
0 or 2 (accept), or, on moderate input, a residual word (residual-ceiling) or a boundary word
(boundary-ceiling) raised to twice its magnitude with the bound and the status recomputed to meet
every other clause, and the run succeeds only when the checks detect the fault.
Usage: uv run tests/poisson2/check.py [--jobs N] HOST MODULE [--fault NAME].  It runs N calls at
a time with --jobs N and four without.  Fails on any violated clause."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

INF = float("inf")
NAN = float("nan")


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def finite(w: float) -> bool:
    return math.isfinite(w)


def val(w: float) -> Q:
    return Q(w)


# Bivariate polynomials as n x n lists of Fractions, the coefficient of x^i y^j at [i][j].

def poly(c: list[float], n: int) -> list[list[Q]]:
    return [[val(c[i * n + j]) for j in range(n)] for i in range(n)]


def ev1(p: list[Q], t: Q) -> Q:
    s = Q(0)
    for c in reversed(p):
        s = s * t + c
    return s


def ev2(P: list[list[Q]], x: Q, y: Q) -> Q:
    return ev1([ev1(row, y) for row in P], x)


def at_x(P: list[list[Q]], x: Q) -> list[Q]:
    """The section y -> P(x, y) as a univariate polynomial."""
    n = len(P)
    return [sum((P[i][j] * x ** i for i in range(n)), Q(0)) for j in range(n)]


def at_y(P: list[list[Q]], y: Q) -> list[Q]:
    """The section x -> P(x, y) as a univariate polynomial."""
    return [ev1(row, y) for row in P]


def neg_laplacian(V: list[list[Q]]) -> list[list[Q]]:
    n = len(V)
    def c(i, j):
        return V[i][j] if i < n and j < n else Q(0)
    return [[-((i + 2) * (i + 1) * c(i + 2, j) + (j + 2) * (j + 1) * c(i, j + 2))
             for j in range(n)] for i in range(n)]


def minus(P, R):
    n = len(P)
    return [[P[i][j] - R[i][j] for j in range(n)] for i in range(n)]


def words(P: list[list[Q]]) -> list[float]:
    """The words of a polynomial whose coefficients are binary64 values; fails otherwise."""
    out = [float(c) for row in P for c in row]
    assert all(Q(w) == c for w, c in zip(out, (c for row in P for c in row)))
    return out


def valid(a, v, g, x, y, n, Lx, Ly, tol) -> bool:
    """Valid2 of the specification."""
    if not (finite(Lx) and val(Lx) > 0 and finite(Ly) and val(Ly) > 0 and finite(tol)):
        return False
    if not (n <= 2 ** 16 and len(a) == n * n and len(v) == n * n and len(g) == n * n):
        return False
    if not all(finite(c) for c in a + v + g):
        return False
    for m, L in ((x, Lx), (y, Ly)):
        if len(m) < 2 or not all(finite(w) for w in m):
            return False
        if any(val(m[i]) > val(m[i + 1]) for i in range(len(m) - 1)):
            return False
        if not (val(m[0]) == 0 and val(m[-1]) == val(L)):
            return False
    return True


def cf2(c: list[float], n: int, i: int, j: int) -> Q:
    return val(c[i * n + j]) if i < n and j < n else Q(0)


def box_bound(B, m: int, wx: Q, wy: Q) -> Q:
    return (1 + Q(1, 2 ** 51)) ** (4 * m) * sum(
        ((B(i, j) + Q(1, 2 ** 1071)) * wx ** i * wy ** j for i in range(m) for j in range(m)),
        Q(0))


def magnitudes(a, v, g, n, Lx, Ly) -> tuple[Q, Q]:
    """residualMagnitude2 and boundaryMagnitude2 of the specification at wx = max(1, Lx) and
    wy = max(1, Ly)."""
    wx, wy = max(Q(1), val(Lx)), max(Q(1), val(Ly))
    def rc(i, j):
        p, q = abs(cf2(v, n, i + 2, j)), abs(cf2(v, n, i, j + 2))
        return (2 * ((i + 2) * (i + 1) * p + (j + 2) * (j + 1) * q + abs(cf2(a, n, i, j)))
                + (p + q + 1) / Q(2) ** 1070)
    def dc(i, j):
        return 2 * (abs(cf2(v, n, i, j)) + abs(cf2(g, n, i, j))) + Q(1, 2 ** 1070)
    return box_bound(rc, n, wx, wy), box_bound(dc, n, wx, wy)


def moderate(a, v, g, n, Lx, Ly) -> bool:
    """ModerateInput2 of the specification: min(Lx, Ly) <= 2^100, and at wx = max(1, Lx) and
    wy = max(1, Ly), residualMagnitude2 <= 2^600 and boundaryMagnitude2 <= 2^850."""
    rmag, bmag = magnitudes(a, v, g, n, Lx, Ly)
    return min(val(Lx), val(Ly)) <= 2 ** 100 and rmag <= 2 ** 600 and bmag <= 2 ** 850


def sci(q: Q) -> str:
    """A positive rational in scientific notation, also beyond the range of binary64."""
    lg = math.log10(q.numerator) - math.log10(q.denominator)
    k = math.floor(lg)
    return f"{10 ** (lg - k):.3g}e{k}"


def round_up(q: Q) -> float:
    w = float(q)
    return w if Q(w) >= q else math.nextafter(w, INF)


def largest1(p: list[Q], lo: Q, hi: Q, samples: int = 256) -> Q:
    """A lower bound of the maximum of |p| on [lo, hi]: the best of `samples` + 1 rational points,
    refined by golden-section search around it."""
    pts = [lo + (hi - lo) * k / samples for k in range(samples + 1)]
    best = max(pts, key=lambda t: abs(ev1(p, t)))
    a, b = max(lo, best - (hi - lo) / samples), min(hi, best + (hi - lo) / samples)
    for _ in range(50):
        m1, m2 = a + (b - a) * Q(382, 1000), a + (b - a) * Q(618, 1000)
        if abs(ev1(p, m1)) < abs(ev1(p, m2)):
            a = m1
        else:
            b = m2
        a, b = Q(float(a)), Q(float(b))
    return max(abs(ev1(p, t)) for t in (best, a, b))


def largest2(P: list[list[Q]], Lx: Q, Ly: Q, samples: int = 32) -> Q:
    """A lower bound of the maximum of |P| on [0, Lx] x [0, Ly]: the best of a grid of rational
    points, refined by alternating searches along the two sections through it."""
    best, bx, by = Q(-1), Q(0), Q(0)
    for i in range(samples + 1):
        for j in range(samples + 1):
            x, y = Lx * i / samples, Ly * j / samples
            w = abs(ev2(P, x, y))
            if w > best:
                best, bx, by = w, x, y
    for _ in range(3):
        for along_x in (True, False):
            sec = at_y(P, by) if along_x else at_x(P, bx)
            L = Lx if along_x else Ly
            c = bx if along_x else by
            a, b = max(Q(0), c - L / samples), min(L, c + L / samples)
            for _ in range(40):
                m1, m2 = a + (b - a) * Q(382, 1000), a + (b - a) * Q(618, 1000)
                if abs(ev1(sec, m1)) < abs(ev1(sec, m2)):
                    a = m1
                else:
                    b = m2
                a, b = Q(float(a)), Q(float(b))
            t = max((c, a, b), key=lambda t: abs(ev1(sec, t)))
            if along_x:
                bx = t
            else:
                by = t
            best = max(best, abs(ev2(P, bx, by)))
    return best


class Session:
    """Calls of poissonCheck2 with the host's `call` mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def command(self, args: list[str]) -> list[str]:
        return [self.host, "call", self.module, "poissonCheck2", "list:i64,f64,f64,f64"] + args

    def add(self, args: list[str]) -> int:
        self.calls.append(self.command(args))
        return len(self.calls) - 1

    def run(self) -> list[str]:
        def one(command):
            return subprocess.run(command, capture_output=True, text=True, check=True).stdout
        start = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.seconds = time.monotonic() - start
        return out

    def timed(self, args: list[str], repeat: int = 5) -> float:
        """The least wall time of `repeat` sequential calls, process start included."""
        best = INF
        for _ in range(repeat):
            start = time.monotonic()
            subprocess.run(self.command(args), capture_output=True, check=True)
            best = min(best, time.monotonic() - start)
        return best


def arr(xs: list[float]) -> str:
    return "array-u64:" + ",".join(str(bits(w)) for w in xs)


def f64(w: float) -> str:
    return f"f64:{bits(w)}"


def args(case) -> list[str]:
    a, v, g, x, y, n, Lx, Ly, tol = case
    return [arr(a), arr(v), arr(g), arr(x), arr(y), f"i64:{n}", f64(Lx), f64(Ly), f64(tol)]


def corrupt(fault: str | None, case, report: tuple[int, float, float, float]):
    s, b, e, d = report
    a, v, g, x, y, n, Lx, Ly, tol = case
    if fault in ("residual-ceiling", "boundary-ceiling") and s in (0, 2) and valid(*case) and \
            moderate(a, v, g, n, Lx, Ly):
        rmag, bmag = magnitudes(a, v, g, n, Lx, Ly)
        if fault == "residual-ceiling":
            e = round_up(2 * rmag)
        else:
            d = round_up(2 * bmag)
        m = min(val(Lx), val(Ly))
        b = round_up(val(d) + m * m / 8 * val(e))
        return (0 if val(b) <= val(tol) else 2), b, e, d
    if fault == "accept" and s in (0, 2):
        return 3, 0.0, 0.0, 0.0
    if fault == "bound" and s in (0, 2):
        return s, b / 2, e, d
    if fault == "residual" and s in (0, 2):
        return s, b, e / 4, d
    if fault == "boundary" and s in (0, 2):
        return s, b, e, d / 4
    if fault == "status" and s == 2:
        return 0, b, e, d
    if fault == "valid" and s == 1:
        return 0, b, e, d
    return report


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def check(case, solution, report, label: str, stats: dict, dense: bool):
    """Checks one report against the transcription of CheckSpec2.  Returns, for a computed bound,
    the bound, the largest exact error found (None without a known solution), the residual word,
    and the largest exact residual found."""
    a, v, g, x, y, n, Lx, Ly, tol = case
    s, b, e, d = report
    stats[s] = stats.get(s, 0) + 1
    ok = valid(*case)
    if s not in (0, 1, 2, 3):
        fail(f"{label}: status {s}")
        return None
    if (s == 1) != (not ok):
        fail(f"{label}: status {s} for {'valid' if ok else 'invalid'} input")
        return None
    if ok and moderate(a, v, g, n, Lx, Ly):
        stats["moderate"] = stats.get("moderate", 0) + 1
        if s == 3:
            fail(f"{label}: status 3 on valid input that meets ModerateInput2")
        elif s in (0, 2) and finite(e) and finite(d):
            rmag, bmag = magnitudes(a, v, g, n, Lx, Ly)
            if val(e) > rmag:
                fail(f"{label}: residual word {e!r} above residualMagnitude2 {float(rmag)}")
            if val(d) > bmag:
                fail(f"{label}: boundary word {d!r} above boundaryMagnitude2 {float(bmag)}")
            if val(e) > 0:
                stats.setdefault("eps ratios", []).append(rmag / val(e))
            if val(d) > 0:
                stats.setdefault("delta ratios", []).append(bmag / val(d))
    elif ok:
        stats[f"outside {s}"] = stats.get(f"outside {s}", 0) + 1
    if s in (1, 3):
        return None
    if not (finite(b) and finite(e) and finite(d)):
        fail(f"{label}: a word of the report is not finite: {report}")
        return None
    A, V, G = poly(a, n), poly(v, n), poly(g, n)
    X, Y = val(Lx), val(Ly)
    m = min(X, Y)
    bq, eq, dq = val(b), val(e), val(d)
    if s == 0 and not bq <= val(tol):
        fail(f"{label}: status 0 with bound {b!r} above the tolerance {tol!r}")
    if s == 2 and not val(tol) < bq:
        fail(f"{label}: status 2 with bound {b!r} at most the tolerance {tol!r}")
    if not dq + m * m / 8 * eq <= bq:
        fail(f"{label}: bound {b!r} below delta + m^2/8 eps")
    if not bq <= (1 + Q(1, 2 ** 48)) * (dq + m * m / 8 * eq) + (1 + m + m * m) / 2 ** 1070:
        fail(f"{label}: bound {b!r} above the rounding of delta + m^2/8 eps")
    if n == 0:
        return bq, None, eq, None
    R = minus(neg_laplacian(V), A)
    D = minus(V, G)
    E = minus(V, solution) if solution is not None else None
    k = 16 if dense else 8
    for i in range(k + 1):
        for j in range(k + 1):
            px, py = X * i / k, Y * j / k
            if abs(ev2(R, px, py)) > eq:
                fail(f"{label}: |r({px}, {py})| above the residual word {e!r}")
                return None
            if E is not None and abs(ev2(E, px, py)) > bq:
                fail(f"{label}: |v - u|({px}, {py}) above the bound {b!r}")
                return None
    edge = max(largest1(at_x(D, Q(0)), Q(0), Y), largest1(at_x(D, X), Q(0), Y),
               largest1(at_y(D, Q(0)), Q(0), X), largest1(at_y(D, Y), Q(0), X))
    if edge > dq:
        fail(f"{label}: boundary error {float(edge)} above the boundary word {d!r}")
    rmax = emax = None
    if dense:
        rmax = largest2(R, X, Y)
        if rmax > eq:
            fail(f"{label}: residual {float(rmax)} above the residual word {e!r}")
        if E is not None:
            emax = largest2(E, X, Y)
            if emax > bq:
                fail(f"{label}: error {float(emax)} above the bound {b!r}")
    return bq, emax, eq, rmax


def grid(L: float, k: int) -> list[float]:
    return [L if i == k else i * L / k for i in range(k + 1)]


def embed(terms: dict[tuple[int, int], float], n: int) -> list[float]:
    out = [0.0] * (n * n)
    for (i, j), c in terms.items():
        out[i * n + j] = c
    return out


# The unit-square example with n = 3: u = (x - x^2)(y - y^2) and a = 2(x - x^2 + y - y^2).
FORCING = embed({(1, 0): 2.0, (2, 0): -2.0, (0, 1): 2.0, (0, 2): -2.0}, 3)
ZERO3 = [0.0] * 9


def bump(s: float, n: int = 3) -> list[float]:
    return embed({(1, 1): s, (1, 2): -s, (2, 1): -s, (2, 2): s}, n)


def exact(c: list[float], n: int) -> list[list[Q]]:
    return poly(c, n)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    options = parser.parse_args()
    host, module, fault = options.host, options.module, options.fault
    session = Session(host, module, options.jobs)
    jobs = []

    def call(case, solution, label, group=None, dense=False):
        k = session.add(args(case))
        jobs.append((k, case, solution, label, group, dense))

    U = exact(bump(1.0), 3)
    for q in (0.125, -0.125, 2.0 ** -10, 3.0, 0.0):
        for k in (1, 2, 4, 8, 16, 32, 64, 128):
            call((FORCING, bump(1.0 + q), ZERO3, grid(1.0, k), grid(1.0, k), 3, 1.0, 1.0,
                  abs(q) / 4), U, f"example q = {q}, {k} x {k} cells", ("example", q, k),
                 dense=k in (1, 8, 64))
    for c in (0.0625, -0.375):
        v = bump(1.0)
        v[0] = c
        call((FORCING, v, ZERO3, grid(1.0, 4), grid(1.0, 4), 3, 1.0, 1.0, abs(c) * 1.001), U,
             f"shift {c}", ("shift", c, 4), dense=True)
    # A boundary error at the corner (1, 1) only: v = u + x^6 y^6 / 4.
    v7 = bump(1.0, 7)
    v7[6 * 7 + 6] = 0.25
    a7 = embed({(1, 0): 2.0, (2, 0): -2.0, (0, 1): 2.0, (0, 2): -2.0}, 7)
    call((a7, v7, [0.0] * 49, grid(1.0, 4), grid(1.0, 4), 7, 1.0, 1.0, 1.0), exact(bump(1.0, 7), 7),
         "corner", ("corner", 0.25, 4), dense=True)
    # The residual 120 x (x - 1/2)(x - 1), zero on the lines x = 0, 1/2, 1.
    missed = embed({(1, 0): 2.0, (2, 0): -1.0, (3, 0): -10.0, (4, 0): 15.0, (5, 0): -6.0}, 6)
    a6 = embed({(0, 0): 2.0}, 6)
    for k in (1, 2, 4, 64):
        call((a6, missed, missed, grid(1.0, k), grid(1.0, k), 6, 1.0, 1.0, 1.0), None,
             f"residual zero on x = 0, 1/2, 1, {k} x {k} cells", ("missed", 0, k), dense=True)
    # Harmonic data on [0, 2] x [0, 1]: u = x^2 - y^2 + x y / 2 + 1, and a candidate off it by
    # x y (1 - y) / 64, which is zero on three edges.
    H = {(2, 0): 1.0, (0, 2): -1.0, (1, 1): 0.5, (0, 0): 1.0}
    h = embed(H, 3)
    hv = embed(H, 3)
    hv[1 * 3 + 1] += 1 / 64
    hv[1 * 3 + 2] -= 1 / 64
    for k in (2, 8):
        call(([0.0] * 9, hv, h, grid(2.0, 2 * k), grid(1.0, k), 3, 2.0, 1.0, 0.1), exact(h, 3),
             f"harmonic data on [0, 2] x [0, 1], {k} cells per unit", ("harmonic", 0, k),
             dense=True)
    # Random problems with polynomial solutions and candidates near them.
    rng = random.Random(20261204)
    for i in range(160):
        n = rng.choice([1, 2, 3, 4])
        Lx, Ly = rng.choice([1.0, 2.0, 0.5, 3.0, 0.75]), rng.choice([1.0, 2.0, 0.5, 0.75])
        Uc = [rng.randint(-32, 32) / 16 for _ in range(n * n)]
        Ue = exact(Uc, n)
        a = words(neg_laplacian(Ue))
        pert = [0.0] * (n * n)
        for _ in range(rng.randint(0, 3)):
            pert[rng.randrange(n * n)] = rng.randint(-8, 8) / 2 ** rng.randint(3, 10)
        v = [c + p for c, p in zip(Uc, pert)]
        cx, cy = rng.choice([1, 2, 3, 8]), rng.choice([1, 2, 5, 8])
        x = [0.0] + sorted(rng.randint(0, 64) * Lx / 64 for _ in range(cx - 1)) + [Lx]
        y = [0.0] + sorted(rng.randint(0, 64) * Ly / 64 for _ in range(cy - 1)) + [Ly]
        tol = rng.choice([0.0, 0.25, 4.0, 1e3])
        call((a, v, Uc, x, y, n, Lx, Ly, tol), Ue, f"random solution {i}", None, dense=i < 20)
    # Random problems whose solutions are not polynomials: only the words are checked.
    for i in range(40):
        n = rng.choice([2, 3, 4])
        L = rng.choice([1.0, 0.5, 2.0])
        a = [rng.randint(-16, 16) / 8 for _ in range(n * n)]
        v = [rng.randint(-16, 16) / 8 for _ in range(n * n)]
        g = [rng.randint(-16, 16) / 8 for _ in range(n * n)]
        call((a, v, g, grid(L, 4), grid(1.0, 3), n, L, 1.0, 10.0), None, f"random problem {i}",
             None, dense=i < 10)
    bad = (FORCING, bump(1.125), ZERO3, grid(1.0, 4), grid(1.0, 4), 3, 1.0, 1.0, 1.0)

    def variant(**kw):
        names = ("a", "v", "g", "x", "y", "n", "Lx", "Ly", "tol")
        return tuple(kw.get(k, c) for k, c in zip(names, bad))

    for L in (0.0, -1.0, NAN, INF, 2.0):
        call(variant(Lx=L), None, f"invalid Lx {L}")
        call(variant(Ly=L), None, f"invalid Ly {L}")
    for tol in (NAN, INF, -INF):
        call(variant(tol=tol), None, f"invalid tolerance {tol}")
    for n in (2, 4, 0):
        call(variant(n=n), None, f"invalid n = {n} for arrays of 9")
    for n in (2 ** 32, 65537, 2 ** 63):
        call(([], [], [], grid(1.0, 2), grid(1.0, 2), n, 1.0, 1.0, 1.0), None,
             f"invalid n = {n} with empty arrays")
    for m in ([0.25, 0.5, 1.0], [0.0, 0.75, 0.5, 1.0], [0.0], [], [0.0, NAN, 1.0],
              [0.0, 0.5, INF], [-1.0, 0.0, 1.0], [0.0, 0.5, 0.9999999999999999]):
        call(variant(x=m), None, f"invalid mesh x {m}")
        call(variant(y=m), None, f"invalid mesh y {m}")
    for name, arrays in (("a", ([NAN] + FORCING[1:],)), ("v", ([0.0, INF] + ZERO3[2:],)),
                         ("g", ([0.0] * 8 + [NAN],))):
        call(variant(**{name: arrays[0]}), None, f"invalid coefficients of {name}")
    call(([], [], [], [-0.0, 1.0], [0.0, 1.0], 0, 1.0, 1.0, 0.0), None, "n = 0, signed zeros")
    call(([2.0], [1.0], [0.5], grid(1.0, 1), grid(2.0, 2), 1, 1.0, 2.0, 1.0), None,
         "constants, n = 1")
    call((FORCING, bump(1.125), ZERO3, [0.0, 0.5, 0.5, 1.0], [0.0, 1.0, 1.0], 3, 1.0, 1.0, 0.1),
         U, "zero-width cells")
    call(([5e-324] * 4, [5e-324, 0.0, 0.0, -5e-324], [0.0] * 4, grid(1.0, 2), grid(1.0, 2), 2,
          1.0, 1.0, 1.0), None, "subnormal")
    call((FORCING, bump(1e300), ZERO3, grid(1.0, 2), grid(1.0, 2), 3, 1.0, 1.0, 1.0), None,
         "large candidate")
    call((FORCING, bump(1.0), ZERO3, grid(1e160, 2), grid(1e160, 2), 3, 1e160, 1e160, 1.0), None,
         "large square")
    call(([0.0], [0.0], [0.0], [0.0, 1e160], [0.0, 1e160], 1, 1e160, 1e160, 1.0), None,
         "zero problem on [0, 1e160]^2")

    # Inputs near each threshold of ModerateInput2, on both sides: the residual's magnitude through
    # the coefficient of x^2 of v, the boundary magnitude through a constant v = -g, min(Lx, Ly),
    # and a long side with a short one.
    for e in (596, 597, 598, 599):
        call(([0.0] * 9, embed({(2, 0): 2.0 ** e}, 3), [0.0] * 9, grid(1.0, 2), grid(1.0, 2), 3,
              1.0, 1.0, 2.0 ** 1000), None, f"residual magnitude near 2^{e + 2}")
    for e in (846, 847, 848, 849):
        call(([0.0], [2.0 ** e], [-(2.0 ** e)], grid(1.0, 2), grid(1.0, 2), 1, 1.0, 1.0, 1.0),
             None, f"boundary magnitude near 2^{e + 2}")
    for L in (2.0 ** 99, 2.0 ** 100, 2.0 ** 101, 2.0 ** 200):
        call(([0.0], [0.0], [0.0], [0.0, L], [0.0, L], 1, L, L, 1.0), None, f"square of side {L}")
    for n in (1, 2):
        call(([0.0] * n * n, [0.0] * n * n, [0.0] * n * n, grid(2.0 ** 300, 4), grid(1.0, 2), n,
              2.0 ** 300, 1.0, 1.0), None, f"sides 2^300 and 1, n = {n}")

    outputs = session.run()
    stats: dict[int, int] = {}
    rows: dict[str, list] = {}
    for k, case, solution, label, group, dense in jobs:
        s, b, e, d = (int(w) for w in outputs[k].split())
        report = corrupt(fault, case, (s, unbits(b), unbits(e), unbits(d)))
        res = check(case, solution, report, label, stats, dense)
        if res is None or group is None:
            continue
        bq, emax, eq, rmax = res
        kind, p, cells = group
        rows.setdefault(kind, []).append((p, cells, report[0], report[1], emax, report[2],
                                          rmax, report[3]))
    print(f"{len(session.calls)} calls in {session.seconds:.1f} s")
    moderate_count = stats.pop("moderate", 0)
    ratios = {k: sorted(stats.pop(k, [])) for k in ("eps ratios", "delta ratios")}
    outside = {k.split()[1]: stats.pop(k) for k in [k for k in stats if isinstance(k, str)]}
    print("statuses:", dict(sorted(stats.items())))
    print(f"valid inputs that meet ModerateInput2: {moderate_count}; statuses of the other valid "
          f"inputs: {dict(sorted(outside.items()))}")
    for name, word in (("eps ratios", "residualMagnitude2 / eps"),
                       ("delta ratios", "boundaryMagnitude2 / delta")):
        r = ratios[name]
        if r:
            print(f"{word} on moderate input: {len(r)} reports, least {sci(r[0])}, median "
                  f"{sci(r[len(r) // 2])}, largest {sci(r[-1])}")

    def fmt(w):
        return "-" if w is None else f"{float(w):.6g}"

    titles = {
        "example": "unit-square example: q, cells per side, status, bound, exact error, eps, "
                   "max |r|, delta",
        "shift": "constant shift: c, cells per side, status, bound, exact error, eps, max |r|, "
                 "delta",
        "corner": "corner error: c, cells per side, status, bound, exact error, eps, max |r|, "
                  "delta",
        "missed": "residual zero on x = 0, 1/2, 1: -, cells per side, status, bound, -, eps, "
                  "max |r|, delta",
        "harmonic": "harmonic data: -, cells per unit, status, bound, exact error, eps, max |r|, "
                    "delta",
    }
    for kind, title in titles.items():
        print(title)
        for p, cells, s, b, emax, e, rmax, d in rows.get(kind, []):
            print(f"  {p}, {cells}, {s}, {b:.6g}, {fmt(emax)}, {e:.6g}, {fmt(rmax)}, {d:.6g}")
    if not fault:
        print("width and cost for q = 1/8: cells per side, boxes, eps / max |r|, "
              "bound / (|q|/8), seconds per call")
        for p, cells, s, b, emax, e, rmax, d in rows.get("example", []):
            if p != 0.125:
                continue
            t = session.timed(args((FORCING, bump(1.125), ZERO3, grid(1.0, cells),
                                    grid(1.0, cells), 3, 1.0, 1.0, 0.03125)))
            print(f"  {cells}, {cells * cells}, {e / 0.125:.6g}, {b / (0.125 / 8):.6g}, "
                  f"{t:.4f}")
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
