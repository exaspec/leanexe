# /// script
# requires-python = ">=3.12"
# ///
"""The Poisson checker against exact rational arithmetic.

Calls the export poissonCheck of build/verified/libpoisson.wasm in the Wasmtime host and checks
each report with Python's fractions, which read every binary64 word as its exact value.  The
problem is -u'' = a on (0, L) with u(0) = g0 and u(L) = g1 for a polynomial a, and the candidate
is the polynomial v of the supplied coefficients.  The checks transcribe CheckSpec of
Library/Numerics/Poisson/Checker/Spec.lean: status 1 exactly for invalid input (Valid); with
status 0 or 2, finite words, a boundary word at least |v(0) - g0| and |v(L) - g1|, a bound at
least delta + L^2/8 eps and at most (1 + 2^-48)(delta + L^2/8 eps) + (1 + L + L^2) 2^-1070, a
residual word at least |-v''(t) - a(t)| and a bound at least |v(t) - u(t)| at 513 rational
points t of [0, L] and at the points where a golden-section search finds those quantities
largest, with u the exact solution, which the check computes as a polynomial with rational
coefficients; status 0 only for a bound at most the tolerance and 2 only above it; and, for valid
input that meets ModerateInput, which the check transcribes in exact rationals, status 0 or 2, a
residual word at most residualCeiling, and a boundary word at most boundaryCeiling.

The corpus: the candidates
x(1 - x) + q x(1 - x) for a = 2 on [0, 1], whose residual is 2q and whose error at 1/2 is |q|/4,
the bound; a constant shift; candidates of another forcing and of the wrong sign; a candidate whose
residual vanishes at the nodes 0, 1/2, 1, on meshes from 1 to 256 cells; candidates of degrees 9,
11, and 13 that a floating-point collocation solver computes for the Taylor polynomial of degree 9
of pi^2 sin(pi t); random polynomials on random meshes; inputs near each threshold of
ModerateInput, on both sides; and invalid and overflowing input.  Prints the bound against the
exact error, the residual word against the exact maximum, the statuses, and the ratios of the two
ceilings to the words that the module reports.  With --fault NAME the reports are corrupted before
the checks, by a bound halved (bound), a residual word divided by 4 (residual), status 0 in place
of 2 (status), status 0 in place of 1 (valid), status 3 in place of 0 or 2 (accept), or, on
moderate input, a residual word (residual-ceiling) or a boundary word (boundary-ceiling) raised to
twice its ceiling with the bound and the status recomputed to meet every other clause, and the run
succeeds only when the checks detect the fault.
Usage: uv run tests/poisson/check.py [--jobs N] HOST MODULE [--fault NAME].  It runs N calls at a
time with --jobs N and four without.  Fails on any violated clause."""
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


# Polynomials as lists of Fractions, the coefficient of t^i at index i.

def ev(p: list[Q], t: Q) -> Q:
    s = Q(0)
    for c in reversed(p):
        s = s * t + c
    return s


def deriv(p: list[Q]) -> list[Q]:
    return [i * p[i] for i in range(1, len(p))]


def sub(p: list[Q], q: list[Q]) -> list[Q]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def solution(a: list[Q], L: Q, g0: Q, g1: Q) -> list[Q]:
    """The exact solution: g0 + ((g1 - g0 + P(L)) / L) t - P, P the second antiderivative of a."""
    P = [Q(0), Q(0)] + [a[i] / ((i + 1) * (i + 2)) for i in range(len(a))]
    u = [-c for c in P]
    u[0] += g0
    u[1] += (g1 - g0 + ev(P, L)) / L
    return u


def cf(a: list[float], i: int) -> Q:
    return val(a[i]) if i < len(a) else Q(0)


def magnitudes(a, v, L) -> tuple[Q, Q]:
    """residualMagnitude and candidateMagnitude of the specification at max(1, L)."""
    w = max(Q(1), val(L))
    m = max(len(a), len(v) - 2)
    grow = (1 + Q(1, 2 ** 51))
    def cb(k: int) -> Q:
        return (2 * ((k + 2) * (k + 1) * abs(cf(v, k + 2)) + abs(cf(a, k)))
                + (abs(cf(v, k + 2)) + 1) / 2 ** 1070)
    rmag = 2 * grow ** (2 * m) * sum((k + 1) * (cb(k) + Q(1, 2 ** 1072)) * w ** k for k in range(m))
    cmag = grow ** (2 * max(len(v) - 1, 0)) * sum(
        (abs(val(c)) + Q(1, 2 ** 1072)) * w ** i for i, c in enumerate(v))
    return rmag, cmag


def moderate(a, v, L, g0, g1) -> bool:
    """ModerateInput of the specification: L <= 2^100, residualMagnitude <= 2^440 and
    candidateMagnitude <= 2^800 at max(1, L), and |g0|, |g1| <= 2^800."""
    Lq = val(L)
    rmag, cmag = magnitudes(a, v, L)
    return (Lq <= 2 ** 100 and rmag <= 2 ** 440 and cmag <= 2 ** 800 and abs(val(g0)) <= 2 ** 800
            and abs(val(g1)) <= 2 ** 800)


def ceilings(a, v, L, g0, g1) -> tuple[Q, Q]:
    """residualCeiling and boundaryCeiling of the specification."""
    Lq = val(L)
    rmag, cmag = magnitudes(a, v, L)
    return ((rmag + rmag * Lq) * (1 + Q(1, 2 ** 49)) + (rmag + 1) / 2 ** 1072,
            (1 + Q(1, 2 ** 51)) * (cmag + max(abs(val(g0)), abs(val(g1)))) + Q(1, 2 ** 1074))


def sci(q: Q) -> str:
    """A positive rational in scientific notation, also beyond the range of binary64."""
    lg = math.log10(q.numerator) - math.log10(q.denominator)
    k = math.floor(lg)
    return f"{10 ** (lg - k):.3g}e{k}"


def round_up(q: Q) -> float:
    w = float(q)
    return w if Q(w) >= q else math.nextafter(w, INF)


def valid(a, v, x, L, g0, g1, tol) -> bool:
    """Valid of the specification."""
    if not (finite(L) and val(L) > 0 and finite(g0) and finite(g1) and finite(tol)):
        return False
    if not (all(finite(c) for c in a) and all(finite(c) for c in v)):
        return False
    if len(x) < 2 or not all(finite(w) for w in x):
        return False
    if any(val(x[i]) > val(x[i + 1]) for i in range(len(x) - 1)):
        return False
    return val(x[0]) == 0 and val(x[-1]) == val(L)


def largest(p: list[Q], lo: Q, hi: Q, samples: int = 512) -> tuple[Q, Q]:
    """A point of [lo, hi] where |p| is large and the value there: the best of `samples` + 1
    rational points, refined by golden-section search on |p| around it.  A lower bound of the
    maximum of |p|."""
    pts = [lo + (hi - lo) * k / samples for k in range(samples + 1)]
    best = max(pts, key=lambda t: abs(ev(p, t)))
    a, b = max(lo, best - (hi - lo) / samples), min(hi, best + (hi - lo) / samples)
    for _ in range(60):
        m1, m2 = a + (b - a) * Q(382, 1000), a + (b - a) * Q(618, 1000)
        if abs(ev(p, m1)) < abs(ev(p, m2)):
            a = m1
        else:
            b = m2
        a, b = Q(float(a)), Q(float(b))
    cand = max([best, a, b], key=lambda t: abs(ev(p, t)))
    return cand, abs(ev(p, cand))


class Session:
    """Calls of poissonCheck with the host's `call` mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def add(self, args: list[str]) -> int:
        self.calls.append([self.host, "call", self.module, "poissonCheck",
                           "list:i64,f64,f64,f64"] + args)
        return len(self.calls) - 1

    def run(self) -> list[str]:
        def one(command):
            return subprocess.run(command, capture_output=True, text=True, check=True).stdout
        start = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.seconds = time.monotonic() - start
        return out


def arr(xs: list[float]) -> str:
    return "array-u64:" + ",".join(str(bits(w)) for w in xs)


def f64(w: float) -> str:
    return f"f64:{bits(w)}"


def corrupt(fault: str | None, case, report: tuple[int, float, float, float]):
    s, b, e, d = report
    a, v, x, L, g0, g1, tol = case
    if fault in ("residual-ceiling", "boundary-ceiling") and s in (0, 2) and moderate(
            a, v, L, g0, g1):
        rc, bc = ceilings(a, v, L, g0, g1)
        if fault == "residual-ceiling":
            e = round_up(2 * rc)
        else:
            d = round_up(2 * bc)
        b = round_up(val(d) + val(L) * val(L) / 8 * val(e))
        return (0 if val(b) <= val(tol) else 2), b, e, d
    if fault == "accept" and s in (0, 2):
        return 3, 0.0, 0.0, 0.0
    if fault == "bound" and s in (0, 2):
        return s, b / 2, e, d
    if fault == "residual" and s in (0, 2):
        return s, b, e / 4, d
    if fault == "status" and s == 2:
        return 0, b, e, d
    if fault == "valid" and s == 1:
        return 0, b, e, d
    return report


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def check(case, report, label: str, stats: dict) -> tuple[Q, Q, Q, Q] | None:
    """Checks one report against the transcription of CheckSpec.  Returns, for a computed bound,
    the bound, the largest exact error found, the residual word, and the largest exact residual
    found."""
    a, v, x, L, g0, g1, tol = case
    s, b, e, d = report
    stats[s] = stats.get(s, 0) + 1
    ok = valid(*case)
    if s not in (0, 1, 2, 3):
        fail(f"{label}: status {s}")
        return None
    if (s == 1) != (not ok):
        fail(f"{label}: status {s} for {'valid' if ok else 'invalid'} input")
        return None
    if ok and moderate(a, v, L, g0, g1):
        stats["moderate"] = stats.get("moderate", 0) + 1
        if s == 3:
            fail(f"{label}: status 3 on valid input that meets ModerateInput")
        elif s in (0, 2) and finite(e) and finite(d):
            rc, bc = ceilings(a, v, L, g0, g1)
            if val(e) > rc:
                fail(f"{label}: residual word {e!r} above residualCeiling {float(rc)}")
            if val(d) > bc:
                fail(f"{label}: boundary word {d!r} above boundaryCeiling {float(bc)}")
            if val(e) > 0:
                stats.setdefault("eps ratios", []).append(rc / val(e))
            if val(d) > 0:
                stats.setdefault("delta ratios", []).append(bc / val(d))
    elif ok:
        stats[f"outside {s}"] = stats.get(f"outside {s}", 0) + 1
    if s == 3:
        return None
    if s == 1:
        return None
    if not (finite(b) and finite(e) and finite(d)):
        fail(f"{label}: a word of the report is not finite: {report}")
        return None
    A, V = [val(c) for c in a], [val(c) for c in v]
    Lq, g0q, g1q = val(L), val(g0), val(g1)
    bq, eq, dq = val(b), val(e), val(d)
    if s == 0 and not bq <= val(tol):
        fail(f"{label}: status 0 with bound {b!r} above the tolerance {tol!r}")
    if s == 2 and not val(tol) < bq:
        fail(f"{label}: status 2 with bound {b!r} at most the tolerance {tol!r}")
    if not (abs(ev(V, Q(0)) - g0q) <= dq and abs(ev(V, Lq) - g1q) <= dq):
        fail(f"{label}: boundary word {d!r} below a boundary error")
    if not dq + Lq * Lq / 8 * eq <= bq:
        fail(f"{label}: bound {b!r} below delta + L^2/8 eps")
    if not bq <= (1 + Q(1, 2 ** 48)) * (dq + Lq * Lq / 8 * eq) + (1 + Lq + Lq * Lq) / 2 ** 1070:
        fail(f"{label}: bound {b!r} above the rounding of delta + L^2/8 eps")
    R = sub([-c for c in deriv(deriv(V))], A)
    U = solution(A, Lq, g0q, g1q)
    E = sub(V, U)
    for k in range(513):
        t = Lq * k / 512
        if abs(ev(R, t)) > eq:
            fail(f"{label}: |r({t})| = {float(abs(ev(R, t)))} above the residual word {e!r}")
            break
        if abs(ev(E, t)) > bq:
            fail(f"{label}: |v - u|({t}) = {float(abs(ev(E, t)))} above the bound {b!r}")
            break
    _, rmax = largest(R, Q(0), Lq)
    _, emax = largest(E, Q(0), Lq)
    if rmax > eq:
        fail(f"{label}: residual {float(rmax)} above the residual word {e!r}")
    if emax > bq:
        fail(f"{label}: error {float(emax)} above the bound {b!r}")
    return bq, emax, eq, rmax


def grid(L: float, n: int) -> list[float]:
    return [L if k == n else k * L / n for k in range(n + 1)]


def scaled(q: float) -> list[float]:
    return [0.0, 1.0 + q, -(1.0 + q)]


MISSED = [0.0, 2.0, -1.0, -10.0, 15.0, -6.0]


def collocation(a: list[float], L: float, g0: float, g1: float, deg: int) -> list[float]:
    """A candidate of degree `deg` from a floating-point collocation solver: -v'' = a at the
    Chebyshev points of (0, L) and the two boundary values, by Gaussian elimination with partial
    pivoting in binary64."""
    m = deg - 1
    pts = [L / 2 * (1 - math.cos(math.pi * (2 * j + 1) / (2 * m))) for j in range(m)]
    rows, rhs = [], []
    for t in pts:
        rows.append([-(i * (i - 1)) * t ** (i - 2) if i >= 2 else 0.0 for i in range(deg + 1)])
        rhs.append(sum(c * t ** i for i, c in enumerate(a)))
    rows.append([1.0] + [0.0] * deg)
    rhs.append(g0)
    rows.append([L ** i for i in range(deg + 1)])
    rhs.append(g1)
    n = deg + 1
    M = [r[:] + [y] for r, y in zip(rows, rhs)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n + 1):
                M[r][k] -= f * M[c][k]
    sol = [0.0] * n
    for r in range(n - 1, -1, -1):
        sol[r] = (M[r][n] - sum(M[r][k] * sol[k] for k in range(r + 1, n))) / M[r][r]
    return sol


def sine_forcing(terms: int) -> list[float]:
    """The Taylor polynomial of pi^2 sin(pi t) of degree 2 terms - 1, rounded to binary64."""
    out = [0.0] * (2 * terms)
    for k in range(terms):
        out[2 * k + 1] = (-1) ** k * math.pi ** (2 * k + 3) / math.factorial(2 * k + 1)
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host, module, fault = args.host, args.module, args.fault
    session = Session(host, module, args.jobs)
    jobs = []

    def call(case, label, group=None):
        a, v, x, L, g0, g1, tol = case
        k = session.add([arr(a), arr(v), arr(x), f64(L), f64(g0), f64(g1), f64(tol)])
        jobs.append((k, case, label, group))

    for q in (0.125, -0.125, 0.0009765625, 3.0, -0.75, 2.0 ** -20, 0.0):
        for n in (1, 4, 64):
            for tol in (abs(q) / 4, abs(q) / 4 * (1 + 2.0 ** -40) + 2.0 ** -1000):
                call(([2.0], scaled(q), grid(1.0, n), 1.0, 0.0, 0.0, tol),
                     f"example q = {q}, {n} cells, tol {tol!r}", ("example", q, n))
    for c in (0.0625, -0.375):
        call(([2.0], [c, 1.0, -1.0], grid(1.0, 4), 1.0, 0.0, 0.0, abs(c) * 1.001),
             f"shift {c}", ("shift", c, 4))
    call(([2.0], [0.0, 0.5, -0.5], grid(1.0, 4), 1.0, 0.0, 0.0, 0.2), "forcing 1 for 2", None)
    call(([2.0], [0.0, -1.0, 1.0], grid(1.0, 4), 1.0, 0.0, 0.0, 1.0), "wrong sign", None)
    call(([2.0], [0.0, 1.0, -1.0], grid(1.0, 4), 1.0, 0.25, -0.25, 0.3), "boundary data", None)
    for n in (1, 2, 4, 8, 64, 256):
        call(([2.0], MISSED, grid(1.0, n), 1.0, 0.0, 0.0, 1.0),
             f"residual zero at the nodes, {n} cells", ("missed", 0, n))
    a = sine_forcing(5)
    for deg in (9, 11, 13):
        v = collocation(a, 1.0, 0.0, 0.0, deg)
        for n in (16, 64):
            call((a, v, grid(1.0, n), 1.0, 0.0, 0.0, 1e-6), f"collocation degree {deg}, {n} cells",
                 ("solver", deg, n))
    rng = random.Random(20261204)
    for i in range(240):
        L = rng.choice([1.0, 2.0, 0.5, 3.0, 0.75])
        a = [rng.randint(-64, 64) / 16 for _ in range(rng.randint(0, 4))]
        v = [rng.randint(-64, 64) / 32 for _ in range(rng.randint(0, 7))]
        n = rng.choice([1, 2, 3, 8, 20])
        inner = sorted(rng.randint(0, 64) * L / 64 for _ in range(n - 1))
        x = [0.0] + inner + [L]
        g0, g1 = rng.randint(-8, 8) / 8, rng.randint(-8, 8) / 8
        tol = rng.choice([0.0, 0.5, 4.0, 1e3, 2.0 ** 30])
        call((a, v, x, L, g0, g1, tol), f"random {i}", None)
    bad = ([2.0], scaled(0.125), grid(1.0, 4), 1.0, 0.0, 0.0, 1.0)
    variants = [
        (0.0, None), (-1.0, None), (NAN, None), (INF, None), (2.0, None),
    ]
    for L, _ in variants:
        call((bad[0], bad[1], bad[2], L, 0.0, 0.0, 1.0), f"invalid L {L}", None)
    for x in ([0.25, 0.5, 1.0], [0.0, 0.75, 0.5, 1.0], [0.0], [], [0.0, NAN, 1.0], [0.0, 0.5, INF],
              [-1.0, 0.0, 1.0], [0.0, 0.5, 0.9999999999999999]):
        call((bad[0], bad[1], x, 1.0, 0.0, 0.0, 1.0), f"invalid mesh {x}", None)
    for a, v in (([NAN], scaled(0.125)), ([2.0], [0.0, INF, -1.0]), ([2.0, -INF], scaled(0.0))):
        call((a, v, grid(1.0, 4), 1.0, 0.0, 0.0, 1.0), f"invalid coefficients {a} {v}", None)
    for g0, g1, tol in ((INF, 0.0, 1.0), (0.0, NAN, 1.0), (0.0, 0.0, NAN), (0.0, 0.0, INF),
                        (0.0, 0.0, -INF)):
        call((bad[0], bad[1], bad[2], 1.0, g0, g1, tol), f"invalid data {g0} {g1} {tol}", None)
    for v, L in (([0.0, 1e300, -1e300], 1.0), ([0.0, 1.0, -1.0, 1e200], 1e100),
                 ([1.7976931348623157e308], 1.0), ([0.0, 0.0, 0.0, 1e300], 1e10)):
        call(([2.0], v, grid(L, 2), L, 0.0, 0.0, 1.0), f"large {v} on [0, {L}]", None)
    # Inputs near each threshold of ModerateInput, on both sides: the residual's magnitude, the
    # candidate's magnitude, L, and the boundary values.
    for e in (434, 437, 438, 440):
        call(([], [0.0, 0.0, 2.0 ** e], grid(1.0, 4), 1.0, 0.0, 0.0, 2.0 ** 1000),
             f"residual magnitude near 2^{e + 3}", None)
    for e in (797, 799, 800, 900):
        call(([], [2.0 ** e], grid(1.0, 2), 1.0, 2.0 ** e, 2.0 ** e, 1.0),
             f"candidate magnitude 2^{e}", None)
    for L in (2.0 ** 99, 2.0 ** 100, 2.0 ** 101, 2.0 ** 200):
        call(([1.0], [0.0, 1.0], grid(L, 8), L, 0.0, L, 2.0 ** 1000), f"L = {L}", None)
    for g in (2.0 ** 799, 2.0 ** 800, 2.0 ** 801, 2.0 ** 1000):
        call(([], [], grid(1.0, 2), 1.0, g, -g, 2.0 ** 1020), f"boundary values {g}", None)
    call(([], [], [-0.0, 1.0], 1.0, -0.0, 0.0, 0.0), "zero polynomials, signed zeros", None)
    call(([], [], [0.0, 1e160], 1e160, 0.0, 0.0, 1.0), "zero problem on [0, 1e160]", None)
    call(([5e-324], [5e-324, 0.0, -5e-324], grid(1.0, 2), 1.0, 0.0, 0.0, 1.0), "subnormal", None)
    call(([2.0], scaled(0.125), [0.0, 0.5, 0.5, 1.0], 1.0, 0.0, 0.0, 0.0313), "zero-width cell",
         None)

    outputs = session.run()
    stats: dict[int, int] = {}
    example_rows, missed_rows, solver_rows, shift_rows = [], [], [], []
    for k, case, label, group in jobs:
        s, b, e, d = (int(w) for w in outputs[k].split())
        report = corrupt(fault, case, (s, unbits(b), unbits(e), unbits(d)))
        res = check(case, report, label, stats)
        if res is None or group is None:
            continue
        bq, emax, eq, rmax = res
        kind, p, n = group
        if kind == "example" and case[6] != abs(case[1][1] - 1.0) / 4:
            continue
        row = (p, n, report[0], report[1], float(emax), report[2], float(rmax))
        {"example": example_rows, "missed": missed_rows, "solver": solver_rows,
         "shift": shift_rows}[kind].append(row)

    print(f"{len(session.calls)} calls in {session.seconds:.1f} s")
    moderate_count = stats.pop("moderate", 0)
    ratios = {k: sorted(stats.pop(k, [])) for k in ("eps ratios", "delta ratios")}
    outside = {k.split()[1]: stats.pop(k) for k in [k for k in stats if isinstance(k, str)]}
    print("statuses:", dict(sorted(stats.items())))
    print(f"valid inputs that meet ModerateInput: {moderate_count}; statuses of the other valid "
          f"inputs: {dict(sorted(outside.items()))}")
    for name, word in (("eps ratios", "residualCeiling / eps"),
                       ("delta ratios", "boundaryCeiling / delta")):
        r = ratios[name]
        if r:
            print(f"{word} on moderate input: {len(r)} reports, least {sci(r[0])}, median "
                  f"{sci(r[len(r) // 2])}, largest {sci(r[-1])}")
    for title, rows in (("scaled solution: q, cells, status, bound, exact error, eps, max |r|",
                         example_rows),
                        ("constant shift: c, cells, status, bound, exact error, eps, max |r|",
                         shift_rows),
                        ("residual zero at the nodes 0, 1/2, 1: -, cells, status, bound, "
                         "exact error, eps, max |r|", missed_rows),
                        ("collocation candidates: degree, cells, status, bound, exact error, "
                         "eps, max |r|", solver_rows)):
        print(title)
        for p, n, s, b, emax, e, rmax in rows:
            print(f"  {p}, {n}, {s}, {b:.6g}, {emax:.6g}, {e:.6g}, {rmax:.6g}")
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
