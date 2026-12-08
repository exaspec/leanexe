# /// script
# requires-python = ">=3.12"
# ///
"""The cell module against exact rational arithmetic.

Calls the exports of build/verified/libcells.wasm in the Wasmtime host and checks each result
with Python's fractions, which read every binary64 word as its exact value.  The statuses must
follow the conditions of Library/Numerics/Interval/Cells/Spec.lean, which this file transcribes:
1 exactly for invalid input, 2 exactly for a valid input with an invalid query, 0 whenever the
input is moderate.  An accepted cell interval must hold [lo - M h, hi + M h] and lie within the
allowance `slack` of it (`Near`); an accepted region bound must be ordered, contain the exact
range of the test function on the query, and have each end within `slack` of the exact bound of a
selected cell; an accepted spread must be finite, at least hi - lo + 2 M h of every cell, and
within the allowances of cellBounds and one upward rounding of that width for some cell.  The test functions are polynomials with dyadic coefficients and rational critical
points, whose ranges are exact, and sinusoids, whose values come from Taylor series with Lagrange
remainders and from Machin's formula for pi.  The aliasing example (Hsiang, George, and
Anandkumar, arXiv:2611.09038v1, Section 1) compares sin(2 pi t) and its perturbation
(1/10)(1 - cos(16 pi t)) on 8 cells.  Prints the widths of
the enclosures against the exact ranges, the statuses of random inputs, and the aliasing table.
With --fault NAME the results are corrupted before the checks, by a region bound widened by 1
(wide), cell intervals without the slope term (drop), status 1 in place of 2 (status), the
absolute value of slope (slope), or a spread halved (spread), and the run succeeds only when the
checks detect the fault.
Usage: uv run tests/cells/check.py [--jobs N] HOST MODULE [--fault NAME].  It runs N calls at a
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


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def down(q: Q) -> float:
    f = float(q)
    return math.nextafter(f, -INF) if Q(f) > q else f


def up(q: Q) -> float:
    f = float(q)
    return math.nextafter(f, INF) if Q(f) < q else f


# Rigorous enclosures of pi, sin, and cos.

def arctan_inv(n: int, terms: int) -> tuple[Q, Q]:
    """arctan(1/n) between two partial sums of its alternating series."""
    s, lo, hi = Q(0), None, None
    for k in range(terms):
        s += Q((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
        if k % 2 == 0:
            hi = s
        else:
            lo = s
    return lo, hi


A_LO, A_HI = arctan_inv(5, 40)
B_LO, B_HI = arctan_inv(239, 20)
PI_LO, PI_HI = 16 * A_LO - 4 * B_HI, 16 * A_HI - 4 * B_LO


def taylor(x: Q, odd: bool) -> tuple[Q, Q]:
    """sin x (odd) or cos x between the Taylor polynomial and its Lagrange remainder."""
    terms = 40 + 2 * math.ceil(abs(x))
    s, term, k = Q(0), (x if odd else Q(1)), (1 if odd else 0)
    for i in range(terms):
        s += term
        term = -term * x * x / ((k + 1) * (k + 2))
        k += 2
    r = abs(x) ** k / math.factorial(k)
    return s - r, s + r


def sin_range(u1: Q, u2: Q) -> tuple[Q, Q]:
    """An enclosure of sin u for every u of [u1, u2], from the value at u1 and the slope 1."""
    lo, hi = taylor(u1, True)
    return lo - (u2 - u1), hi + (u2 - u1)


def cos_range(u1: Q, u2: Q) -> tuple[Q, Q]:
    lo, hi = taylor(u1, False)
    return lo - (u2 - u1), hi + (u2 - u1)


def two_pi_times(t: Q) -> tuple[Q, Q]:
    return (2 * PI_LO * t, 2 * PI_HI * t) if t >= 0 else (2 * PI_HI * t, 2 * PI_LO * t)


# The conditions of Spec.lean.

def val(w: float) -> Q:
    return Q(w)


def finite(w: float) -> bool:
    return math.isfinite(w)


def valid(x, lo, hi, m) -> bool:
    n = len(lo)
    if n == 0 or len(x) != n + 1 or len(hi) != n or len(m) != n:
        return False
    if not all(finite(w) for w in x + lo + hi + m):
        return False
    return all(val(x[i]) <= val(x[i + 1]) and val(lo[i]) <= val(hi[i]) and val(m[i]) >= 0
               for i in range(n))


def query_ok(x, n, a, b) -> bool:
    return (finite(a) and finite(b) and val(x[0]) <= val(a) <= val(b) <= val(x[n]))


def moderate(x, lo, hi, m) -> bool:
    return (all(abs(val(w)) <= 2 ** 440 for w in x) and all(val(w) <= 2 ** 440 for w in m)
            and all(abs(val(w)) <= 2 ** 890 for w in lo + hi))


def slack(v: Q, s: Q, d: Q) -> Q:
    return (abs(v) + s * d) / 2 ** 49 + (s + 1) / Q(2) ** 1072


def near(L: float, U: float, l: Q, u: Q, s: Q, d: Q) -> bool:
    if not (finite(L) and finite(U)):
        return False
    vL, vU = val(L), val(U)
    return (l - s * d - slack(l, s, d) <= vL <= l - s * d and
            u + s * d <= vU <= u + s * d + slack(u, s, d))


def selected(x, n, i, a: Q, b: Q) -> bool:
    return val(x[i]) <= b and (a < val(x[i + 1]) or i + 1 == n)


class Session:
    """Calls of the module's exports with the host's `call` mode, `jobs` at a time, on the module
    that the host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def add(self, name: str, kind: str, args: list[str]) -> int:
        self.calls.append([self.host, "call", self.module, name, kind] + args)
        return len(self.calls) - 1

    def run(self, fault: str | None = None) -> list[str]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return corrupt(fault, command[3], command[5:], out) if fault else out
        start = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.seconds = time.monotonic() - start
        return out


def corrupt(fault: str, name: str, args: list[str], out: str) -> str:
    """The output of a call with the seeded fault `fault`."""
    lines = out.splitlines()
    if fault == "wide" and name == "regionBound" and lines[0] == "0":
        lines[2] = str(bits(unbits(int(lines[2])) + 1.0))
    elif fault == "drop" and name == "cellBounds" and lines[0] == "0":
        lines[1] = "[" + ", ".join(args[1].split(":", 1)[1].split(",")) + "]"
    elif fault == "status" and name == "regionBound" and lines[0] == "2":
        lines[0] = "1"
    elif fault == "slope" and name == "slope":
        lines[0] = str(bits(abs(unbits(int(lines[0])))))
    elif fault == "spread" and name == "spread" and lines[0] == "0":
        lines[1] = str(bits(unbits(int(lines[1])) / 2))
    return "\n".join(lines) + "\n"


def arr(xs: list[float]) -> str:
    return "array-u64:" + ",".join(str(bits(w)) for w in xs)


def f64(w: float) -> str:
    return f"f64:{bits(w)}"


def parse_array(line: str) -> list[float]:
    inner = line.strip()[1:-1]
    return [unbits(int(w)) for w in inner.split(",")] if inner.strip() else []


def parse_cells(out: str) -> tuple[int, list[float], list[float]]:
    lines = out.splitlines()
    return int(lines[0]), parse_array(lines[1]), parse_array(lines[2])


def parse_bound(out: str) -> tuple[int, float, float]:
    s, lo, hi = (int(w) for w in out.split())
    return s, unbits(lo), unbits(hi)


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def check_cells(x, lo, hi, m, result, label: str) -> None:
    status, L, U = result
    n = len(lo)
    ok_input = valid(x, lo, hi, m)
    if status not in (0, 1, 3) or (status == 1) != (not ok_input):
        fail(f"{label}: cellBounds status {status}, valid {ok_input}")
        return
    if ok_input and moderate(x, lo, hi, m) and status != 0:
        fail(f"{label}: cellBounds status {status} on moderate input")
    if status == 0:
        if len(L) != n or len(U) != n:
            fail(f"{label}: cellBounds sizes {len(L)} {len(U)} for {n} cells")
            return
        for i in range(n):
            d = val(x[i + 1]) - val(x[i])
            if not near(L[i], U[i], val(lo[i]), val(hi[i]), val(m[i]), d):
                fail(f"{label}: cell {i} [{L[i]!r}, {U[i]!r}] not near the exact bound")


def cell_spread(x, lo, hi, m, i: int) -> Q:
    return val(hi[i]) - val(lo[i]) + 2 * val(m[i]) * (val(x[i + 1]) - val(x[i]))


def check_spread(x, lo, hi, m, result, label: str) -> None:
    status, w = result
    n = len(lo)
    ok_input = valid(x, lo, hi, m)
    if status not in (0, 1, 3) or (status == 1) != (not ok_input):
        fail(f"{label}: spread status {status}, valid {ok_input}")
        return
    if ok_input and moderate(x, lo, hi, m) and status != 0:
        fail(f"{label}: spread status {status} on moderate input")
    if status == 0:
        if not finite(w):
            fail(f"{label}: spread {w!r} not finite")
            return
        if any(val(w) < cell_spread(x, lo, hi, m, i) for i in range(n)):
            fail(f"{label}: spread {w!r} below the width of a cell's exact bound")
        def bound(i: int) -> Q:
            d = val(x[i + 1]) - val(x[i])
            return ((cell_spread(x, lo, hi, m, i) + slack(val(lo[i]), val(m[i]), d) +
                     slack(val(hi[i]), val(m[i]), d)) * (1 + Q(1, 2 ** 51)) + Q(1, 2 ** 1074))
        if not any(val(w) <= bound(i) for i in range(n)):
            fail(f"{label}: spread {w!r} beyond the allowance of every cell")


def check_bound(x, lo, hi, m, a, b, result, label: str) -> None:
    status, L, U = result
    n = len(lo)
    ok_input = valid(x, lo, hi, m)
    ok_query = ok_input and query_ok(x, n, a, b)
    if status not in (0, 1, 2, 3) or (status == 1) != (not ok_input) or \
            (status == 2) != (ok_input and not ok_query):
        fail(f"{label}: regionBound status {status}, valid {ok_input}, query {ok_query}")
        return
    if ok_query and moderate(x, lo, hi, m) and status != 0:
        fail(f"{label}: regionBound status {status} on a moderate valid query")
    if status != 0:
        return
    if not (finite(L) and finite(U) and val(L) <= val(U)):
        fail(f"{label}: regionBound [{L!r}, {U!r}] not finite and ordered")
        return
    va, vb = val(a), val(b)
    lows, highs = [], []
    for i in range(n):
        if selected(x, n, i, va, vb):
            d = min(vb, val(x[i + 1])) - val(x[i])
            s = val(m[i])
            lows.append(val(lo[i]) - s * d - slack(val(lo[i]), s, d))
            highs.append(val(hi[i]) + s * d + slack(val(hi[i]), s, d))
            if not (val(L) <= val(lo[i]) - s * d and val(hi[i]) + s * d <= val(U)):
                fail(f"{label}: regionBound does not contain the symmetric bound of selected "
                     f"cell {i}")
    if not lows or val(L) < min(lows) or val(U) > max(highs):
        fail(f"{label}: regionBound [{L!r}, {U!r}] beyond the allowance of every selected cell")


# Test functions.

class Poly:
    """A polynomial with rational coefficients, constant term first, and the rational roots of its
    derivative, which give its exact range on an interval."""

    def __init__(self, name: str, coeffs: list[Q], critical: list[Q]):
        self.name, self.c, self.critical = name, coeffs, critical
        self.d = [k * c for k, c in enumerate(coeffs)][1:]

    def at(self, t: Q) -> Q:
        s = Q(0)
        for c in reversed(self.c):
            s = s * t + c
        return s

    def deriv_bound(self, a: Q, b: Q) -> Q:
        """An upper bound of |p'| on [a, b] by interval Horner in exact arithmetic."""
        lo, hi = Q(0), Q(0)
        for c in reversed(self.d):
            ps = [lo * a, lo * b, hi * a, hi * b]
            lo, hi = min(ps) + c, max(ps) + c
        return max(abs(lo), abs(hi))

    def range(self, a: Q, b: Q) -> tuple[Q, Q]:
        vs = [self.at(t) for t in [a, b] + [t for t in self.critical if a < t < b]]
        return min(vs), max(vs)


POLYS = [
    Poly("t^3 - 3t/4 on [-1, 1]", [Q(0), Q(-3, 4), Q(0), Q(1)], [Q(-1, 2), Q(1, 2)]),
    Poly("t - t^2 on [0, 1]", [Q(0), Q(1), Q(-1)], [Q(1, 2)]),
    Poly("t^4 - 2t^2 on [-2, 2]", [Q(0), Q(0), Q(-2), Q(0), Q(1)], [Q(-1), Q(0), Q(1)]),
]
DOMAINS = [(Q(-1), Q(1)), (Q(0), Q(1)), (Q(-2), Q(2))]


def poly_certificate(p: Poly, a: Q, b: Q, n: int):
    xs = [a + (b - a) * k / n for k in range(n + 1)]
    x = [float(t) for t in xs]
    lo = [down(p.at(t)) for t in xs[:-1]]
    hi = [up(p.at(t)) for t in xs[:-1]]
    m = [up(p.deriv_bound(xs[i], xs[i + 1])) for i in range(n)]
    return x, lo, hi, m


def sin_certificate(w: int, a: Q, b: Q, n: int):
    """The certificate of sin(w t) on n cells: outward node values, slope bound w."""
    xs = [a + (b - a) * k / n for k in range(n + 1)]
    x = [float(t) for t in xs]
    vals = [taylor(w * t, True) for t in xs[:-1]]
    return x, [down(v[0]) for v in vals], [up(v[1]) for v in vals], [float(w)] * n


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

    def cells(x, lo, hi, m, label, extra=None):
        k = session.add("cellBounds", "list:i64,array-u64,array-u64", [arr(x), arr(lo), arr(hi), arr(m)])
        jobs.append(("cells", k, (x, lo, hi, m), label, extra))
        k = session.add("spread", "list:i64,f64", [arr(x), arr(lo), arr(hi), arr(m)])
        jobs.append(("spread", k, (x, lo, hi, m), label, extra))

    def bound(x, lo, hi, m, a, b, label, extra=None):
        k = session.add("regionBound", "list:i64,f64,f64",
                        [arr(x), arr(lo), arr(hi), arr(m), f64(a), f64(b)])
        jobs.append(("bound", k, (x, lo, hi, m, a, b), label, extra))

    # Polynomials: the domain, every cell, inner nodes, the ends, and parts across nodes.
    for p, (a, b) in zip(POLYS, DOMAINS):
        for n in (8, 32, 128):
            x, lo, hi, m = poly_certificate(p, a, b, n)
            cells(x, lo, hi, m, f"{p.name}, {n} cells", ("poly", p))
            queries = [(x[0], x[-1]), (x[0], x[0]), (x[-1], x[-1]), (x[n // 2], x[n // 2])]
            queries += [(x[i], x[i + 1]) for i in range(0, n, max(1, n // 8))]
            queries += [(x[1], x[n - 2])]
            for qa, qb in queries:
                bound(x, lo, hi, m, qa, qb, f"{p.name}, {n} cells, [{qa}, {qb}]", ("poly", p))

    # Sinusoids sin(3t) on [0, 1] and sin(t) on [0, 3], with the maximum at pi/6 and pi/2.
    for w, (a, b) in ((3, (Q(0), Q(1))), (1, (Q(0), Q(3)))):
        for n in (8, 32, 128):
            x, lo, hi, m = sin_certificate(w, a, b, n)
            cells(x, lo, hi, m, f"sin({w}t), {n} cells", ("sin", w))
            for qa, qb in [(x[0], x[-1]), (x[-1], x[-1]), (x[n // 3], x[2 * n // 3])]:
                bound(x, lo, hi, m, qa, qb, f"sin({w}t), {n} cells, [{qa}, {qb}]", ("sin", w))

    # The aliasing example: sin(2 pi t) and sin(2 pi t) + (1/10)(1 - cos(16 pi t)) on 8 cells.
    n = 8
    xs = [Q(k, n) for k in range(n + 1)]
    x = [float(t) for t in xs]
    node = [sin_range(*two_pi_times(t)) for t in xs[:-1]]
    lo_a, hi_a = [down(v[0]) for v in node], [up(v[1]) for v in node]
    slopes = {"0 (samples only)": 0.0, "2 pi (sin alone)": up(2 * PI_HI),
              "3.6 pi (with the perturbation)": up(Q(36, 10) * PI_HI)}
    midpoints = [Q(2 * k + 1, 2 * n) for k in range(n)]
    for name, s in slopes.items():
        for q in midpoints:
            bound(x, lo_a, hi_a, [s] * n, float(q), float(q), f"aliasing M = {name}, t = {q}",
                  ("alias", name, q))

    # Edge cases: wrong order, sizes, empty input, nonfinite data, signed zeros, subnormals,
    # zero-width cells, overflow, and invalid queries.
    edge = [
        ([0.0, 1.0, 0.5], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
        ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0], [1.0, 1.0]),
        ([0.0, 0.5], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
        ([0.0], [], [], []),
        ([], [], [], []),
        ([0.0, float("nan"), 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
        ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, -1.0]),
        ([0.0, 0.5, 1.0], [0.0, 1.0], [0.0, 0.5], [1.0, 1.0]),
        ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [-0.0, 0.0]),
        ([-0.0, 0.0, 1.0], [-0.0, 0.0], [0.0, -0.0], [0.0, 2.0]),
        ([0.0, 0.0, 0.0, 1.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [5.0, 5.0, 1.0]),
        ([0.0, 5e-324, 1e-323], [5e-324, 0.0], [5e-324, 5e-324], [1.0, 0.5]),
        ([-1e300, 1e300], [0.0], [0.0], [1e300]),
        ([0.0, 1.0], [-1.7976931348623157e308], [1.7976931348623157e308], [1.0]),
        ([0.0, 1.0], [2.0 ** 900], [2.0 ** 900], [0.0]),
        ([-2.0 ** 440, 2.0 ** 440], [-2.0 ** 890], [2.0 ** 890], [2.0 ** 440]),
    ]
    for x, lo, hi, m in edge:
        cells(x, lo, hi, m, f"edge {x} {lo} {hi} {m}")
        ends = [x[0], x[-1]] if x else [0.0, 1.0]
        for qa, qb in [(ends[0], ends[1]), (ends[1], ends[1]), (ends[1], ends[0]), (-0.0, 0.0),
                       (ends[0] - 1.0, ends[0]), (float("nan"), ends[1]), (ends[0], INF)]:
            bound(x, lo, hi, m, qa, qb, f"edge {x} {lo} {hi} {m} [{qa}, {qb}]")

    # Random meshes of dyadic data, with degenerate and unordered cells, and random queries.
    rng = random.Random(20261204)
    for trial in range(300):
        n = rng.randint(1, 12)
        steps = [rng.choice([0, 1, 2, 3, 8]) * 2.0 ** rng.randint(-6, 3) for _ in range(n)]
        if rng.random() < 0.05:
            steps[rng.randrange(n)] = -1.0
        x = [rng.randint(-64, 64) / 8.0]
        for h in steps:
            x.append(x[-1] + h)
        lo = [rng.randint(-512, 512) / 16.0 for _ in range(n)]
        hi = [v + rng.choice([0, 1, 5]) / 4.0 for v in lo]
        m = [rng.choice([0.0, 0.5, 1.0, 3.0, 1e3]) for _ in range(n)]
        cells(x, lo, hi, m, f"random {trial}")
        for _ in range(4):
            t1, t2 = sorted(rng.uniform(x[0] - 1, x[-1] + 1) for _ in range(2))
            if rng.random() < 0.5:
                t1 = t2 = rng.choice(x)
            bound(x, lo, hi, m, t1, t2, f"random {trial} [{t1}, {t2}]")

    # slope: max(-lo, hi) for an accepted interval with finite ordered ends, -1 otherwise.
    slope_cases = [(0, -2.0, 1.0), (0, 1.0, 3.0), (0, -3.0, -1.0), (0, -0.0, 0.0), (1, -2.0, 1.0),
                   (0, 5e-324, 1e-323), (0, -1.7976931348623157e308, 1.0), (0, INF, 5.0),
                   (0, -INF, 5.0), (0, float("nan"), 5.0), (0, 5.0, 3.0), (2, 0.0, 1.0)]
    slope_jobs = [(c, session.add("slope", "f64", [f"i64:{c[0]}", f64(c[1]), f64(c[2])]))
                  for c in slope_cases]

    outputs = session.run(fault)

    widths: dict[str, list[tuple[int, Q, Q]]] = {}
    alias: dict[str, list[str]] = {}
    statuses = {"cells": {}, "bound": {}, "spread": {}}
    spreads: list[tuple[str, int, Q, Q]] = []
    for kind, k, data, label, extra in jobs:
        out = outputs[k]
        if kind == "cells":
            x, lo, hi, m = data
            result = parse_cells(out)
            statuses["cells"][result[0]] = statuses["cells"].get(result[0], 0) + 1
            check_cells(x, lo, hi, m, result, label)
        elif kind == "spread":
            x, lo, hi, m = data
            st, w = (int(v) for v in out.split())
            result = (st, unbits(w))
            statuses["spread"][st] = statuses["spread"].get(st, 0) + 1
            check_spread(x, lo, hi, m, result, label)
            if extra and extra[0] in ("poly", "sin") and st == 0:
                exact = max(cell_spread(x, lo, hi, m, i) for i in range(len(lo)))
                spreads.append((label, len(lo), val(result[1]), exact))
        else:
            x, lo, hi, m, a, b = data
            result = parse_bound(out)
            statuses["bound"][result[0]] = statuses["bound"].get(result[0], 0) + 1
            check_bound(x, lo, hi, m, a, b, result, label)
            status, L, U = result
            if extra and extra[0] == "poly" and status == 0:
                p = extra[1]
                rlo, rhi = p.range(val(a), val(b))
                if not (val(L) <= rlo and rhi <= val(U)):
                    fail(f"{label}: [{L!r}, {U!r}] does not contain the range [{rlo}, {rhi}]")
                if a == x[0] and b == x[-1]:
                    widths.setdefault(p.name, []).append((len(lo), val(U) - val(L), rhi - rlo))
            elif extra and extra[0] == "sin" and status == 0:
                w = extra[1]
                ts = [val(a) + (val(b) - val(a)) * j / 64 for j in range(65)]
                for t in ts:
                    slo, shi = taylor(w * t, True)
                    if not (val(L) <= slo and shi <= val(U)):
                        fail(f"{label}: sin({w}t) at {t} outside [{L!r}, {U!r}]")
                top_lo, top_hi = PI_LO / (2 * w), PI_HI / (2 * w)
                if val(a) <= top_lo and top_hi <= val(b) and val(U) < 1:
                    fail(f"{label}: upper end {U!r} below the maximum 1")
                if a == x[0] and b == x[-1]:
                    widths.setdefault(f"sin({w}t)", []).append((len(lo), val(U) - val(L), Q(1)))
            elif extra and extra[0] == "alias":
                _, name, q = extra
                u1, u2 = two_pi_times(q)
                f_lo, f_hi = sin_range(u1, u2)
                c_lo, c_hi = cos_range(8 * u1, 8 * u2)
                g_lo = f_lo + Q(1, 10) * (1 - c_hi)
                g_hi = f_hi + Q(1, 10) * (1 - c_lo)

                def inside(v_lo: Q, v_hi: Q) -> str:
                    if val(L) <= v_lo and v_hi <= val(U):
                        return "in"
                    if v_hi < val(L) or val(U) < v_lo:
                        return "out"
                    return "?"
                alias.setdefault(name, []).append(f"{inside(f_lo, f_hi)}/{inside(g_lo, g_hi)}")
                if name != "0 (samples only)" and inside(f_lo, f_hi) != "in":
                    fail(f"{label}: sin(2 pi t) outside [{L!r}, {U!r}]")
                if name.startswith("3.6") and inside(g_lo, g_hi) != "in":
                    fail(f"{label}: the perturbed function outside [{L!r}, {U!r}]")

    for (status, lo, hi), k in slope_jobs:
        s = unbits(int(outputs[k]))
        if not (status == 0 and finite(lo) and finite(hi) and val(lo) <= val(hi)):
            if s != -1.0:
                fail(f"slope ({status}, {lo!r}, {hi!r}) = {s!r}, not -1")
        elif not finite(s) or val(s) != max(-val(lo), val(hi)):
            fail(f"slope ({status}, {lo!r}, {hi!r}) = {s!r}")

    print(f"{len(session.calls)} calls in {session.seconds:.1f} s")
    print("statuses of cellBounds:", dict(sorted(statuses["cells"].items())))
    print("statuses of regionBound:", dict(sorted(statuses["bound"].items())))
    print("statuses of spread:", dict(sorted(statuses["spread"].items())))
    print("spread: certificate, cells, computed, exact max_i (hi - lo + 2 M h), relative excess")
    for label, cells_n, w, exact in spreads:
        print(f"  {label}: {float(w):.6g}, {float(exact):.6g}, {float((w - exact) / exact):.2e}")
    print("widths of the domain bound: function, cells, width, exact range, ratio")
    for name, rows in widths.items():
        for cells_n, width, exact in rows:
            print(f"  {name}, {cells_n}, {float(width):.6g}, {float(exact):.6g}, "
                  f"{float(width / exact):.3f}")
    print("aliasing at the midpoints (2k+1)/16, sin(2 pi t)/perturbed: in, out, or ? (undecided)")
    for name, cells_ in alias.items():
        print(f"  M = {name}: {' '.join(cells_)}")
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
