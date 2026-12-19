# /// script
# requires-python = ">=3.12"
# ///
"""The comparison checker against exact rational arithmetic.

Calls the export poissonCompare of build/verified/libpoissoncmp.wasm in the Wasmtime host and
checks each report against a transcription of CompareSpec of
Library/Numerics/Poisson/Comparison/Spec.lean.  The problem is -u'' = a on (0, 1) with zero
boundary values on the uniform grid of m cells, and each case gives enclosures of a and of v'' on
the cells, enclosures of v at the nodes, and proposals L and U at the nodes.

The transcription has two parts.  The checked calculation, the tests Accepted and Confirmed at the
interior nodes and the words E, R, and B, is computed again with Python's binary64 arithmetic,
whose operations round to nearest with ties to even, as WebAssembly's do; each outward-rounded
step moves the rounded result one binary64 number outward with math.nextafter and is rejected when
the result or the moved result is not finite.  The report's status, node, and words must equal
those that the partition of CompareSpec assigns.  The remaining clauses read every word as its
exact value with Python's fractions: status 1 exactly for arrays that are not Valid; on status 0
or 2, the comparison inequalities with h = 1/m, E at least every vHi_i - L_i and U_i - vLo_i, R at
least every dHi_j + aHi_j and -dLo_j - aLo_j, and B at least E + R / (8 m^2); 50 B <= 1 exactly on
status 0 and 50 B > 1 on status 2; and, for the cases with a known polynomial solution u and
candidate v, L_i <= u(i/m) <= U_i at the nodes and |v(t) - u(t)| <= B at 1025 rational points
of [0, 1].

Two further properties have no theorem and are checked as expectations of this implementation:
valid arrays whose words are at most 2^500 in magnitude get no status 3, and valid arrays whose
comparison inequalities hold with a margin of 2^-40 times the magnitudes of their terms get no
status 4.  They exclude a program that fails spuriously on such input.

The corpus: the forcing 2 with the candidate (1 + q) x (1 - x) and the proposals
(1 +- 2^-20) x (1 - x) on every mesh of 2^k cells for k from 0 to 10 and on meshes of 3, 5, 7,
100, and 1000 cells; random quadratic forcings with random polynomial candidates, enclosures on
the cells from the exact extremes, and proposals from the exact solution of the discrete systems
with a margin, rounded outward; the same with an interior proposal moved past the solution and with
a proposal past 0 at an end; candidates with nonzero boundary values; the two sides of the exact
threshold; scaled problems up to 2^1000; overflows, signed zeros, and subnormal words; and invalid
arrays of each kind.  With --fault NAME the reports are corrupted before the checks, by a bound
halved (bound), E divided by 4 (nodal), R divided by 4 (residual), status 0 in place of 2
(status), status 0 in place of 1 (valid), status 3 in place of 0 or 2 (accept), status 4 in place
of 0 (unconfirmed), or the node of a status 4 moved by one (node), and the run succeeds only when
the checks detect the fault.
Usage: uv run tests/poissoncmp/check.py [--jobs N] HOST MODULE [--fault NAME].  Fails on any
violated clause."""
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
TOL = 0.019999999999999997


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def fin(x: float) -> bool:
    return math.isfinite(x)


# The checked calculation in binary64.

def endpoint(up: bool, r: float):
    if not fin(r):
        return None
    n = math.nextafter(r, INF if up else -INF)
    return n if fin(n) else None


def out_add(up, a, b):
    return endpoint(up, a + b) if fin(a) and fin(b) else None


def out_sub(up, a, b):
    return endpoint(up, a - b) if fin(a) and fin(b) else None


def out_mul(up, a, b):
    return endpoint(up, a * b) if fin(a) and fin(b) else None


def out_div(up, a, b):
    return endpoint(up, a / b) if fin(a) and fin(b) and b != 0 else None


def fmin(a, b):
    return a if a <= b else b


def fmax(a, b):
    return b if a <= b else a


def point(x):
    return (x, x) if fin(x) else None


def join(lo, hi):
    return None if lo is None or hi is None else (lo, hi)


def iadd(a, b):
    if a is None or b is None:
        return None
    return join(out_add(False, a[0], b[0]), out_add(True, a[1], b[1]))


def isub(a, b):
    if a is None or b is None:
        return None
    return join(out_sub(False, a[0], b[1]), out_sub(True, a[1], b[0]))


def extreme(up, xs):
    if any(x is None for x in xs):
        return None
    p, q, r, s = xs
    return fmax(fmax(p, q), fmax(r, s)) if up else fmin(fmin(p, q), fmin(r, s))


def corners(op, up, a, b):
    return extreme(up, [op(up, a[0], b[0]), op(up, a[0], b[1]), op(up, a[1], b[0]),
                        op(up, a[1], b[1])])


def imul(a, b):
    if a is None or b is None:
        return None
    return join(corners(out_mul, False, a, b), corners(out_mul, True, a, b))


def idiv(a, b):
    if a is None or b is None or not (0 < b[0] or b[1] < 0):
        return None
    return join(corners(out_div, False, a, b), corners(out_div, True, a, b))


def grid_factor(m, c):
    return idiv(point(c), imul(point(float(m)), point(float(m))))


def second_diff(xs, i):
    return isub(isub(iadd(point(xs[i]), point(xs[i])), point(xs[i - 1])), point(xs[i + 1]))


def right_side(c, g, i):
    return imul(c, iadd(point(g[i - 1]), point(g[i])))


def node_test(case, c, i):
    aLo, aHi, dLo, dHi, vLo, vHi, lo, up = case
    du, ru = second_diff(up, i), right_side(c, aHi, i)
    dl, rl = second_diff(lo, i), right_side(c, aLo, i)
    if None in (du, ru, dl, rl):
        return 3
    return 0 if ru[1] <= du[0] and dl[1] <= rl[0] else 4


def words(case):
    aLo, aHi, dLo, dHi, vLo, vHi, lo, up = case
    e = 0.0
    for i in range(len(vLo)):
        p, q = out_sub(True, vHi[i], lo[i]), out_sub(True, up[i], vLo[i])
        if e is None or p is None or q is None:
            e = None
            break
        e = fmax(e, fmax(p, q))
    r = 0.0
    for j in range(len(aLo)):
        p, q = out_add(True, dHi[j], aHi[j]), out_add(True, -dLo[j], -aLo[j])
        if r is None or p is None or q is None:
            r = None
            break
        r = fmax(r, fmax(p, q))
    if e is None or r is None:
        return None
    c = grid_factor(len(aLo), 0.125)
    if c is None:
        return None
    p = out_mul(True, r, c[1])
    b = out_add(True, e, p) if p is not None else None
    return None if b is None else (b, e, r)


def expected(case):
    """The report that the partition of CompareSpec assigns: (status, node, B, E, R)."""
    if not valid(case):
        return (1, 0, 0.0, 0.0, 0.0)
    m = len(case[0])
    c = grid_factor(m, 0.5)
    for i in range(1, m):
        t = node_test(case, c, i)
        if t != 0:
            return (t, i, 0.0, 0.0, 0.0)
    w = words(case)
    if w is None:
        return (3, 0, 0.0, 0.0, 0.0)
    b, e, r = w
    return (0 if b <= TOL else 2, 0, b, e, r)


# The exact clauses.

def valid(case) -> bool:
    aLo, aHi, dLo, dHi, vLo, vHi, lo, up = case
    m = len(aLo)
    if not (1 <= m < 2 ** 53 and len(aHi) == len(dLo) == len(dHi) == m and
            len(vLo) == len(vHi) == len(lo) == len(up) == m + 1):
        return False
    if not all(fin(x) for xs in case for x in xs):
        return False
    if not all(Q(aLo[j]) <= Q(aHi[j]) and Q(dLo[j]) <= Q(dHi[j]) for j in range(m)):
        return False
    if not all(Q(vLo[i]) <= Q(vHi[i]) and Q(lo[i]) <= Q(up[i]) for i in range(m + 1)):
        return False
    return Q(lo[0]) <= 0 <= Q(up[0]) and Q(lo[m]) <= 0 <= Q(up[m])


def comparisons(case):
    aLo, aHi, dLo, dHi, vLo, vHi, lo, up = case
    m = len(aLo)
    h2 = Q(1, m * m)
    out = []
    for i in range(1, m):
        upper = 2 * Q(up[i]) - Q(up[i - 1]) - Q(up[i + 1]) - h2 / 2 * (Q(aHi[i - 1]) + Q(aHi[i]))
        lower = h2 / 2 * (Q(aLo[i - 1]) + Q(aLo[i])) - (2 * Q(lo[i]) - Q(lo[i - 1]) - Q(lo[i + 1]))
        su = 2 * abs(Q(up[i])) + abs(Q(up[i - 1])) + abs(Q(up[i + 1])) + \
            h2 / 2 * (abs(Q(aHi[i - 1])) + abs(Q(aHi[i])))
        sl = 2 * abs(Q(lo[i])) + abs(Q(lo[i - 1])) + abs(Q(lo[i + 1])) + \
            h2 / 2 * (abs(Q(aLo[i - 1])) + abs(Q(aLo[i])))
        out.append((upper, su, lower, sl))
    return out


def poly(c, t):
    s = Q(0)
    for x in reversed(c):
        s = s * t + x
    return s


def check(case, report, known, counts):
    """The violated clauses of the report for the case, as a list of messages."""
    bad = []
    s, node, b, e, r = report
    aLo, aHi, dLo, dHi, vLo, vHi, lo, up = case
    m = len(aLo)
    ok = valid(case)
    if s not in (0, 1, 2, 3, 4):
        bad.append(f"status {s}")
    if (s == 1) != (not ok):
        bad.append(f"status {s} for {'valid' if ok else 'invalid'} arrays")
    exp = expected(case)
    if (s, node) != exp[:2] or any(bits(x) != bits(y) for x, y in zip((b, e, r), exp[2:])):
        bad.append(f"report {(s, node, b, e, r)} differs from the partition's {exp}")
    if s in (1, 3, 4) and (b, e, r) != (0.0, 0.0, 0.0):
        bad.append("nonzero words on a failure status")
    if not ok:
        return bad
    if s in (0, 2):
        if not (fin(b) and fin(e) and fin(r)):
            bad.append("nonfinite word")
            return bad
        B, E, R = Q(b), Q(e), Q(r)
        for k, (upper, _, lower, _) in enumerate(comparisons(case), start=1):
            if upper < 0 or lower < 0:
                bad.append(f"comparison inequality fails at node {k}")
        for i in range(m + 1):
            if Q(vHi[i]) - Q(lo[i]) > E or Q(up[i]) - Q(vLo[i]) > E:
                bad.append(f"E below the nodal term at node {i}")
                break
        for j in range(m):
            if Q(dHi[j]) + Q(aHi[j]) > R or -Q(dLo[j]) - Q(aLo[j]) > R:
                bad.append(f"R below the residual term on cell {j}")
                break
        if E + R / (8 * m * m) > B:
            bad.append("B below E + R / (8 m^2)")
        if (s == 0) != (50 * B <= 1):
            bad.append(f"status {s} with 50 B - 1 = {float(50 * B - 1):.3g}")
        if known is not None:
            u, v = known
            for i in range(m + 1):
                x = Q(i, m)
                if not (Q(lo[i]) <= poly(u, x) <= Q(up[i])):
                    bad.append(f"proposals do not bracket the solution at node {i}")
                    break
            worst = max(abs(poly(v, Q(k, 1024)) - poly(u, Q(k, 1024))) for k in range(1025))
            if worst > B:
                bad.append(f"error {float(worst):.3g} above B {float(B):.3g}")
            counts["ratio"].append((float(worst / B) if B > 0 else 0.0))
    if all(abs(Q(x)) <= Q(2) ** 500 for xs in case for x in xs):
        counts["moderate"] += 1
        if s == 3:
            bad.append("status 3 for valid arrays within 2^500")
    margins = comparisons(case)
    if all(upper >= sc / 2 ** 40 and lower >= sl / 2 ** 40 for upper, sc, lower, sl in margins):
        counts["margin"] += 1
        if s == 4:
            bad.append("status 4 with every comparison holding with margin 2^-40")
    return bad


# The corpus.

def down(x: Q) -> float:
    f = float(x)
    return f if Q(f) <= x else math.nextafter(f, -INF)


def up_(x: Q) -> float:
    f = float(x)
    return f if Q(f) >= x else math.nextafter(f, INF)


def quad_range(c, p, q):
    """The least and largest values of the polynomial c of degree at most 2 on [p, q]."""
    vals = [poly(c, p), poly(c, q)]
    if len(c) == 3 and c[2] != 0:
        t = -c[1] / (2 * c[2])
        if p < t < q:
            vals.append(poly(c, t))
    return min(vals), max(vals)


def solve(m, rhs):
    """The solution of 2 U_i - U_{i-1} - U_{i+1} = rhs_i, i = 1 .. m-1, U_0 = U_m = 0."""
    n = m - 1
    if n == 0:
        return [Q(0), Q(0)]
    b, d = [Q(2)] * n, list(rhs)
    for i in range(1, n):
        w = Q(-1) / b[i - 1]
        b[i] -= w * -1
        d[i] -= w * d[i - 1]
    x = [Q(0)] * n
    x[-1] = d[-1] / b[-1]
    for i in range(n - 2, -1, -1):
        x[i] = (d[i] + x[i + 1]) / b[i]
    return [Q(0)] + x + [Q(0)]


def problem(m, a, p, margin=Q(1, 2 ** 20)):
    """The case for the forcing a (coefficients, degree at most 2), the candidate u + p with p of
    degree at most 2 (coefficients), the exact solution u, enclosures rounded outward, and the
    proposals from the discrete systems with a margin.  Returns (case, (u, v))."""
    a = [Q(x) for x in a] + [Q(0)] * (3 - len(a))
    p = [Q(x) for x in p] + [Q(0)] * (3 - len(p))
    # u'' = -a, u(0) = u(1) = 0: u = -A2 + x A2(1) with A2 = a0 x^2/2 + a1 x^3/6 + a2 x^4/12.
    A2 = [Q(0), Q(0), a[0] / 2, a[1] / 6, a[2] / 12]
    u = [-x for x in A2]
    u[1] += poly(A2, Q(1))
    v = [u[i] + (p[i] if i < 3 else 0) for i in range(5)]
    vdd = [-a[0] + 2 * p[2], -a[1], -a[2]]
    xs = [Q(i, m) for i in range(m + 1)]
    ar = [quad_range(a, xs[j], xs[j + 1]) for j in range(m)]
    dr = [quad_range(vdd, xs[j], xs[j + 1]) for j in range(m)]
    aLo = [down(lo) for lo, _ in ar]
    aHi = [up_(hi) for _, hi in ar]
    dLo = [down(lo) for lo, _ in dr]
    dHi = [up_(hi) for _, hi in dr]
    vLo = [down(poly(v, x)) for x in xs]
    vHi = [up_(poly(v, x)) for x in xs]
    h2 = Q(1, m * m)
    scale = 1 + max(abs(Q(x)) for x in aHi + aLo)
    mu = margin * h2 * scale
    U = solve(m, [h2 / 2 * (Q(aHi[i - 1]) + Q(aHi[i])) + mu for i in range(1, m)])
    L = solve(m, [h2 / 2 * (Q(aLo[i - 1]) + Q(aLo[i])) - mu for i in range(1, m)])
    lo = [down(x) for x in L]
    up = [up_(x) for x in U]
    return (aLo, aHi, dLo, dHi, vLo, vHi, lo, up), (u, v)


def family(m, q, eta=Q(1, 2 ** 20)):
    xs = [Q(i, m) for i in range(m + 1)]
    u = [x * (1 - x) for x in xs]
    case = ([2.0] * m, [2.0] * m, [float(-2 * (1 + q))] * m, [float(-2 * (1 + q))] * m,
            [down((1 + q) * w) for w in u], [up_((1 + q) * w) for w in u],
            [down((1 - eta) * w) for w in u], [up_((1 + eta) * w) for w in u])
    return case, ([Q(0), Q(1), Q(-1)], [Q(0), 1 + q, -(1 + q)])


def replace(case, k, xs):
    c = list(case)
    c[k] = xs
    return tuple(c)


class Session:
    """Calls of poissonCompare with the host's `call` mode, `jobs` at a time, on the module that
    the host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def add(self, case) -> int:
        self.calls.append([self.host, "call", self.module, "poissonCompare",
                           "list:i64,i64,f64,f64,f64"] +
                          ["array-u64:" + ",".join(str(bits(w)) for w in xs) for xs in case])
        return len(self.calls) - 1

    def run(self) -> list[str]:
        def one(command):
            return subprocess.run(command, capture_output=True, text=True, check=True).stdout
        start = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.seconds = time.monotonic() - start
        return out


def corrupt(fault, case, report):
    s, node, b, e, r = report
    if fault == "bound" and s in (0, 2):
        return s, node, b / 2, e, r
    if fault == "nodal" and s in (0, 2) and e > 0:
        return s, node, b, e / 4, r
    if fault == "residual" and s in (0, 2) and r > 0:
        return s, node, b, e, r / 4
    if fault == "status" and s == 2:
        return 0, node, b, e, r
    if fault == "valid" and s == 1:
        return 0, node, b, e, r
    if fault == "accept" and s in (0, 2):
        return 3, 0, 0.0, 0.0, 0.0
    if fault == "unconfirmed" and s == 0:
        return 4, 1, 0.0, 0.0, 0.0
    if fault == "node" and s == 4:
        return s, node + 1, b, e, r
    return report


def corpus():
    cases = []

    def add(case, label, known=None):
        cases.append((case, label, known))

    for m in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 5, 7, 100, 1000):
        for q in (Q(1, 16), Q(1, 8), Q(-1, 16), Q(0)):
            case, known = family(m, q)
            add(case, f"family m={m} q={q}", known)
    case, known = family(4, Q(1, 16), Q(0))
    add(case, "exact proposals", known)
    rng = random.Random(20261219)
    for k in range(120):
        m = rng.choice([1, 2, 3, 4, 5, 8, 16, 32, 64])
        a = [Q(rng.randint(-64, 64), 8), Q(rng.randint(-64, 64), 8), Q(rng.randint(-64, 64), 8)]
        p = [Q(rng.randint(-4, 4), 256), Q(rng.randint(-8, 8), 256), Q(rng.randint(-8, 8), 256)]
        if rng.random() < 0.5:
            p = [Q(0), -p[2], p[2]]
        case, known = problem(m, a, p)
        add(case, f"random {k}", known)
        if m >= 2 and k % 3 == 0:
            i = rng.randint(1, m - 1)
            upv = list(case[7])
            upv[i] = math.nextafter(case[6][i], INF) if rng.random() < 0.5 else case[6][i]
            add(replace(case, 7, upv), f"random {k}, U lowered at node {i}")
            lov = list(case[6])
            lov[i] = case[7][i]
            add(replace(case, 6, lov), f"random {k}, L raised at node {i}")
        if k % 5 == 0:
            lov = list(case[6])
            lov[0] = 2.0 ** -12
            upv = list(case[7])
            upv[0] = max(upv[0], 2.0 ** -11)
            add(replace(replace(case, 6, lov), 7, upv), f"random {k}, L_0 > 0")
            upv = list(case[7])
            upv[m] = -(2.0 ** -12)
            lov = list(case[6])
            lov[m] = min(lov[m], -(2.0 ** -11))
            add(replace(replace(case, 6, lov), 7, upv), f"random {k}, U_m < 0")
    for c0 in (Q(1, 128), Q(-1, 64), Q(1, 2 ** 30)):
        for m in (1, 4, 64):
            case, known = problem(m, [2], [c0, -c0])
            add(case, f"boundary value {c0} at 0, m={m}", known)
    for w in (0x3F947AE147AE1478, 0x3F947AE147AE1479, 0x3F947AE147AE1477, 0x3F947AE147AE147A):
        x = unbits(w)
        add(([0.0], [0.0], [0.0], [0.0], [x, 0.0], [x, 0.0], [0.0, 0.0], [0.0, 0.0]),
            f"threshold word {w:#x}", ([Q(0)], [Q(x), -Q(x)]))
    for e in (200, 400, 500, 900, 1000, 1020):
        s = 2.0 ** e
        case, _ = family(4, Q(1, 16))
        add(tuple([x * s for x in xs] for xs in case), f"family scaled by 2^{e}")
    add(([0.0, 0.0], [1.7e308, 1.7e308], [0.0, 0.0], [0.0, 0.0], [0.0] * 3, [0.0] * 3, [0.0] * 3,
         [0.0] * 3), "overflow at node 1")
    add(([0.0], [1.7e308], [0.0], [1.7e308], [0.0] * 2, [0.0] * 2, [0.0] * 2, [0.0] * 2),
        "overflow in R")
    add(([-0.0], [0.0], [-0.0], [0.0], [-0.0, -0.0], [0.0, 0.0], [-0.0, -0.0], [-0.0, -0.0]),
        "signed zeros")
    add(([5e-324], [5e-324], [-5e-324], [5e-324], [-5e-324, 0.0], [5e-324, 0.0], [-5e-324, 0.0],
         [5e-324, 0.0]), "subnormal words")
    base, _ = family(4, Q(1, 16))
    add(([], [], [], [], [0.0], [0.0], [0.0], [0.0]), "no cell")
    for k in range(8):
        n = len(base[k])
        add(replace(base, k, base[k][:-1]), f"array {k} one word short")
        add(replace(base, k, base[k] + [0.0]), f"array {k} one word long")
        for bad in (NAN, INF, -INF):
            xs = list(base[k])
            xs[n // 2] = bad
            add(replace(base, k, xs), f"array {k} with {bad}")
    for lo_k, hi_k in ((0, 1), (2, 3), (4, 5), (6, 7)):
        xs = list(base[lo_k])
        xs[1] = math.nextafter(base[hi_k][1], INF)
        add(replace(base, lo_k, xs), f"array {lo_k} above array {hi_k}")
    return cases


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    session = Session(args.host, args.module, args.jobs)
    cases = corpus()
    for case, _, _ in cases:
        session.add(case)
    outputs = session.run()
    counts = {"moderate": 0, "margin": 0, "ratio": []}
    statuses: dict[int, int] = {}
    violations = 0
    for (case, label, known), out in zip(cases, outputs):
        s, node, b, e, r = (int(q) for q in out.split())
        report = corrupt(args.fault, case, (s, node, unbits(b), unbits(e), unbits(r)))
        statuses[report[0]] = statuses.get(report[0], 0) + 1
        bad = check(case, report, known, counts)
        if bad:
            violations += len(bad)
            if args.fault is None:
                print(f"{label}: {'; '.join(bad)}")
    print(f"{len(cases)} calls in {session.seconds:.1f} s; statuses: {dict(sorted(statuses.items()))}")
    print(f"valid arrays within 2^500: {counts['moderate']}; valid arrays with every margin above "
          f"2^-40: {counts['margin']}")
    ratios = sorted(counts["ratio"])
    if ratios:
        print(f"largest sampled |v - u| over B on {len(ratios)} certified reports: least "
              f"{ratios[0]:.3g}, median {ratios[len(ratios) // 2]:.3g}, largest {ratios[-1]:.3g}")
    for m in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        k = next(i for i, (_, label, _) in enumerate(cases) if label == f"family m={m} q=1/16")
        s, node, b, e, r = (int(q) for q in outputs[k].split())
        print(f"family m={m:4d} q=1/16: status {s}, B {unbits(b):.9f}, E {unbits(e):.9f}, "
              f"R {unbits(r):.6f}")
    if args.fault is not None:
        print(f"fault {args.fault}: {violations} violations")
        return 0 if violations > 0 else 1
    print(f"{violations} violations")
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
