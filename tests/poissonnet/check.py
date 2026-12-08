# /// script
# requires-python = ">=3.12"
# ///
"""The network checker against exact rational arithmetic.

Calls the export poissonNetCheck of build/verified/libpoissonnet.wasm in the Wasmtime host and
checks each report with Python's fractions, which read every binary64 word as its exact value.  The
problem is -u'' = a on (0, L) with u(0) = g0 and u(L) = g1 for a polynomial a, and the candidate is
the network v(t) = d + sum_j c_j tanh(w_j t + b_j) of the supplied parameters.  The checks
transcribe CheckSpecNet of Library/Numerics/Poisson/Network/Spec.lean: status 1 exactly for invalid
input (ValidNet); with status 0 or 2, finite words, a boundary word at least |v(0) - g0| and
|v(L) - g1|, a bound at least delta + L^2/8 eps and at most
(1 + 2^-48)(delta + L^2/8 eps) + (1 + L + L^2) 2^-1070, a residual word at least |-v''(t) - a(t)|
and a bound at least |v(t) - u(t)| at rational points t of [0, L] and at the points where a search
finds those quantities largest, with u the exact solution as a polynomial with rational
coefficients; status 0 only for a bound at most the tolerance and 2 only above it; and, for valid
input that meets ModerateNet, which the check transcribes in exact rationals, status 0 or 2, a
residual word at most residualCeilingNet, and a boundary word at most boundaryCeilingNet.  tanh is
enclosed: exp by its Taylor series at q / 2^k with a Lagrange remainder and k squarings,
each step rounded outward to dyadic rationals, and 1 - tanh z by 2 e^(-2 z) beyond |z| = 300.  A
clause is violated only when the enclosure of the reference lies entirely beyond the word, and an
enclosure that straddles the word is counted as undecided.

The corpus: a network of three neurons fitted to the solution x (1 - x) of -u'' = 2, on
meshes of 1 to 1024 cells; the cancelling pair tanh(16 t) - tanh(16 t), the exact solution of the
zero problem, on meshes of 1 to 4096 cells; a single steep neuron; random networks of up to four
neurons with random polynomial forcings, boundary values, and meshes with zero-width cells; a
saturated neuron, overflowing parameters, subnormal parameters, and signed zeros; inputs on both
sides of each threshold of ModerateNet; and invalid input of each kind.  Prints the reports of the
fit and of the pair against the refinement of the mesh, with the largest error and residual found,
the statuses, and the ratios of the ceilings to the reported words.  With --fault NAME the reports
are corrupted before the checks, by a bound halved (bound), a residual word divided by 4
(residual), a boundary word divided by 4 (boundary), status 0 in place of 2 (status), status 0 in
place of 1 (valid), status 3 in place of 0 or 2 (accept), or, on moderate input, a residual word
(residual-ceiling) or a boundary word (boundary-ceiling) raised to twice its ceiling with the
bound and the status recomputed to meet every other clause, and the run succeeds only when the
checks detect the fault.
Usage: uv run tests/poissonnet/check.py [--jobs N] HOST MODULE [--fault NAME].  It runs N calls
at a time with --jobs N and four without.  Fails on any violated clause."""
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
PREC = 120


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def finite(w: float) -> bool:
    return math.isfinite(w)


def val(w: float) -> Q:
    return Q(w)


def outward(lo: Q, hi: Q, p: int) -> tuple[Q, Q]:
    s = 2 ** p
    return Q(math.floor(lo * s), s), Q(math.ceil(hi * s), s)


def exp_interval(q: Q) -> tuple[Q, Q]:
    """An enclosure of exp q, for |q| <= 700: the Taylor series at r = q / 2^k, |r| <= 1/2, with the
    Lagrange remainder 2 |r|^(n+1) / (n+1)!, then k squarings, each rounded outward."""
    k = 0
    while abs(q) > Q(1, 2) * 2 ** k:
        k += 1
    p = PREC + 2 * k + 20
    r = q / 2 ** k
    s, term, n = Q(0), Q(1), 0
    while True:
        s += term
        n += 1
        term = term * r / n
        if abs(term) < Q(1, 2 ** (p + 4)):
            break
    lo, hi = outward(s - 2 * abs(term), s + 2 * abs(term), p)
    for _ in range(k):
        lo, hi = outward(lo * lo, hi * hi, p)
    return lo, hi


def tanh_interval(z: Q) -> tuple[Q, Q]:
    """An enclosure of tanh z, within about 2^-100 of it."""
    if z > 300:
        return 1 - Q(1, 2 ** 800), Q(1)
    if z < -300:
        return Q(-1), -1 + Q(1, 2 ** 800)
    e1, e2 = exp_interval(2 * z)
    return 1 - 2 / (e1 + 1), 1 - 2 / (e2 + 1)


def imul(a, b):
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(p), max(p)


def iadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def iconst(x: Q):
    return x, x


def ev(p: list[Q], t: Q) -> Q:
    s = Q(0)
    for c in reversed(p):
        s = s * t + c
    return s


def solution(a: list[Q], L: Q, g0: Q, g1: Q) -> list[Q]:
    """The exact solution: g0 + ((g1 - g0 + P(L)) / L) t - P, P the second antiderivative of a."""
    P = [Q(0), Q(0)] + [a[i] / ((i + 1) * (i + 2)) for i in range(len(a))]
    u = [-c for c in P]
    u[0] += g0
    u[1] += (g1 - g0 + ev(P, L)) / L
    return u


def net_intervals(C, W, B, D, t: Q):
    """Enclosures of v(t) and v''(t) for the network with exact parameters."""
    v, v2 = iconst(D), iconst(Q(0))
    for c, w, b in zip(C, W, B):
        y = tanh_interval(w * t + b)
        y = (max(y[0], Q(-1)), min(y[1], Q(1)))
        v = iadd(v, imul(iconst(c), y))
        ys = imul(y, y) if y[0] >= 0 or y[1] <= 0 else (Q(0), max(y[0] ** 2, y[1] ** 2))
        g = imul(y, (1 - ys[1], 1 - ys[0]))
        v2 = iadd(v2, imul(iconst(-2 * c * w * w), g))
    return v, v2


def beyond(iv, bound: Q) -> bool:
    """Whether every point of the enclosure exceeds the bound in magnitude."""
    return iv[0] > bound or iv[1] < -bound


def straddles(iv, bound: Q) -> bool:
    return not beyond(iv, bound) and (iv[1] > bound or iv[0] < -bound)


def valid(a, c, w, b, x, d, L, g0, g1, tol) -> bool:
    """ValidNet of the specification."""
    if not (finite(L) and val(L) > 0 and finite(g0) and finite(g1) and finite(tol) and finite(d)):
        return False
    if not all(finite(e) for e in a + c + w + b):
        return False
    if len(w) != len(c) or len(b) != len(c):
        return False
    if len(x) < 2 or not all(finite(e) for e in x):
        return False
    if any(val(x[i]) > val(x[i + 1]) for i in range(len(x) - 1)):
        return False
    return val(x[0]) == 0 and val(x[-1]) == val(L)


def cmag(a, w: Q) -> Q:
    """candidateMagnitude of the polynomial checker's specification."""
    grow = 1 + Q(1, 2 ** 51)
    return grow ** (2 * max(len(a) - 1, 0)) * sum(
        ((abs(val(q)) + Q(1, 2 ** 1072)) * w ** i for i, q in enumerate(a)), Q(0))


def n_val(c: Q) -> Q:
    return abs(c) * (1 + Q(1, 2 ** 50)) + Q(1, 2 ** 1070)


def n_d2(c: Q, w: Q) -> Q:
    return abs(c) * (2 * (abs(w) + Q(1, 2 ** 1000)) ** 2 + Q(1, 2 ** 1000)) * (1 + Q(1, 2 ** 40)) \
        + Q(1, 2 ** 1000)


def moderate(a, c, w, b, d, L, g0, g1) -> bool:
    """ModerateNet of the specification."""
    Lq = val(L)
    return (Lq <= 2 ** 100 and len(c) <= 2 ** 40 and abs(val(d)) <= 2 ** 150
            and all(abs(val(cj)) <= 2 ** 150 and abs(val(wj)) <= 2 ** 90 and abs(val(bj)) <= 2 ** 150
                    for cj, wj, bj in zip(c, w, b))
            and cmag(a, max(Q(1), Lq)) <= 2 ** 590 and abs(val(g0)) <= 2 ** 800
            and abs(val(g1)) <= 2 ** 800)


def ceilings(a, c, w, d, L, g0, g1) -> tuple[Q, Q]:
    """residualCeilingNet and boundaryCeilingNet of the specification."""
    grow = (1 + Q(1, 2 ** 51)) ** len(c)
    vmag = grow * (abs(val(d)) + sum((n_val(val(cj)) + Q(1, 2 ** 1074) for cj in c), Q(0)))
    d2mag = grow * sum((n_d2(val(cj), val(wj)) + Q(1, 2 ** 1074) for cj, wj in zip(c, w)), Q(0))
    rc = (1 + Q(1, 2 ** 51)) * (d2mag + cmag(a, max(Q(1), val(L)))) + Q(1, 2 ** 1074)
    bc = (1 + Q(1, 2 ** 51)) * (vmag + max(abs(val(g0)), abs(val(g1)))) + Q(1, 2 ** 1074)
    return rc, bc


def round_up(q: Q) -> float:
    x = float(q)
    return x if Q(x) >= q else math.nextafter(x, INF)


def sci(q: Q) -> str:
    lg = math.log10(q.numerator) - math.log10(q.denominator)
    k = math.floor(lg)
    return f"{10 ** (lg - k):.3g}e{k}"


class Session:
    """Calls of poissonNetCheck with the host's `call` mode, `jobs` at a time, on the module that
    the host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def add(self, args: list[str]) -> int:
        self.calls.append([self.host, "call", self.module, "poissonNetCheck",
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


def corrupt(fault: str | None, case, report):
    s, b, e, d = report
    a, c, w, bb, x, dd, L, g0, g1, tol = case
    if fault == "accept" and s in (0, 2):
        return 3, 0.0, 0.0, 0.0
    if fault in ("residual-ceiling", "boundary-ceiling") and s in (0, 2) and valid(*case) and \
            moderate(a, c, w, bb, dd, L, g0, g1):
        rc, bc = ceilings(a, c, w, dd, L, g0, g1)
        if fault == "residual-ceiling":
            e = round_up(2 * rc)
        else:
            d = round_up(2 * bc)
        b = round_up(val(d) + val(L) * val(L) / 8 * val(e))
        return (0 if val(b) <= val(tol) else 2), b, e, d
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
undecided = [0]


def fail(message: str) -> None:
    failures.append(message)


def search(f, lo: Q, hi: Q, samples: int) -> Q:
    """A point of [lo, hi] where the float function f is large: the best of `samples` + 1 points,
    refined by golden-section search around it."""
    pts = [lo + (hi - lo) * k / samples for k in range(samples + 1)]
    best = max(pts, key=lambda t: f(float(t)))
    a, b = max(lo, best - (hi - lo) / samples), min(hi, best + (hi - lo) / samples)
    for _ in range(50):
        m1, m2 = a + (b - a) * Q(382, 1000), a + (b - a) * Q(618, 1000)
        if f(float(m1)) < f(float(m2)):
            a = m1
        else:
            b = m2
        a, b = Q(float(a)), Q(float(b))
    return max([best, a, b], key=lambda t: f(float(t)))


def check(case, report, label: str, stats: dict, samples: int):
    """Checks one report against the transcription of CheckSpecNet.  Returns, for a computed bound,
    the largest error and residual that the search finds, each the midpoint of its enclosure."""
    a, c, w, b, x, d, L, g0, g1, tol = case
    s, bd, e, dl = report
    stats[s] = stats.get(s, 0) + 1
    ok = valid(*case)
    if s not in (0, 1, 2, 3):
        fail(f"{label}: status {s}")
        return None
    if (s == 1) != (not ok):
        fail(f"{label}: status {s} for {'valid' if ok else 'invalid'} input")
        return None
    if ok and moderate(a, c, w, b, d, L, g0, g1):
        stats["moderate"] = stats.get("moderate", 0) + 1
        if s == 3:
            fail(f"{label}: status 3 on valid input that meets ModerateNet")
        elif finite(e) and finite(dl):
            rc, bc = ceilings(a, c, w, d, L, g0, g1)
            if val(e) > rc:
                fail(f"{label}: residual word {e!r} above residualCeilingNet {float(rc)}")
            if val(dl) > bc:
                fail(f"{label}: boundary word {dl!r} above boundaryCeilingNet {float(bc)}")
            if val(e) > 0:
                stats.setdefault("eps ratios", []).append(rc / val(e))
            if val(dl) > 0:
                stats.setdefault("delta ratios", []).append(bc / val(dl))
    elif ok:
        stats[f"outside {s}"] = stats.get(f"outside {s}", 0) + 1
    if s in (1, 3):
        return None
    if not (finite(bd) and finite(e) and finite(dl)):
        fail(f"{label}: a word of the report is not finite: {report}")
        return None
    A = [val(q) for q in a]
    C, W, B = [val(q) for q in c], [val(q) for q in w], [val(q) for q in b]
    D, Lq, g0q, g1q = val(d), val(L), val(g0), val(g1)
    bq, eq, dq = val(bd), val(e), val(dl)
    if s == 0 and not bq <= val(tol):
        fail(f"{label}: status 0 with bound {bd!r} above the tolerance {tol!r}")
    if s == 2 and not val(tol) < bq:
        fail(f"{label}: status 2 with bound {bd!r} at most the tolerance {tol!r}")
    if not dq + Lq * Lq / 8 * eq <= bq:
        fail(f"{label}: bound {bd!r} below delta + L^2/8 eps")
    if not bq <= (1 + Q(1, 2 ** 48)) * (dq + Lq * Lq / 8 * eq) + (1 + Lq + Lq * Lq) / 2 ** 1070:
        fail(f"{label}: bound {bd!r} above the rounding of delta + L^2/8 eps")
    for t, g in ((Q(0), g0q), (Lq, g1q)):
        v, _ = net_intervals(C, W, B, D, t)
        gap = (v[0] - g, v[1] - g)
        if beyond(gap, dq):
            fail(f"{label}: boundary error at {t} above the boundary word {dl!r}")
        elif straddles(gap, dq):
            undecided[0] += 1
    U = solution(A, Lq, g0q, g1q)

    def vf(t: float) -> float:
        return float(d) + sum(float(cj) * math.tanh(float(wj) * t + float(bj))
                              for cj, wj, bj in zip(c, w, b))

    def v2f(t: float) -> float:
        out = 0.0
        for cj, wj, bj in zip(c, w, b):
            y = math.tanh(float(wj) * t + float(bj))
            out += -2 * float(cj) * float(wj) ** 2 * y * (1 - y * y)
        return out

    def rf(t: float) -> float:
        return abs(-v2f(t) - float(ev(A, Q(t))))

    def errf(t: float) -> float:
        return abs(vf(t) - float(ev(U, Q(t))))

    pts = [Lq * k / samples for k in range(samples + 1)]
    pts += [search(rf, Q(0), Lq, samples), search(errf, Q(0), Lq, samples)]
    rmax = emax = 0.0
    for t in pts:
        v, v2 = net_intervals(C, W, B, D, t)
        at = ev(A, t)
        r = (-v2[1] - at, -v2[0] - at)
        err = (v[0] - ev(U, t), v[1] - ev(U, t))
        if beyond(r, eq):
            fail(f"{label}: |r({float(t)})| above the residual word {e!r}")
        elif straddles(r, eq):
            undecided[0] += 1
        if beyond(err, bq):
            fail(f"{label}: |v - u|({float(t)}) above the bound {bd!r}")
        elif straddles(err, bq):
            undecided[0] += 1
        rmax = max(rmax, abs(float((r[0] + r[1]) / 2)))
        emax = max(emax, abs(float((err[0] + err[1]) / 2)))
    return emax, rmax


def grid(L: float, n: int) -> list[float]:
    return [L if k == n else k * L / n for k in range(n + 1)]


FIT_C = [-1.8896484375, -0.7138671875, 1.0595703125]
FIT_W = [2.830078125, 1.8271484375, 1.732421875]
FIT_B = [2.517578125, -2.287109375, 0.6796875]
FIT_D = 0.5396347045898438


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

    def call(case, label, group=None, samples=64):
        a, c, w, b, x, d, L, g0, g1, tol = case
        k = session.add([arr(a), arr(c), arr(w), arr(b), arr(x), f64(d), f64(L), f64(g0),
                         f64(g1), f64(tol)])
        jobs.append((k, case, label, group, samples))

    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256, 1024):
        call(([2.0], FIT_C, FIT_W, FIT_B, grid(1.0, n), FIT_D, 1.0, 0.0, 0.0, 0.02),
             f"fit of x(1 - x), {n} cells", ("fit", n), samples=256 if n == 1 else 32)
    for n in (1, 8, 64, 512, 4096):
        call(([], [1.0, -1.0], [16.0, 16.0], [0.0, 0.0], grid(1.0, n), 0.0, 1.0, 0.0, 0.0,
              0.0009765625), f"cancelling pair, {n} cells", ("pair", n),
             samples=256 if n == 1 else 32)
    for n in (8, 64, 512):
        call(([], [1.0], [16.0], [0.0], grid(1.0, n), 0.0, 1.0, 0.0, 1.0, 1000.0),
             f"single neuron tanh(16 t), {n} cells", ("single", n), samples=64)
    rng = random.Random(20261205)
    for i in range(80):
        L = rng.choice([1.0, 2.0, 0.5, 3.0])
        n = rng.randint(0, 4)
        c = [rng.randint(-32, 32) / 16 for _ in range(n)]
        w = [rng.randint(-48, 48) / 16 for _ in range(n)]
        b = [rng.randint(-32, 32) / 16 for _ in range(n)]
        a = [rng.randint(-32, 32) / 8 for _ in range(rng.randint(0, 3))]
        cells = rng.choice([1, 2, 3, 8, 20])
        inner = sorted(rng.randint(0, 64) * L / 64 for _ in range(cells - 1))
        x = [0.0] + inner + [L]
        d = rng.randint(-8, 8) / 8
        g0, g1 = rng.randint(-8, 8) / 8, rng.randint(-8, 8) / 8
        tol = rng.choice([0.0, 0.5, 4.0, 1e3, 2.0 ** 30])
        call((a, c, w, b, x, d, L, g0, g1, tol), f"random {i}", None, samples=16)
    call(([2.0], [1.0], [1000.0], [-500.0], grid(1.0, 4), 0.0, 1.0, -1.0, 1.0, 1e9),
         "saturated neuron", None)
    call(([2.0], [0.25], [3.0], [-1.5], grid(1e10, 2), 0.0, 1e10, 0.0, 0.0, 1.0), "long interval",
         None, samples=16)
    call(([2.0], [1.0], [1e200], [0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 1.0, 1.0), "huge weight", None)
    call(([2.0], [1e300, 1e300], [1.0, 1.0], [0.0, 0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 1.0, 1.0),
         "overflowing sum", None)
    call(([5e-324], [5e-324], [5e-324], [-5e-324], grid(1.0, 2), 5e-324, 1.0, 0.0, 0.0, 1.0),
         "subnormal parameters", None, samples=16)
    call(([], [-0.0], [-0.0], [-0.0], [-0.0, 1.0], -0.0, 1.0, -0.0, 0.0, 0.0), "signed zeros",
         None, samples=16)
    call(([2.0], [1.0], [1.0], [0.0], [0.0, 0.5, 0.5, 1.0], 0.0, 1.0, 0.0, 1.0, 10.0),
         "zero-width cell", None, samples=16)
    call(([], [], [], [], grid(1.0, 2), 0.25, 1.0, 0.25, 0.25, 0.0), "no neurons", None, samples=16)
    # Inputs on both sides of each threshold of ModerateNet.
    for e in (89, 90, 91, 400):
        call(([2.0], [1.0], [2.0 ** e], [0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 1.0, 2.0 ** 1000),
             f"weight 2^{e}", None, samples=8)
    for e in (149, 150, 151, 400):
        call(([2.0], [2.0 ** e], [1.0], [0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 0.0, 2.0 ** 1000),
             f"coefficient 2^{e}", None, samples=8)
        call(([2.0], [1.0], [1.0], [2.0 ** e], grid(1.0, 2), 0.0, 1.0, 0.0, 0.0, 2.0 ** 1000),
             f"bias 2^{e}", None, samples=8)
        call(([2.0], [1.0], [1.0], [0.0], grid(1.0, 2), 2.0 ** e, 1.0, 0.0, 0.0, 2.0 ** 1000),
             f"constant 2^{e}", None, samples=8)
    for e in (99, 100, 101, 200):
        call(([1.0], [1.0], [1.0], [0.0], grid(2.0 ** e, 4), 0.0, 2.0 ** e, 0.0, 0.0, 2.0 ** 1000),
             f"L = 2^{e}", None, samples=8)
    for e in (588, 589, 590, 700):
        call(([2.0 ** e], [1.0], [1.0], [0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 0.0, 2.0 ** 1000),
             f"forcing 2^{e}", None, samples=8)
    for e in (799, 800, 801, 1000):
        call(([], [1.0], [1.0], [0.0], grid(1.0, 2), 0.0, 1.0, 2.0 ** e, -(2.0 ** e), 2.0 ** 1020),
             f"boundary values 2^{e}", None, samples=8)
    good = ([2.0], [1.0], [1.0], [0.0], grid(1.0, 2), 0.0, 1.0, 0.0, 0.0, 1.0)
    bad = []
    for k, v in ((6, 0.0), (6, -1.0), (6, NAN), (6, INF), (5, NAN), (7, INF), (9, NAN)):
        case = list(good)
        case[k] = v
        bad.append(case)
    for k, v in ((0, [NAN]), (1, [INF]), (2, [NAN]), (3, [-INF]), (1, [1.0, 2.0]), (3, [0.0, 0.0]),
                 (4, [0.25, 1.0]), (4, [0.0, 0.75, 0.5, 1.0]), (4, [0.0]), (4, []),
                 (4, [0.0, 0.5, 0.9999999999999999]), (4, [0.0, NAN, 1.0])):
        case = list(good)
        case[k] = v
        bad.append(case)
    for i, case in enumerate(bad):
        call(tuple(case), f"invalid {i}", None)

    outputs = session.run()
    stats: dict[int, int] = {}
    rows = {"fit": [], "pair": [], "single": []}
    for k, case, label, group, samples in jobs:
        s, b, e, d = (int(q) for q in outputs[k].split())
        report = corrupt(fault, case, (s, unbits(b), unbits(e), unbits(d)))
        res = check(case, report, label, stats, samples)
        if res is not None and group is not None:
            rows[group[0]].append((group[1], report, res))

    print(f"{len(session.calls)} calls in {session.seconds:.1f} s")
    moderate_count = stats.pop("moderate", 0)
    ratios = {k: sorted(stats.pop(k, [])) for k in ("eps ratios", "delta ratios")}
    outside = {k.split()[1]: stats.pop(k) for k in [k for k in stats if isinstance(k, str)]}
    print("statuses:", dict(sorted(stats.items())))
    print(f"valid inputs that meet ModerateNet: {moderate_count}; statuses of the other valid "
          f"inputs: {dict(sorted(outside.items()))}")
    for name, word in (("eps ratios", "residualCeilingNet / eps"),
                       ("delta ratios", "boundaryCeilingNet / delta")):
        r = ratios[name]
        if r:
            print(f"{word} on moderate input: {len(r)} reports, least {sci(r[0])}, median "
                  f"{sci(r[len(r) // 2])}, largest {sci(r[-1])}")
    print(f"undecided comparisons: {undecided[0]}")
    titles = {"fit": "fit of x(1 - x) with the forcing 2, tolerance 0.02",
              "pair": "cancelling pair tanh(16 t) - tanh(16 t), zero problem, tolerance 2^-10",
              "single": "single neuron tanh(16 t), forcing 0, g1 = 1"}
    for key, title in titles.items():
        print(f"{title}: cells, status, bound, largest error found, eps, largest |r| found, delta")
        for n, (s, b, e, d), (emax, rmax) in rows[key]:
            print(f"  {n}, {s}, {b:.6g}, {emax:.6g}, {e:.6g}, {rmax:.6g}, {d:.3g}")
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
