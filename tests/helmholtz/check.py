# /// script
# requires-python = ">=3.12"
# ///
"""The Helmholtz checker against exact rational arithmetic.

Calls the export helmholtzCheck of build/verified/libhelmholtz.wasm in the Wasmtime host and checks
each report with Python's fractions, which convert every binary64 word to its exact value.  The
problem is -u'' - k^2 u = a on (0, L) with u(0) = u(L) and u'(0) = u'(L) for a polynomial a, and
the candidate is the polynomial v.  The checks transcribe CheckSpecH of
Library/Numerics/Helmholtz/Checker/Spec.lean: status 1 exactly for invalid input (ValidH); with
status 0 or 2, finite words, a residual word at least |-v'' - k^2 v - a| at 513 rational points of
[0, L] and at the point where a golden-section search finds it largest, jump words at least
|v(0) - v(L)| and |v'(0) - v'(L)|, a gain at least 1 / (2 |sin(k L / 2)|), a bound at least the
gain times (L eps + d1) / k + d0, and a bound at least |v - u| at 129 rational points and at the
largest error found, with u the exact periodic solution; status 0 only for a bound at most the
tolerance and 2 only above it.  The solution is P - h, with P the polynomial particular solution
-sum_j (-1)^j a^(2j) / k^(2j+2) in rational arithmetic and h the combination of
cos(k (x - L/2)) and sin(k (x - L/2)) that removes the jumps of P, whose sines and cosines the check
evaluates in fixed-point integers with a rigorous error bound, so that a violation counts only when
it exceeds that bound.

The corpus: the solution u = x^2 (1 - x)^2 of the forcing -u'' - k^2 u, with k = 3 and the
candidates (1 + q) u on meshes of 1 to 64 cells; the same family as k approaches the resonances
2 pi and 8 pi, among them the wave number sqrt(64 pi^2 - 0.02), where the
bound grows like 1 / |sin(k / 2)| while the exact error stays |q| / 16; candidates with jumps;
random problems whose candidates are the rounded particular solutions with random perturbations;
the resonances themselves, invalid input, and overflowing input.  Prints the reports of the example,
the sweep toward the resonances with the exact error, and the statuses.  With --fault NAME the
reports are corrupted before the checks, by a bound halved (bound), a residual word divided by 4
(residual), a jump word divided by 4 (jump0, jump1), a gain halved (gain), status 0 in place of 2
(status), or status 0 in place of 1 (valid), and the run succeeds only when the checks detect the
fault.
Usage: uv run tests/helmholtz/check.py [--jobs N] HOST MODULE [--fault NAME].  It runs N calls at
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


# Polynomials as lists of Fractions, the coefficient of t^i at index i.

def ev(p: list[Q], t: Q) -> Q:
    s = Q(0)
    for c in reversed(p):
        s = s * t + c
    return s


def deriv(p: list[Q]) -> list[Q]:
    return [i * p[i] for i in range(1, len(p))]


def add(p: list[Q], q: list[Q]) -> list[Q]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def scale(c: Q, p: list[Q]) -> list[Q]:
    return [c * x for x in p]


def residual(a: list[Q], v: list[Q], k2: Q) -> list[Q]:
    return add(scale(Q(-1), deriv(deriv(v))), add(scale(-k2, v), scale(Q(-1), a)))


def particular(a: list[Q], k2: Q) -> list[Q]:
    """-sum_j (-1)^j a^(2j) / k^(2j+2), which solves -P'' - k^2 P = a."""
    out: list[Q] = []
    d = a
    j = 0
    while d:
        out = add(out, scale(-Q((-1) ** j) / k2 ** (j + 1), d))
        d = deriv(deriv(d))
        j += 1
    return out


# Sines and cosines with a rigorous error bound, in fixed-point integers.

def trig(t: Q) -> tuple[Q, Q, Q]:
    """sin t and cos t within the returned error: Taylor series of the fixed-point value of t with
    floored terms, each floor at most one unit, every unit error amplified at most by
    e^|t| <= 3^(|t| + 1), the series cut when the terms fall below one unit and halve, and the
    rounding of t itself, at most one unit, which changes sin and cos by at most as much.  The
    precision grows with |t| so that the error stays below 2^-200."""
    bound = abs(t.numerator) // t.denominator + 1
    prec = 200 + 2 * (bound + 2) + 16
    S = 1 << prec
    T = (t.numerator * S) // t.denominator
    s = c = 0
    term = S
    k = 0
    while True:
        r = k % 4
        if r == 0:
            c += term
        elif r == 1:
            s += term
        elif r == 2:
            c -= term
        else:
            s -= term
        k += 1
        term = term * T // (k * S)
        if k > 2 * bound + 2 and abs(term) <= 1:
            break
    err = Q((k + 4) * 3 ** (bound + 1) + 4, S)
    return Q(s, S), Q(c, S), err


def solution_interval(a: list[Q], k: Q, L: Q, xs: list[Q]):
    """The exact periodic solution P - h at each point of xs, as an interval [lo, hi]."""
    k2 = k * k
    P = particular(a, k2)
    dP = deriv(P)
    d0 = ev(P, Q(0)) - ev(P, L)
    d1 = ev(dP, Q(0)) - ev(dP, L)
    sL, _, eL = trig(k * L / 2)
    out = []
    for x in xs:
        sx, cx, ex = trig(k * (x - L / 2))
        num = d1 / k * cx - d0 * sx
        enum = (abs(d1) / k + abs(d0)) * ex
        den_lo, den_hi = 2 * (sL - eL), 2 * (sL + eL)
        if den_lo <= 0 <= den_hi:
            raise ValueError("resonance within the error of the sine")
        cands = [n / d for n in (num - enum, num + enum) for d in (den_lo, den_hi)]
        hlo, hhi = min(cands), max(cands)
        px = ev(P, x)
        out.append((px - hhi, px - hlo))
    return out


def valid(a, v, x, k, L, tol) -> bool:
    if not (finite(k) and val(k) > 0 and finite(L) and val(L) > 0 and finite(tol)):
        return False
    if not (all(finite(c) for c in a) and all(finite(c) for c in v)):
        return False
    if len(x) < 2 or not all(finite(w) for w in x):
        return False
    if any(val(x[i]) > val(x[i + 1]) for i in range(len(x) - 1)):
        return False
    return val(x[0]) == 0 and val(x[-1]) == val(L)


def largest(p: list[Q], lo: Q, hi: Q, samples: int = 512) -> Q:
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
    return max(abs(ev(p, t)) for t in (best, a, b))


class Session:
    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def add(self, args: list[str]) -> int:
        self.calls.append([self.host, "call", self.module, "helmholtzCheck",
                           "list:i64,f64,f64,f64,f64,f64"] + args)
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


def corrupt(fault, report):
    s, b, e, d0, d1, g = report
    if s in (0, 2):
        if fault == "bound":
            return s, b / 2, e, d0, d1, g
        if fault == "residual":
            return s, b, e / 4, d0, d1, g
        if fault == "jump0":
            return s, b, e, d0 / 4, d1, g
        if fault == "jump1":
            return s, b, e, d0, d1 / 4, g
        if fault == "gain":
            return s, b, e, d0, d1, g / 2
    if fault == "status" and s == 2:
        return 0, b, e, d0, d1, g
    if fault == "valid" and s == 1:
        return 0, b, e, d0, d1, g
    return report


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def check(case, report, label: str, stats: dict, dense: bool):
    a, v, x, k, L, tol = case
    s, b, e, d0, d1, g = report
    stats[s] = stats.get(s, 0) + 1
    ok = valid(*case)
    if s not in (0, 1, 2, 3, 4):
        fail(f"{label}: status {s}")
        return None
    if (s == 1) != (not ok):
        fail(f"{label}: status {s} for {'valid' if ok else 'invalid'} input")
        return None
    if s in (1, 3, 4):
        return None
    if not all(finite(w) for w in (b, e, d0, d1, g)):
        fail(f"{label}: a word of the report is not finite: {report}")
        return None
    A, V = [val(c) for c in a], [val(c) for c in v]
    K, Lq = val(k), val(L)
    bq, eq, d0q, d1q, gq = val(b), val(e), val(d0), val(d1), val(g)
    if s == 0 and not bq <= val(tol):
        fail(f"{label}: status 0 with bound {b!r} above the tolerance {tol!r}")
    if s == 2 and not val(tol) < bq:
        fail(f"{label}: status 2 with bound {b!r} at most the tolerance {tol!r}")
    sL, _, eL = trig(K * Lq / 2)
    if abs(sL) <= eL:
        fail(f"{label}: status {s} at a resonance within the sine's error")
        return None
    if gq < 1 / (2 * (abs(sL) + eL)):
        fail(f"{label}: gain {g!r} below 1 / (2 |sin(k L / 2)|)")
    if not gq * ((Lq * eq + d1q) / K + d0q) <= bq:
        fail(f"{label}: bound {b!r} below the gain times (L eps + d1) / k + d0")
    dV = deriv(V)
    if abs(ev(V, Q(0)) - ev(V, Lq)) > d0q:
        fail(f"{label}: jump word {d0!r} below |v(0) - v(L)|")
    if abs(ev(dV, Q(0)) - ev(dV, Lq)) > d1q:
        fail(f"{label}: jump word {d1!r} below |v'(0) - v'(L)|")
    R = residual(A, V, K * K)
    for j in range(513):
        t = Lq * j / 512
        if abs(ev(R, t)) > eq:
            fail(f"{label}: |r({t})| above the residual word {e!r}")
            break
    rmax = largest(R, Q(0), Lq) if dense else None
    if rmax is not None and rmax > eq:
        fail(f"{label}: residual {float(rmax)} above the residual word {e!r}")
    npts = 129 if dense else 33
    xs = [Lq * j / (npts - 1) for j in range(npts)]
    worst = Q(0)
    for xq, (ulo, uhi) in zip(xs, solution_interval(A, K, Lq, xs)):
        vx = ev(V, xq)
        lo, hi = vx - uhi, vx - ulo
        least = Q(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
        worst = max(worst, least)
        if least > bq:
            fail(f"{label}: |v - u|({xq}) at least {float(least)} above the bound {b!r}")
            break
    return bq, worst, eq, rmax, gq


def grid(L: float, n: int) -> list[float]:
    return [L if j == n else j * L / n for j in range(n + 1)]


PI = Q(31415926535897932384626433832795028841971693993751, 10 ** 49)


def nominal_forcing(deg: int) -> list[float]:
    """The Taylor polynomial of degree deg at 0 of sin(2 pi x) + cos(4 pi x) / 2, the nominal
    forcing of the Helmholtz case, rounded to binary64."""
    out = []
    for j in range(deg + 1):
        if j % 2 == 1:
            c = Q((-1) ** ((j - 1) // 2)) * (2 * PI) ** j / math.factorial(j)
        else:
            c = Q(1, 2) * (-1) ** (j // 2) * (4 * PI) ** j / math.factorial(j)
        out.append(float(c))
    return out


def cos_forcing(freq: Q, deg: int) -> list[float]:
    """The Taylor polynomial of degree deg at 0 of cos(freq x), rounded to binary64."""
    return [float(Q((-1) ** (j // 2)) * freq ** j / math.factorial(j)) if j % 2 == 0 else 0.0
            for j in range(deg + 1)]


def correction_taylor(a: list[Q], k: Q, L: Q, deg: int) -> list[Q]:
    """The monomial coefficients of the Taylor polynomial of degree deg at L/2 of the correction
    h = ((d1/k) cos(k (x - L/2)) - d0 sin(k (x - L/2))) / (2 sin(k L / 2)) that makes the
    particular solution periodic."""
    P = particular(a, k * k)
    dP = deriv(P)
    d0 = ev(P, Q(0)) - ev(P, L)
    d1 = ev(dP, Q(0)) - ev(dP, L)
    sL, _, _ = trig(k * L / 2)
    cc, cs = d1 / k / (2 * sL), -d0 / (2 * sL)
    ys = []
    for n in range(deg + 1):
        t = k ** n / math.factorial(n)
        if n % 2 == 0:
            ys.append(cc * (-1) ** (n // 2) * t)
        else:
            ys.append(cs * (-1) ** ((n - 1) // 2) * t)
    out = [Q(0)] * (deg + 1)
    c = -L / 2
    for n, y in enumerate(ys):
        for m in range(n + 1):
            out[m] += y * math.comb(n, m) * c ** (n - m)
    return out


def bump_forcing(k: float) -> list[float]:
    k2 = k * k
    return [-2.0, 12.0, -12.0 - k2, 2.0 * k2, -k2]


def bump(s: float) -> list[float]:
    return [0.0, 0.0, s, -2.0 * s, s]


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

    def call(case, label, group=None, dense=False):
        a, v, x, k, L, tol = case
        j = session.add([arr(a), arr(v), arr(x), f64(k), f64(L), f64(tol)])
        jobs.append((j, case, label, group, dense))

    for q in (0.125, -0.125, 2.0 ** -10, 3.0, 0.0):
        for n in (1, 2, 4, 8, 16, 64):
            call((bump_forcing(3.0), bump(1.0 + q), grid(1.0, n), 3.0, 1.0, abs(q) / 4),
                 f"example q = {q}, {n} cells", ("example", q, n), dense=n in (1, 8, 64))
    sweeps = [2 * math.pi * (1 - 10.0 ** -j) for j in range(1, 9)]
    sweeps += [math.sqrt(64 * math.pi ** 2 - 0.02), 8 * math.pi * (1 - 1e-3)]
    for k in sweeps:
        for q in (0.0, 0.125):
            call((bump_forcing(k), bump(1.0 + q), grid(1.0, 16), k, 1.0, 0.01),
                 f"resonance sweep k = {k!r}, q = {q}", ("sweep", (k, q), 16), dense=True)
    # The nominal forcing sin(2 pi x) + cos(4 pi x) / 2 and the wave number sqrt(64 pi^2 - 0.02),
    # just below 8 pi, of the Helmholtz experiment (Hsiang, George, and Anandkumar,
    # arXiv:2611.09038v1, Appendix H.1 and Table 8): the forcing as a polynomial, with the rounded
    # polynomial particular solution as the candidate, and a perturbation of it.
    k_near_resonance = math.sqrt(64 * math.pi ** 2 - 0.02)
    a_nominal = nominal_forcing(48)
    v_nominal = [float(c) for c in
                 particular([val(c) for c in a_nominal], val(k_near_resonance) ** 2)]
    for n in (16, 64, 256):
        call((a_nominal, v_nominal, grid(1.0, n), k_near_resonance, 1.0, 1e-6),
             f"nominal forcing, particular solution, {n} cells", ("nominal", "P", n), dense=n == 64)
    call((a_nominal, add_f(v_nominal, [1e-6]), grid(1.0, 64), k_near_resonance, 1.0, 1e-3),
         "nominal forcing, particular solution plus 1e-6", ("nominal", "P + 1e-6", 64), dense=True)
    # A forcing on the resonant mode, cos(8 pi x), whose solution is about 50 cos(8 pi x) at the
    # wave number k_near_resonance, with the rounded particular solution as the candidate.
    a_mode = cos_forcing(8 * PI, 100)
    v_mode = [float(c) for c in particular([val(c) for c in a_mode], val(k_near_resonance) ** 2)]
    for n in (64, 256):
        call((a_mode, v_mode, grid(1.0, n), k_near_resonance, 1.0, 1.0),
             f"resonant mode, particular solution, {n} cells", ("nominal", "mode P", n),
             dense=n == 64)
    # The same forcing with a candidate that approximates the periodic solution: the particular
    # solution minus a Taylor polynomial of degree 80 of its correction, in the monomial basis.
    corr = correction_taylor([val(c) for c in a_mode], val(k_near_resonance), Q(1), 80)
    P_mode = particular([val(c) for c in a_mode], val(k_near_resonance) ** 2)
    v_close = [float(c) for c in add([*P_mode], [-c for c in corr])]
    for n in (64, 256):
        call((a_mode, v_close, grid(1.0, n), k_near_resonance, 1.0, 1.0),
             f"resonant mode, periodic approximation, {n} cells", ("nominal", "mode P - h", n),
             dense=n == 64)
    for c in (0.0625, -0.375):
        call((bump_forcing(3.0), add_f(bump(1.0), [0.0, c]), grid(1.0, 8), 3.0, 1.0, 1.0),
             f"jump of value {c}", ("jump", c, 8), dense=True)
        call((bump_forcing(3.0), add_f(bump(1.0), [0.0, 0.0, c / 2]), grid(1.0, 8), 3.0, 1.0,
              1.0), f"jumps of value and slope {c}", ("jump2", c, 8), dense=True)
    rng = random.Random(20261205)
    for i in range(120):
        L = rng.choice([1.0, 2.0, 0.5, 3.0])
        k = rng.choice([0.5, 1.0, 2.0, 3.0, 5.0, 7.5, 10.0, 20.0])
        a = [rng.randint(-32, 32) / 8 for _ in range(rng.randint(0, 5))]
        P = particular([val(c) for c in a], val(k) * val(k))
        v = [float(c) for c in P]
        for _ in range(rng.randint(0, 2)):
            j = rng.randrange(6)
            v = add_f(v, [0.0] * j + [rng.randint(-8, 8) / 2 ** rng.randint(4, 12)])
        n = rng.choice([1, 2, 4, 8, 16])
        inner = sorted(rng.randint(0, 64) * L / 64 for _ in range(n - 1))
        x = [0.0] + inner + [L]
        call((a, v, x, k, L, rng.choice([0.0, 0.5, 10.0, 1e6])), f"random {i}", None,
             dense=i < 20)
    bad = (bump_forcing(3.0), bump(1.125), grid(1.0, 4), 3.0, 1.0, 1.0)
    for k in (0.0, -3.0, NAN, INF):
        call((bad[0], bad[1], bad[2], k, 1.0, 1.0), f"invalid k {k}")
    for L in (0.0, -1.0, NAN, INF, 2.0):
        call((bad[0], bad[1], bad[2], 3.0, L, 1.0), f"invalid L {L}")
    for tol in (NAN, INF, -INF):
        call((bad[0], bad[1], bad[2], 3.0, 1.0, tol), f"invalid tolerance {tol}")
    for x in ([0.25, 1.0], [0.0, 0.75, 0.5, 1.0], [0.0], [], [0.0, NAN, 1.0],
              [0.0, 0.5, 0.9999999999999999]):
        call((bad[0], bad[1], x, 3.0, 1.0, 1.0), f"invalid mesh {x}")
    for a, v in (([NAN], bad[1]), (bad[0], [0.0, INF])):
        call((a, v, bad[2], 3.0, 1.0, 1.0), f"invalid coefficients {a} {v}")
    for k in (2 * math.pi, 4 * math.pi, 8 * math.pi):
        call(([1.0], [0.0], grid(1.0, 4), k, 1.0, 1.0), f"resonance k = {k!r}")
    call(([1.0], [0.0], grid(1e200, 2), 3.0, 1e200, 1.0), "huge period")
    call(([], [], [-0.0, 1.0], 3.0, 1.0, 0.0), "zero polynomials, signed zeros")
    call(([1.0], [0.0, 1e300, -1e300], grid(1.0, 2), 3.0, 1.0, 1.0), "huge candidate")
    call(([1.0], [-1e-6], grid(1.0, 2), 1000.0, 1.0, 1.0), "large k")
    call((bump_forcing(3.0), bump(1.125), [0.0, 0.5, 0.5, 1.0], 3.0, 1.0, 1.0),
         "zero-width cell")

    outputs = session.run()
    stats: dict[int, int] = {}
    rows: dict[str, list] = {}
    for j, case, label, group, dense in jobs:
        words = [int(w) for w in outputs[j].split()]
        report = corrupt(fault, (words[0],) + tuple(unbits(w) for w in words[1:]))
        res = check(case, report, label, stats, dense)
        if res is None or group is None:
            continue
        kind, p, n = group
        rows.setdefault(kind, []).append((p, n, report, res))
    print(f"{len(session.calls)} calls in {session.seconds:.1f} s")
    print("statuses:", dict(sorted(stats.items())))

    def fmt(w):
        return "-" if w is None else f"{float(w):.6g}"

    print("example k = 3: q, cells, status, bound, error found, eps, max |r| found")
    for p, n, rep, (bq, worst, eq, rmax, gq) in rows.get("example", []):
        print(f"  {p}, {n}, {rep[0]}, {rep[1]:.6g}, {fmt(worst)}, {rep[2]:.6g}, {fmt(rmax)}")
    print("toward resonance, 16 cells: k, q, status, gain, eps, bound, error found")
    for (k, q), n, rep, (bq, worst, eq, rmax, gq) in rows.get("sweep", []):
        print(f"  {k!r}, {q}, {rep[0]}, {rep[5]:.6g}, {rep[2]:.6g}, {rep[1]:.6g}, {fmt(worst)}")
    print("nominal forcing, k = sqrt(64 pi^2 - 0.02): candidate, cells, status, bound, error found, "
          "eps, max |r| found, d0, d1, gain")
    for p, n, rep, (bq, worst, eq, rmax, gq) in rows.get("nominal", []):
        print(f"  {p}, {n}, {rep[0]}, {rep[1]:.6g}, {fmt(worst)}, {rep[2]:.6g}, {fmt(rmax)}, "
              f"{rep[3]:.6g}, {rep[4]:.6g}, {rep[5]:.6g}")
    print("jumps: c, cells, status, bound, error found, eps, d0, d1")
    for kind in ("jump", "jump2"):
        for p, n, rep, (bq, worst, eq, rmax, gq) in rows.get(kind, []):
            print(f"  {kind} {p}, {n}, {rep[0]}, {rep[1]:.6g}, {fmt(worst)}, {rep[2]:.6g}, "
                  f"{rep[3]:.6g}, {rep[4]:.6g}")
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures")
        return 0 if failures else 1
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


def add_f(p: list[float], q: list[float]) -> list[float]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0.0) + (q[i] if i < len(q) else 0.0) for i in range(n)]


if __name__ == "__main__":
    sys.exit(main())
