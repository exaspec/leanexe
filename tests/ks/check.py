# /// script
# requires-python = ">=3.12"
# ///
"""The Kuramoto-Sivashinsky checker's module against rigorous rational arithmetic.

Calls the export ksCheck of build/verified/ks.wasm in the Wasmtime host on known solutions with
perturbed candidates over short and long horizons, candidates for a manufactured solution, a
Fourier-Galerkin candidate, random trigonometric polynomials, steep slopes, overflow, and invalid
input.  The check evaluates the input check in Python's fractions.  For status 0 and 2 it computes,
at sample points, rational enclosures of the residual r = v_t + v v_x + v_xx + v_xxxx - f and of
-v_x / 2, with pi from Machin's formula and cos and sin from Taylor series with their remainders,
and requires: resid^2 >= L |r|^2 for every lower end of |r|; init^2 >= the exact Parseval norm of
v(., 0) - u0; growth >= every lower end of -v_x / 2; bound >= init exp(T/4), the growth that the
estimate's rate lambda >= 1/4 forces; and status 0 exactly when bound <= tol.  For a case with a
known solution that is a trigonometric polynomial it requires bound^2 >= the exact Parseval norm of
v(t) - u(t) at sample times.  For the manufactured and the Galerkin cases it compares bound with
an error estimate from binary64 arithmetic, which is no enclosure.  Prints each case's bounds and
ratios.  Usage: uv run tests/ks/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with
--jobs N and four without.  Fails on any violated claim or unexpected status."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction as Fr
from pathlib import Path


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


# ---------------------------------------------------------------- rational intervals

class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo, self.hi = Fr(lo), Fr(lo if hi is None else hi)

    def __add__(a, b):
        b = b if isinstance(b, I) else I(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-(b if isinstance(b, I) else I(b)))

    def __rsub__(a, b):
        return I(b) - a

    def __mul__(a, b):
        b = b if isinstance(b, I) else I(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(min(p), max(p))

    __rmul__ = __mul__

    def mag_lower(a) -> Fr:
        """The least |y| over the interval."""
        if a.lo > 0:
            return a.lo
        if a.hi < 0:
            return -a.hi
        return Fr(0)


def arctan_inv(m: int, terms: int) -> I:
    """arctan(1/m) by its alternating series with the next term's magnitude as the error."""
    s = Fr(0)
    for k in range(terms):
        s += Fr((-1) ** k, (2 * k + 1) * m ** (2 * k + 1))
    err = Fr(1, (2 * terms + 1) * m ** (2 * terms + 1))
    return I(s - err, s + err)


def dyadic_out(a: I, bits_: int) -> I:
    """An interval with dyadic ends of 2^-bits_ that contains `a`."""
    sc = 2 ** bits_
    return I(Fr(math.floor(a.lo * sc), sc), Fr(math.ceil(a.hi * sc), sc))


PI = dyadic_out(16 * arctan_inv(5, 40) - 4 * arctan_inv(239, 20), 120)


def taylor_cos_sin(m: Fr, terms: int = 40):
    """Enclosures of cos m and sin m for |m| <= 4 from Taylor series with remainder bounds."""
    c, s, term = Fr(0), Fr(0), Fr(1)
    for j in range(2 * terms + 2):
        if j > 0:
            term = term * m / j
        if j % 4 == 0:
            c += term
        elif j % 4 == 1:
            s += term
        elif j % 4 == 2:
            c -= term
        else:
            s -= term
    rem = abs(term * m / (2 * terms + 2)) * 2
    return I(c - rem, c + rem), I(s - rem, s + rem)


_TRIG: dict = {}


def cos_sin_pi(rho: Fr):
    """Enclosures of cos(pi rho) and sin(pi rho) for rational rho: the Taylor series at a dyadic
    point m of 2^-90 near pi rho, widened by the distance of m from the interval of pi rho, since
    cos and sin have the Lipschitz constant 1."""
    if rho in _TRIG:
        return _TRIG[rho]
    r = rho - 2 * math.floor((rho + 1) / 2)  # now in [-1, 1)
    th = PI * r
    sc = 2 ** 90
    m = Fr(round((th.lo + th.hi) / 2 * sc), sc)
    rad = max(abs(th.hi - m), abs(m - th.lo))
    c, s = taylor_cos_sin(m)
    out = (I(c.lo - rad, c.hi + rad), I(s.lo - rad, s.hi + rad))
    _TRIG[rho] = out
    return out


def exp_lower(x: Fr, terms: int = 60) -> Fr:
    """A lower bound of exp x for x >= 0: a partial sum of its series."""
    s, term = Fr(0), Fr(1)
    for j in range(terms):
        s += term
        term = term * x / (j + 1)
    return s


# ---------------------------------------------------------------- the host

class Session:
    """Calls of ksCheck, run with the host's `call` mode, `jobs` at a time, on the module that the
    host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.module, self.jobs = host, str(Path(module).with_suffix(".cwasm")), jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def call(self, c: "Case") -> None:
        arr = lambda xs: "array-u64:" + ",".join(str(bits(x)) for x in xs)
        args = [f"f64:{bits(c.L)}", f"f64:{bits(c.T)}", f"f64:{bits(c.tol)}"] + \
            [f"i64:{w}" for w in (c.K, c.n, c.nx, c.nt)] + [arr(c.v), arr(c.f), arr(c.u0)]
        self.calls.append([self.host, "call", self.module, "ksCheck",
                           "list:i64,f64,f64,f64,f64"] + args)

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


class Case:
    def __init__(self, name, L, T, tol, K, n, nx, nt, v, f, u0, exact=None, estimate=None,
                 expect=None, allow3=False):
        self.name, self.L, self.T, self.tol = name, L, T, tol
        self.K, self.n, self.nx, self.nt = K, n, nx, nt
        self.v, self.f, self.u0 = v, f, u0
        self.exact = exact        # coefficients of a known solution, a function of t
        self.estimate = estimate  # a function (x, t) -> float of a reference solution
        self.expect = expect
        self.allow3 = allow3      # status 3 is acceptable: an interval operation may overflow


def valid(c: Case) -> bool:
    if not all(math.isfinite(x) for x in (c.L, c.T, c.tol)):
        return False
    if not (c.L > 0 and c.T > 0):
        return False
    if not (1 <= c.K <= 4096 and 1 <= c.n <= 4096 and 1 <= c.nx <= 65536 and 1 <= c.nt <= 65536):
        return False
    if not (len(c.v) == 2 * c.K * c.n and len(c.f) == 2 * c.K * c.n and len(c.u0) == 2 * c.K):
        return False
    return all(math.isfinite(x) for x in c.v + c.f + c.u0)


def row(c: Case, a: list[float], k: int, s: int) -> list[Fr]:
    return [Fr(a[(2 * k + s) * c.n + j]) for j in range(c.n)]


def poly(p: list[Fr], t: Fr) -> Fr:
    return sum((cj * t ** j for j, cj in enumerate(p)), Fr(0))


def dpoly(p: list[Fr], t: Fr) -> Fr:
    return sum((j * cj * t ** (j - 1) for j, cj in enumerate(p) if j > 0), Fr(0))


def series(c: Case, a: list[float], x: Fr, t: Fr):
    """Enclosures of the series of `a` and of its derivatives in x, x twice, x four times, and t
    at (x, t)."""
    L = Fr(c.L)
    w, wx, wxx, wxxxx, wt = I(0), I(0), I(0), I(0), I(0)
    for k in range(c.K):
        ck, sk = row(c, a, k, 0), row(c, a, k, 1)
        co, si = cos_sin_pi(2 * k * x / L)
        kw = 2 * k / L * PI
        kw2 = kw * kw
        A, B = poly(ck, t), poly(sk, t)
        w = w + co * A + si * B
        wx = wx + kw * (co * B - si * A)
        wxx = wxx - kw2 * (co * A + si * B)
        wxxxx = wxxxx + kw2 * kw2 * (co * A + si * B)
        wt = wt + co * dpoly(ck, t) + si * dpoly(sk, t)
    return w, wx, wxx, wxxxx, wt


def parseval(c: Case, coef: list[tuple[Fr, Fr]]) -> Fr:
    """∫₀ᴸ (Σ_k a_k cos(k ω x) + b_k sin(k ω x))² exactly."""
    L = Fr(c.L)
    return L * (coef[0][0] ** 2 + sum((a * a + b * b for a, b in coef[1:]), Fr(0)) / 2)


def check_case(c: Case, words: list[int]) -> tuple[bool, str]:
    status = words[0]
    rho, init, growth, B = (unbits(w) for w in words[1:5])
    if not valid(c):
        return status == 1, f"status {status}, expected 1"
    if c.expect is not None:
        return status == c.expect, f"status {status}, expected {c.expect}"
    if status == 3 and c.allow3:
        return True, "status 3"
    if status not in (0, 2):
        return False, f"status {status} on valid input"
    if not all(math.isfinite(x) for x in (rho, init, growth, B)):
        return False, "nonfinite bound"
    R, D0, G, BB = (Fr(x) for x in (rho, init, growth, B))
    L, T = Fr(c.L), Fr(c.T)
    problems = []
    xs = [L * i / 24 for i in range(24)]
    ts = [T * j / 4 for j in range(5)]
    rmax, gmax = Fr(0), Fr(0)
    for x in xs:
        for t in ts:
            v, vx, vxx, vxxxx, vt = series(c, c.v, x, t)
            f = series(c, c.f, x, t)[0]
            r = vt + v * vx + vxx + vxxxx - f
            rmax = max(rmax, r.mag_lower())
            gmax = max(gmax, (-vx * Fr(1, 2)).lo)
    if R * R < L * rmax * rmax:
        problems.append("residual bound")
    if G < gmax:
        problems.append("growth bound")
    diff0 = [(Fr(c.v[2 * k * c.n]) - Fr(c.u0[2 * k]), Fr(c.v[(2 * k + 1) * c.n]) - Fr(c.u0[2 * k + 1]))
             for k in range(c.K)]
    e0 = parseval(c, diff0)
    if D0 * D0 < e0:
        problems.append("initial bound")
    if BB < D0 * exp_lower(T / 4):
        problems.append("growth of the bound")
    if (status == 0) != (BB <= Fr(c.tol)):
        problems.append("tolerance")
    rsamp = float(rmax) * math.sqrt(c.L)
    note = f"resid {rho:.3e} ({rho / rsamp if rsamp else math.inf:.3g}x)  init {init:.3e}  " \
        f"growth {growth:.3e}  bound {B:.3e}  status {status}"
    if c.exact is not None:
        err = Fr(0)
        for t in ts:
            u = c.exact(t)
            coef = [(poly(row(c, c.v, k, 0), t) - u[k][0], poly(row(c, c.v, k, 1), t) - u[k][1])
                    for k in range(c.K)]
            err = max(err, parseval(c, coef))
        if BB * BB < err:
            problems.append("solution error")
        e = math.sqrt(float(err))
        note += f"  |v-u| {e:.3e} (B {B / e if e else math.inf:.3g}x)"
    if c.estimate is not None:
        est = 0.0
        for t in ts:
            s = 0.0
            for i in range(64):
                x = c.L * (i + 0.5) / 64
                v = series(c, c.v, Fr(x), Fr(t))[0]
                vv = float((v.lo + v.hi) / 2)
                s += (vv - c.estimate(x, float(t))) ** 2 * c.L / 64
            est = max(est, math.sqrt(s))
        if B < est * 0.9:
            problems.append("solution error estimate")
        note += f"  |v-u| about {est:.3e} (B {B / est if est else math.inf:.3g}x)"
    return not problems, ", ".join(problems) if problems else note


# ---------------------------------------------------------------- cases

TWO_PI = 6.283185307179586


def drift(q, T, L, nt, tol) -> Case:
    v = [1.0, 0.5 + q, 0.0, 0.0]
    exact = lambda t: [(Fr(1) + t / 2, Fr(0))]
    return Case(f"1 + t/2 with the slope 1/2 + {q}, T {T}, L {L}, {nt} slabs", L, T, tol,
                1, 2, 1, nt, v, [0.5, 0.0, 0.0, 0.0], [1.0, 0.0], exact=exact)


def bump(L, q, nx, nt, tol) -> Case:
    exact = lambda t: [(Fr(1), Fr(0)), (Fr(0), Fr(0))]
    return Case(f"1 + {q} sin(2 pi x/L), L {L:.6g}, mesh {nx}x{nt}", L, 1.0, tol, 2, 1, nx, nt,
                [1.0, 0.0, 0.0, q], [0.0] * 4, [1.0, 0.0, 0.0, 0.0], exact=exact)


def manufactured(L, a, nx, nt) -> Case:
    """u = a (1 + t) sin(w x) on period L with w = 2 pi/L, T = 1/2, and the source
    f = u_t + u u_x + u_xx + u_xxxx rounded to binary64."""
    w = 2 * math.pi / L
    # f = a (1 + (w^4 - w^2)(1 + t)) sin(wx) + a^2 (1 + t)^2 (w/2) sin(2wx)
    K, n = 3, 3
    f = [0.0] * (2 * K * n)
    f[(2 * 1 + 1) * n + 0] = a + a * (w ** 4 - w ** 2)
    f[(2 * 1 + 1) * n + 1] = a * (w ** 4 - w ** 2)
    f[(2 * 2 + 1) * n + 0] = a * a * w / 2
    f[(2 * 2 + 1) * n + 1] = a * a * w
    f[(2 * 2 + 1) * n + 2] = a * a * w / 2
    v = [0.0] * (2 * K * n)
    v[(2 * 1 + 1) * n + 0] = a
    v[(2 * 1 + 1) * n + 1] = a
    u0 = [0.0] * (2 * K)
    u0[2 * 1 + 1] = a
    est = lambda x, t: a * (1 + t) * math.sin(w * x)
    return Case(f"manufactured {a}(1 + t) sin(2 pi x/L), L {L}, mesh {nx}x{nt}", L, 0.5, 1.0,
                K, n, nx, nt, v, f, u0, estimate=est)


def galerkin(L: float, amp: float, T: float, modes: int, dt_steps: int):
    """The Fourier-Galerkin solution of u_t + u u_x + u_xx + u_xxxx = 0 on [0, L) with
    u0 = amp (sin(w x) + cos(2 w x)/2), w = 2 pi/L, by the pseudo-spectral method on 3 points per
    mode and RK4; returns the history of the cosine and sine coefficients."""
    N = 3 * modes
    w = 2 * math.pi / L
    grid = [L * i / N for i in range(N)]
    cosk = [[math.cos(w * k * x) for x in grid] for k in range(modes)]
    sink = [[math.sin(w * k * x) for x in grid] for k in range(modes)]
    lin = [(w * k) ** 2 - (w * k) ** 4 for k in range(modes)]

    def rhs(a, b):
        u = [sum(a[k] * cosk[k][i] + b[k] * sink[k][i] for k in range(modes)) for i in range(N)]
        ux = [sum(w * k * (b[k] * cosk[k][i] - a[k] * sink[k][i]) for k in range(modes))
              for i in range(N)]
        g = [u[i] * ux[i] for i in range(N)]
        da, db = [0.0] * modes, [0.0] * modes
        for k in range(modes):
            scale = 1.0 / N if k == 0 else 2.0 / N
            pc = scale * sum(g[i] * cosk[k][i] for i in range(N))
            ps = scale * sum(g[i] * sink[k][i] for i in range(N))
            da[k] = -pc + lin[k] * a[k]
            db[k] = -ps + lin[k] * b[k]
        return da, db

    a, b = [0.0] * modes, [0.0] * modes
    b[1] = amp
    a[2] = amp / 2
    h = T / dt_steps
    hist = [(0.0, a[:], b[:])]
    for step in range(dt_steps):
        k1 = rhs(a, b)
        k2 = rhs([a[i] + h / 2 * k1[0][i] for i in range(modes)], [b[i] + h / 2 * k1[1][i] for i in range(modes)])
        k3 = rhs([a[i] + h / 2 * k2[0][i] for i in range(modes)], [b[i] + h / 2 * k2[1][i] for i in range(modes)])
        k4 = rhs([a[i] + h * k3[0][i] for i in range(modes)], [b[i] + h * k3[1][i] for i in range(modes)])
        a = [a[i] + h / 6 * (k1[0][i] + 2 * k2[0][i] + 2 * k3[0][i] + k4[0][i]) for i in range(modes)]
        b = [b[i] + h / 6 * (k1[1][i] + 2 * k2[1][i] + 2 * k3[1][i] + k4[1][i]) for i in range(modes)]
        hist.append(((step + 1) * h, a[:], b[:]))
    return hist


def interp_monomial(ts: list[float], ys: list[float]) -> list[float]:
    """The coefficients of the polynomial through the points, by exact elimination."""
    n = len(ts)
    A = [[Fr(t) ** j for j in range(n)] + [Fr(y)] for t, y in zip(ts, ys)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fct = A[r][col] / A[col][col]
                A[r] = [A[r][i] - fct * A[col][i] for i in range(n + 1)]
    return [float(A[i][n] / A[i][i]) for i in range(n)]


def galerkin_case(L, amp, T, modes, degree, steps, nx, nt, tol) -> Case:
    hist = galerkin(L, amp, T, modes, steps)
    ref = galerkin(L, amp, T, 2 * modes, 4 * steps)
    n = degree + 1
    nodes = [T / 2 * (1 - math.cos(math.pi * (2 * i + 1) / (2 * n))) for i in range(n)]
    idx = [min(range(len(hist)), key=lambda s: abs(hist[s][0] - t)) for t in nodes]
    tn = [hist[s][0] for s in idx]
    v = [0.0] * (2 * modes * n)
    for k in range(modes):
        ca = interp_monomial(tn, [hist[s][1][k] for s in idx])
        cb = interp_monomial(tn, [hist[s][2][k] for s in idx])
        for j in range(n):
            v[2 * k * n + j] = ca[j]
            v[(2 * k + 1) * n + j] = cb[j]
    u0 = [0.0] * (2 * modes)
    u0[3] = amp
    u0[4] = amp / 2
    w = 2 * math.pi / L

    def est(x, t):
        s = min(range(len(ref)), key=lambda i: abs(ref[i][0] - t))
        _, a, b = ref[s]
        return sum(a[k] * math.cos(w * k * x) + b[k] * math.sin(w * k * x) for k in range(len(a)))
    return Case(f"Galerkin L {L}, amp {amp}, T {T}, {modes} modes, degree {degree}, "
                f"mesh {nx}x{nt}", L, T, tol, modes, n, nx, nt, v, [0.0] * (2 * modes * n),
                u0, estimate=est)


def random_case(rng: random.Random, i: int) -> Case:
    K, n = rng.randint(1, 3), rng.randint(1, 3)
    d = lambda: rng.randint(-64, 64) / 256
    v = [d() for _ in range(2 * K * n)]
    f = [d() for _ in range(2 * K * n)]
    u0 = [v[(2 * k + s) * n] + rng.choice([0.0, d() / 16]) for k in range(K) for s in (0, 1)]
    return Case(f"random {i}", rng.choice([1.0, 4.0, 8.0, TWO_PI]), rng.choice([0.125, 0.5]),
                rng.choice([1e-2, 1.0, 10.0]), K, n, rng.randint(1, 6), rng.randint(1, 4), v, f,
                u0, allow3=True)


def cases() -> list[Case]:
    inf, nan = math.inf, math.nan
    z = lambda k: [0.0] * k
    q = 2.0 ** -8
    out = [drift(q, 1.0, 1.0, 1, 2.0 ** -7), drift(q, 1.0, 1.0, 8, 2.0 ** -7),
           drift(-2.0 ** -10, 4.0, 2.0, 4, 1e-2),
           drift(q, 4.0, 1.0, 1, 1.0), drift(q, 16.0, 1.0, 1, 1.0), drift(q, 64.0, 1.0, 1, 1.0),
           drift(q, 64.0, 1.0, 64, 1.0),
           bump(TWO_PI, q, 1, 1, 0.25), bump(TWO_PI, q, 16, 4, 2.0 ** -5),
           bump(TWO_PI, q, 64, 4, 2.0 ** -5), bump(8.0, q, 64, 4, 2.0 ** -5),
           bump(1.0, q, 64, 4, 1.0),
           manufactured(8.0, 0.25, 32, 8), manufactured(8.0, 0.25, 128, 32),
           galerkin_case(22.0, 0.5, 1.0, 10, 8, 200, 64, 16, 1e-2),
           Case("a slope of 64 pi on one slab", 1.0, 1.0, 1.0, 2, 1, 2, 1,
                [0.0, 0.0, 0.0, 64.0], z(4), [0.0, 0.0, 0.0, 64.0]),
           Case("a slope of 512 pi on one slab, exp overflows", 1.0, 1.0, 1.0, 2, 1, 2, 1,
                [0.0, 0.0, 0.0, 512.0], z(4), [0.0, 0.0, 0.0, 512.0], expect=3),
           Case("subnormal coefficients", TWO_PI, 0.25, 1.0, 2, 1, 2, 1,
                [5e-324, -0.0, -0.0, 5e-324], z(4), z(4)),
           Case("overflow", 1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, 0.0, 0.0, 1e300], z(4), z(4),
                expect=3)]
    bad = [(0.0, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (-0.0, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (-1.0, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (nan, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (1.0, 0.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (1.0, inf, 1.0, 2, 1, 1, 1, z(4), z(4), z(4)),
           (1.0, 1.0, nan, 2, 1, 1, 1, z(4), z(4), z(4)),
           (1.0, 1.0, 1.0, 0, 1, 1, 1, [], [], []),
           (1.0, 1.0, 1.0, 4097, 1, 1, 1, [], [], []),
           (1.0, 1.0, 1.0, 2, 1, 0, 1, z(4), z(4), z(4)),
           (1.0, 1.0, 1.0, 2, 1, 1, 65537, z(4), z(4), z(4)),
           (1.0, 1.0, 1.0, 2, 1, 1, 1, z(3), z(4), z(4)),
           (1.0, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), z(3)),
           (1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, nan, 0.0, 0.0], z(4), z(4)),
           (1.0, 1.0, 1.0, 2, 1, 1, 1, z(4), z(4), [0.0, 0.0, -inf, 0.0])]
    out += [Case(f"invalid {i}", *b) for i, b in enumerate(bad)]
    rng = random.Random(20261205)
    out += [random_case(rng, i) for i in range(40)]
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
