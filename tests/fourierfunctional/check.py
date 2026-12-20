# /// script
# requires-python = ">=3.12"
# ///
"""The linear functional of one continuous Fourier layer, module fourierfunctional, against exact
rational arithmetic.

The quantity is G(z, x) = D + p F(x) + int_0^1 (q0 + q1 cos 2pi(t-x) + q2 sin 2pi(t-x)) F(t) dt for
the layer F(t) = b + w z(t) + int_0^1 (r + a cos 2pi(t-s) + c sin 2pi(t-s)) z(s) ds.  The script
checks, with Python's fractions and the standard library alone:

- identity: for random rational parameters and the functions z(s) = s^k (k = 0..3) and
  3 s^2 - sin 4 pi s, the quantity computed from the definitions equals the composed form
  D' + p' z(x) + int (q0' + q1' cos 2pi(t-x) + q2' sin 2pi(t-x)) z(t) dt at x in {0, 1/4, 1/2,
  3/4}, both in Q[kappa] with kappa = 1/(2 pi): integrals of t^k cos(2 pi m t) and t^k sin(2 pi m t)
  by integration by parts, products of sinusoids by the product formulas;
- program: the export's words on named and random inputs equal those of an independent Python
  model of the program, bit for bit; status 3 exactly for a nonfinite word or zlo > zhi; zero words
  on failure; status 0 when scale <= 2^880; for status 0 finite ordered ends that contain the ideal
  interval [center - radius, center + radius] and, when scale <= 2^880, lie within slack of it,
  all evaluated exactly;
- slack: the first slack expression of the design, 2^-44 (|D| + |p+q0| X + rho S) +
  2^-1050 (1 + X + S), fails on a recorded input, where the outward step of an exact zero is
  multiplied by the offset, and the slack of Claims.lean holds there;
- inclusion: for accepted inputs, the exact quantity for z = zlo, zhi, zlo + (zhi - zlo) s^k, and
  mid + rho cos(2 pi s), with pi enclosed by Machin's formula, lies in the export's interval at the
  four points;
- comparison: the widths of the export and of the direct evaluation, a Python model of
  directBound whose words on the two kernel cases equal those that Example.lean checks, against the
  exact radii of the two methods and the half-width of the exact range of G over continuous z.

With --fault NAME the script replaces the composed coefficients of its own reference by a wrong
formula (half: 1 in place of 1/2; sign-pc: +p c in q2'; sign-cross: c q1 - a q2 in q2'; swap: q1
and q2 exchanged in the projection; drop-bq0: D' = D + b p) and exits 0 only when both the identity
check and the program check detect it.  Usage: uv run tests/fourierfunctional/check.py [--jobs J]
[--fault NAME] HOST MODULE."""
import argparse
import concurrent.futures
import decimal
import math
import random
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

KIND = "list:i64,f64,f64"
INF = math.inf
NAN = math.nan
FAULTS = ["half", "sign-pc", "sign-cross", "swap", "drop-bq0"]


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


# The composed coefficients, with the seeded faults.

def compose(D, p, q0, q1, q2, b, w, r, a, c, fault=None):
    h = Q(1) if fault == "half" else Q(1, 2)
    if fault == "swap":
        q1, q2 = q2, q1
    Dp = D + b * p if fault == "drop-bq0" else D + b * (p + q0)
    pp = p * w
    q0p = p * r + (w + r) * q0
    q1p = p * a + w * q1 + h * (a * q1 + c * q2)
    cross = c * q1 - a * q2 if fault == "sign-cross" else a * q2 - c * q1
    pc = p * c if fault == "sign-pc" else -p * c
    q2p = pc + w * q2 + h * cross
    return Dp, pp, q0p, q1p, q2p


# Polynomials in kappa = 1/(2 pi) and functions of t in [0, 1].

def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0:
            del r[k]
    return r


def pscale(a, c):
    return {k: v * c for k, v in a.items() if v * c != 0}


def pmul(a, b):
    r = {}
    for i, u in a.items():
        for j, v in b.items():
            r[i + j] = r.get(i + j, 0) + u * v
    return {k: v for k, v in r.items() if v != 0}


def const(c):
    return {0: Q(c)} if c != 0 else {}


def fadd(f, g):
    r = dict(f)
    for key, v in g.items():
        r[key] = padd(r.get(key, {}), v)
        if not r[key]:
            del r[key]
    return r


def fscale(f, c):
    r = {}
    for key, v in f.items():
        q = pmul(v, c)
        if q:
            r[key] = q
    return r


def term(k, kind, m, coeff):
    if kind == "s" and m == 0:
        return {}
    if m < 0:
        m = -m
        if kind == "s":
            coeff = pscale(coeff, -1)
    return {(k, kind, m): coeff} if coeff else {}


def fmul(f, g):
    r = {}
    for (k1, s1, m1), u in f.items():
        for (k2, s2, m2), v in g.items():
            c = pscale(pmul(u, v), Q(1, 2))
            k = k1 + k2
            if s1 == "c" and s2 == "c":
                parts = [("c", m1 - m2, 1), ("c", m1 + m2, 1)]
            elif s1 == "s" and s2 == "s":
                parts = [("c", m1 - m2, 1), ("c", m1 + m2, -1)]
            elif s1 == "s" and s2 == "c":
                parts = [("s", m1 + m2, 1), ("s", m1 - m2, 1)]
            else:
                parts = [("s", m1 + m2, 1), ("s", m2 - m1, 1)]
            for kind, m, sg in parts:
                r = fadd(r, term(k, kind, m, pscale(c, sg)))
    return r


MEMO = {}


def moments(k, m):
    if (k, m) in MEMO:
        return MEMO[(k, m)]
    if k == 0:
        res = ({}, {})
    else:
        pc, ps = moments(k - 1, m)
        inv = {1: Q(1, m)}
        res = (pscale(pmul(inv, ps), -k), padd(pscale(inv, -1), pscale(pmul(inv, pc), k)))
    MEMO[(k, m)] = res
    return res


def integ(f):
    r = {}
    for (k, kind, m), v in f.items():
        if m == 0:
            val = const(Q(1, k + 1)) if kind == "c" else {}
        else:
            c, s = moments(k, m)
            val = c if kind == "c" else s
        r = padd(r, pmul(v, val))
    return r


TRIG = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1)}


def evalat(f, j):
    x = Q(j, 4)
    r = {}
    for (k, kind, m), v in f.items():
        cs, sn = TRIG[(m * j) % 4]
        r = padd(r, pscale(v, x ** k * (cs if kind == "c" else sn)))
    return r


ONE = const(1)
COS1 = {(0, "c", 1): ONE}
SIN1 = {(0, "s", 1): ONE}
UNIT = {(0, "c", 0): ONE}


def layer(z, b, w, r, a, c):
    m0, cz, sz = integ(z), integ(fmul(COS1, z)), integ(fmul(SIN1, z))
    f = fadd(fscale(UNIT, const(b)), fscale(z, const(w)))
    f = fadd(f, fscale(UNIT, pscale(m0, r)))
    f = fadd(f, fscale(COS1, padd(pscale(cz, a), pscale(sz, -c))))
    return fadd(f, fscale(SIN1, padd(pscale(sz, a), pscale(cz, c))))


def kernel_at(j, q0, q1, q2):
    cx, sx = TRIG[j % 4]
    f = fscale(UNIT, const(q0))
    f = fadd(f, fscale(COS1, const(q1 * cx - q2 * sx)))
    return fadd(f, fscale(SIN1, const(q1 * sx + q2 * cx)))


def functional(j, D, p, q0, q1, q2, g):
    return padd(padd(const(D), pscale(evalat(g, j), p)), integ(fmul(kernel_at(j, q0, q1, q2), g)))


def quantity(z, j, prm):
    D, p, q0, q1, q2, b, w, r, a, c = prm
    return functional(j, D, p, q0, q1, q2, layer(z, b, w, r, a, c))


def composed_quantity(z, j, prm, fault=None):
    Dp, pp, q0p, q1p, q2p = compose(*prm, fault=fault)
    return functional(j, Dp, pp, q0p, q1p, q2p, z)


def check_identity(fault=None) -> int:
    rng = random.Random(1)
    zs = [{(k, "c", 0): ONE} for k in range(4)]
    zs.append(fadd({(2, "c", 0): const(3)}, {(0, "s", 2): const(-1)}))
    bad = total = 0
    for _ in range(40):
        prm = [Q(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(10)]
        for z in zs:
            for j in range(4):
                total += 1
                if quantity(z, j, prm) != composed_quantity(z, j, prm, fault):
                    bad += 1
    print(f"identity: {total - bad} of {total} evaluations agree"
          + (f" (fault {fault})" if fault else ""))
    return bad


# pi by Machin's formula.

def arctan_inv(n, terms):
    s, x = Q(0), Q(1, n)
    for k in range(terms):
        s += (-1) ** k * x ** (2 * k + 1) / (2 * k + 1)
    rem = x ** (2 * terms + 1) / (2 * terms + 1)
    return s - rem, s + rem


A5, A239 = arctan_inv(5, 40), arctan_inv(239, 40)
PI_LO, PI_HI = 16 * A5[0] - 4 * A239[1], 16 * A5[1] - 4 * A239[0]
K_LO, K_HI = 1 / (2 * PI_HI), 1 / (2 * PI_LO)


def peval(poly):
    lo = hi = Q(0)
    for d, c in poly.items():
        v = [c * K_LO ** d, c * K_HI ** d]
        lo += min(v)
        hi += max(v)
    return lo, hi


# The program's model: the interval library's operations, rounding to nearest and one step out.

def finite(x):
    return math.isfinite(x)


def out(x, up):
    if not finite(x):
        return None
    y = math.nextafter(x, INF if up else -INF)
    return y if finite(y) else None


BAD = (1, 0.0, 0.0)


def point(x):
    return (0, x, x) if finite(x) else BAD


def add(a, b):
    if a[0] != 0 or b[0] != 0:
        return BAD
    lo, hi = out(a[1] + b[1], False), out(a[2] + b[2], True)
    return BAD if lo is None or hi is None else (0, lo, hi)


def sub(a, b):
    if a[0] != 0 or b[0] != 0:
        return BAD
    lo, hi = out(a[1] - b[2], False), out(a[2] - b[1], True)
    return BAD if lo is None or hi is None else (0, lo, hi)


def fmin(a, b):
    return a if a <= b else b


def fmax(a, b):
    return b if a <= b else a


def mul(a, b):
    if a[0] != 0 or b[0] != 0:
        return BAD
    corners = [(a[1], b[1]), (a[1], b[2]), (a[2], b[1]), (a[2], b[2])]
    los = [out(u * v, False) for u, v in corners]
    his = [out(u * v, True) for u, v in corners]
    if None in los or None in his:
        return BAD
    return (0, fmin(fmin(los[0], los[1]), fmin(los[2], los[3])),
            fmax(fmax(his[0], his[1]), fmax(his[2], his[3])))


def iabs(a):
    if a[0] != 0:
        return BAD
    if 0.0 <= a[1]:
        return a
    if a[2] <= 0.0:
        return (0, -a[2], -a[1])
    return (0, 0.0, fmax(-a[1], a[2]))


def make(lo, hi):
    return (0, lo, hi) if finite(lo) and finite(hi) and lo <= hi else BAD


def valid(v):
    return all(finite(t) for t in v) and v[0] <= v[1]


def model(v):
    zlo, zhi, b, w, r, a, c, d, p, q0, q1, q2 = v
    if not valid(v):
        return (3, 0.0, 0.0)
    P, W, R, A, C, Q0, Q1, Q2 = map(point, [p, w, r, a, c, q0, q1, q2])
    H = point(0.5)
    cP = mul(P, W)
    cQ0 = add(mul(P, R), mul(add(W, R), Q0))
    cQ1 = add(add(mul(P, A), mul(W, Q1)), mul(add(mul(A, Q1), mul(C, Q2)), H))
    cQ2 = add(sub(mul(W, Q2), mul(P, C)), mul(sub(mul(A, Q2), mul(C, Q1)), H))
    rho = mul(sub(point(zhi), point(zlo)), H)
    cen = add(point(d), mul(add(P, Q0), add(point(b), mul(add(W, R), add(point(zlo), rho)))))
    mags = add(add(iabs(cP), iabs(cQ0)), add(iabs(cQ1), iabs(cQ2)))
    e = mul(rho, mags)
    if e[0] != 0:
        return BAD
    res = add(cen, make(-e[2], e[2]))
    return res if res[0] == 0 else BAD


def direct(v):
    zlo, zhi, b, w, r, a, c, d, p, q0, q1, q2 = v
    if not valid(v):
        return (3, 0.0, 0.0)
    H = point(0.5)
    rho = mul(sub(point(zhi), point(zlo)), H)
    if rho[0] != 0:
        return BAD
    z, osc = make(zlo, zhi), make(-rho[2], rho[2])
    f = add(add(add(point(b), mul(point(w), z)), mul(point(r), z)),
            add(mul(point(a), osc), mul(point(c), osc)))
    if f[0] != 0:
        return BAD
    rf = mul(sub(point(f[2]), point(f[1])), H)
    if rf[0] != 0:
        return BAD
    oscf = make(-rf[2], rf[2])
    g = add(add(add(point(d), mul(point(p), f)), mul(point(q0), f)),
            add(mul(point(q1), oscf), mul(point(q2), oscf)))
    return g if g[0] == 0 else BAD


# Exact quantities of the specification at the input's reals.

def reals(v):
    return [Q(t) for t in v]


def exact_terms(v, fault=None):
    zl, zh, b, w, r, a, c, D, p, q0, q1, q2 = reals(v)
    Dp, pp, q0p, q1p, q2p = compose(D, p, q0, q1, q2, b, w, r, a, c, fault)
    rho = (zh - zl) / 2
    center = Dp + (pp + q0p) * (zl + zh) / 2
    radius = rho * (abs(pp) + abs(q0p) + abs(q1p) + abs(q2p))
    mass = 1 + sum(abs(t) for t in [b, w, r, a, c, D, p, q0, q1, q2])
    scale = (1 + abs(zl) + abs(zh)) * mass ** 2
    terms = (abs(p) * abs(w) + abs(p) * abs(r) + abs(w + r) * abs(q0) + abs(p) * abs(a)
             + abs(w) * abs(q1) + (abs(a) * abs(q1) + abs(c) * abs(q2)) / 2 + abs(p) * abs(c)
             + abs(w) * abs(q2) + (abs(a) * abs(q2) + abs(c) * abs(q1)) / 2)
    X = abs(b) + abs(w + r) * (abs(zl) + abs(zh))
    slack = (abs(D) + abs(p + q0) * X + rho * terms) / Q(2) ** 44 + scale / Q(2) ** 1050
    first = (abs(D) + abs(p + q0) * X + rho * terms) / Q(2) ** 44 + (1 + X + terms) / Q(2) ** 1050
    return dict(center=center, radius=radius, scale=scale, slack=slack, first=first, rho=rho,
                composed=(Dp, pp, q0p, q1p, q2p), terms=terms)


def check_result(v, res, fault=None) -> list[str]:
    status, lo, hi = res
    errs = []
    ok = valid(v)
    if (status == 3) != (not ok):
        errs.append(f"status {status} for valid={ok}")
    if status not in (0, 1, 3):
        errs.append(f"status {status}")
    if status != 0 and (bits(lo) != 0 or bits(hi) != 0):
        errs.append("nonzero words on failure")
    if not ok:
        return errs
    t = exact_terms(v, fault)
    if t["scale"] <= Q(2) ** 880 and status != 0:
        errs.append("rejected within the range")
    if status == 0:
        if not (finite(lo) and finite(hi) and lo <= hi):
            errs.append("ends not finite and ordered")
            return errs
        L, Hh = Q(lo), Q(hi)
        if not (L <= t["center"] - t["radius"] and t["center"] + t["radius"] <= Hh):
            errs.append("ideal interval not contained")
        if t["scale"] <= Q(2) ** 880:
            if not (t["center"] - t["radius"] - t["slack"] <= L
                    and Hh <= t["center"] + t["radius"] + t["slack"]):
                errs.append("an end outside the slack")
    return errs


# The inputs.

def named_inputs():
    T = 2.0 ** 290
    return [
        ("mode", [-1000.0, 1000.0, 0.0, 1.0, 0.0, -2.0, 0.0, 0.0, 0.0, 0.0, 0.75, 0.5]),
        ("mix", [-1000.0, 1000.0, 3.0, 0.0, 0.5, 1.0, 1.0, 0.25, 1.0, -1.0, -2.0, 0.0]),
        ("generic", [-1.5, 2.25, 0.5, 1.25, -0.75, 0.3, -0.6, 0.1, 0.7, 0.2, -0.4, 0.9]),
        ("zeroavg", [-2.0, 3.0, 1.0, 0.5, 0.25, -1.5, 2.0, 0.0, 0.0, 0.0, 1.0, -1.0]),
        ("sineonly", [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.5, 0.0, 0.0, 0.0, 0.0, 1.0]),
        ("constmode", [0.0, 1.0, 2.0, 1.0, -1.0, 0.5, 0.25, 0.0, 0.0, 1.0, 0.0, 0.0]),
        ("pointmean", [0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0, 0.0, 0.0]),
        ("offset60", [2.0 ** 60, 2.0 ** 60 + 256, 3.0, 1.0, -1.0, 0.5, 0.25, 0.0, 0.0, 1.0, 0.0,
                      0.0]),
        ("offset60pm", [2.0 ** 60, 2.0 ** 60 + 256, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0, 0.0,
                        0.0]),
        ("offset40", [2.0 ** 40, 2.0 ** 40, 0.5, 1.0, 0.25, 0.5, 0.5, 1.0, 0.5, 0.5, 0.5, 0.5]),
        ("thin30", [2.0 ** 30, 2.0 ** 30, 0.0, 1.0, -1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]),
        ("thin", [0.3, 0.3, 1.0, 2.0, -0.5, 0.25, 0.75, -1.0, 0.5, 1.5, -0.25, 0.125]),
        ("zeros", [0.0, -0.0] + [1.0] * 10),
        ("negzeros", [-0.0, 0.0] + [1.0] * 10),
        ("subnormal", [5e-324, 1e-320, 5e-324, 1e-310, -5e-324, 2e-315, 3e-320, -1e-322, 7e-324,
                       1e-319, -2e-320, 4e-324]),
        ("threshold", [-T, T] + [T] * 10),
        ("negthreshold", [-T, T] + [-T] * 10),
        ("overflow", [-1e300, 1e300] + [1e300] * 10),
        ("rangeoverflow", [-1.7976931348623157e308, 1.7976931348623157e308, 0.0, 1.0, 0.0, 0.0,
                           0.0, 0.0, 1.0, 0.0, 0.0, 0.0]),
        ("reversed", [1.0, 0.0] + [1.0] * 10),
        ("reversedulp", [1.0000000000000002, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0,
                         0.0]),
        ("large", [-3e100, 5e100, 2e50, -1e40, 3e45, 1e60, -2e55, 1e120, 3e30, -4e35, 2e38,
                   -1e33]),
        ("tiny", [-1e-100, 2e-100, 1e-200, 3e-150, -2e-160, 1e-170, 4e-180, -1e-250, 2e-120,
                  -3e-130, 5e-110, 7e-140]),
    ]


def random_inputs(n):
    rng = random.Random(7)

    def word():
        e = rng.choice([0, 0, 0, 1, 2, 10, 40, 100, 250, 290, -10, -100, -250, -1000, -1070])
        return rng.choice([-1, 1]) * rng.random() * 2.0 ** e
    xs = []
    for i in range(n):
        v = [word() for _ in range(12)]
        for k in range(2, 12):
            if rng.random() < 0.15:
                v[k] = 0.0
        if rng.random() < 0.3:
            v[1] = v[0]
        if rng.random() < 0.3:
            v[9] = -v[8]
        if rng.random() < 0.3:
            v[4] = -v[3]
        if v[0] > v[1]:
            v[0], v[1] = v[1], v[0]
        xs.append((f"random{i}", v))
    for k in range(12):
        for bad in [NAN, INF, -INF]:
            v = list(named_inputs()[2][1])
            v[k] = bad
            xs.append((f"nonfinite{k}", v))
    return xs


class Host:
    def __init__(self, host, module, work, jobs):
        self.host, self.module, self.jobs = host, str(Path(work) / "m.cwasm"), jobs
        subprocess.run([host, "compile", module, self.module], check=True)

    def calls(self, inputs):
        def one(v):
            cmd = [self.host, "call", self.module, "layerFunctional", KIND] + \
                  [f"f64:{bits(t)}" for t in v]
            out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
            w = [int(t) for t in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
            return (w[0], unbits(w[1]), unbits(w[2]))
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, inputs))


def check_program(results, inputs, fault=None) -> int:
    bad = 0
    for (name, v), res in zip(inputs, results):
        m = model(v)
        if not fault and (m[0], bits(m[1]), bits(m[2])) != (res[0], bits(res[1]), bits(res[2])):
            print(f"FAIL {name}: module {res} model {m}")
            bad += 1
        errs = check_result(v, res, fault)
        if errs:
            if not fault:
                print(f"FAIL {name}: {', '.join(errs)}")
            bad += 1
    print(f"program: {len(inputs) - bad} of {len(inputs)} inputs meet every clause"
          + (f" (fault {fault})" if fault else ""))
    return bad


def check_slack_forms(results, inputs) -> int:
    bad = 0
    found_first = False
    worst = (Q(0), None)
    for (name, v), res in zip(inputs, results):
        if not valid(v) or res[0] != 0:
            continue
        t = exact_terms(v)
        L, H = Q(res[1]), Q(res[2])
        dist = max(t["center"] - t["radius"] - L, H - t["center"] - t["radius"])
        if dist > t["first"]:
            found_first = True
            print(f"slack: the first expression fails on {name}: distance {float(dist):.3e} > "
                  f"{float(t['first']):.3e}; the slack of Claims.lean is {float(t['slack']):.3e}")
        if dist > t["slack"]:
            bad += 1
        if t["scale"] <= Q(2) ** 880 and dist / t["slack"] > worst[0]:
            worst = (dist / t["slack"], name)
    print(f"slack: the largest distance of an end from the ideal interval is {float(worst[0]):.4f} "
          f"of the slack, on {worst[1]}")
    if not found_first:
        print("FAIL slack: no input violates the first slack expression")
        bad += 1
    return bad


def zfuncs(v):
    zl, zh = Q(v[0]), Q(v[1])
    mid, rho = (zl + zh) / 2, (zh - zl) / 2
    fs = [("zlo", {(0, "c", 0): const(zl)}), ("zhi", {(0, "c", 0): const(zh)})]
    for k in (1, 2):
        fs.append((f"s^{k}", fadd({(0, "c", 0): const(zl)}, {(k, "c", 0): const(zh - zl)})))
    fs.append(("cos", fadd({(0, "c", 0): const(mid)}, {(0, "c", 1): const(rho)})))
    return fs


def check_inclusion(results, inputs) -> int:
    bad = checked = 0
    for (name, v), res in zip(inputs, results):
        if res[0] != 0 or name.startswith("random") or name in ("threshold", "negthreshold"):
            continue
        zl, zh, b, w, r, a, c, D, p, q0, q1, q2 = reals(v)
        prm = (D, p, q0, q1, q2, b, w, r, a, c)
        for fname, z in zfuncs(v):
            for j in range(4):
                lo, hi = peval(quantity(z, j, prm))
                checked += 1
                if not (Q(res[1]) <= lo and hi <= Q(res[2])):
                    print(f"FAIL inclusion {name} z={fname} x={j}/4")
                    bad += 1
    print(f"inclusion: {checked - bad} of {checked} exact quantities lie in the export's intervals")
    return bad


def mean_abs(alpha, R):
    """The mean of |alpha + R cos theta| over a period, in decimal arithmetic for the report."""
    decimal.getcontext().prec = 50
    a, R = abs(decimal.Decimal(alpha)), decimal.Decimal(R)
    if R == 0 or a >= R:
        return a
    x = a / R
    asin = decimal.Decimal(math.asin(float(x)))
    pi = decimal.Decimal(math.pi)
    return 2 / pi * ((R * R - a * a).sqrt() + a * asin)


def comparison(results, inputs) -> int:
    bad = 0
    kernel = {"mode": (13883836789136818186, 4660464752282042378),
              "mix": (13890095071883165703, 4666723309906296839)}
    for name, (wl, wh) in kernel.items():
        v = dict(inputs)[name]
        d = direct(v)
        if (bits(d[1]), bits(d[2])) != (wl, wh):
            print(f"FAIL direct model on {name}: {d} against the kernel's words")
            bad += 1
    print("comparison (widths; exact radii are of the methods in exact arithmetic):")
    print(f"  {'input':<12} {'export':>11} {'direct':>11} {'2 R_P':>11} {'2 R_D':>11} "
          f"{'range':>11} {'export/range':>12}")
    for (name, v), res in zip(inputs, results):
        if name.startswith("random") or name.startswith("nonfinite") or res[0] != 0:
            continue
        zl, zh, b, w, r, a, c, D, p, q0, q1, q2 = reals(v)
        t = exact_terms(v)
        Dp, pp, q0p, q1p, q2p = t["composed"]
        rho = t["rho"]
        RD = rho * (abs(w) + abs(r) + abs(a) + abs(c)) * (abs(p) + abs(q0) + abs(q1) + abs(q2))
        Rr = float(rho) * (abs(float(pp)) + float(mean_abs(float(q0p),
                                                          math.hypot(float(q1p), float(q2p)))))
        d = direct(v)
        width = res[2] - res[1]
        dw = d[2] - d[1] if d[0] == 0 else float("nan")
        ratio = width / (2 * Rr) if Rr > 0 else float("inf")
        print(f"  {name:<12} {width:11.3e} {dw:11.3e} {2 * float(t['radius']):11.3e} "
              f"{2 * float(RD):11.3e} {2 * Rr:11.3e} {ratio:12.4f}")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--fault", choices=FAULTS)
    ap.add_argument("host")
    ap.add_argument("module")
    args = ap.parse_args()
    inputs = named_inputs() + random_inputs(150)
    with tempfile.TemporaryDirectory() as work:
        host = Host(args.host, args.module, work, max(1, args.jobs))
        results = host.calls([v for _, v in inputs])
    if args.fault:
        a = check_identity(args.fault)
        b = check_program(results, inputs, args.fault)
        if a == 0 or b == 0:
            print(f"FAIL fault {args.fault} not detected")
            sys.exit(1)
        print(f"fault {args.fault} detected")
        return
    bad = check_identity()
    bad += check_program(results, inputs)
    bad += check_slack_forms(results, inputs)
    bad += check_inclusion(results, inputs)
    bad += comparison(results, inputs)
    statuses = {}
    for r in results:
        statuses[r[0]] = statuses.get(r[0], 0) + 1
    print(f"statuses: {dict(sorted(statuses.items()))} over {len(inputs)} inputs")
    if bad:
        print(f"FAIL {bad} failures")
        sys.exit(1)


if __name__ == "__main__":
    main()
