# /// script
# requires-python = ">=3.12"
# ///
"""The jet module against exact rational arithmetic.

Calls the exports of build/verified/libjets.wasm in the Wasmtime host and checks each result with
Python's fractions, which read every binary64 word as its exact value.  For jetAdd and jetMul the
clauses of JetAddSpec and JetMulSpec of Library/Numerics/Interval/Jets/Spec.lean, transcribed here:
status 3 in every interval exactly for a malformed operand, an accepted result has valid operands,
each interval lies within the stated distance of exact interval arithmetic on the operands' ends,
and valid operands below the magnitude bounds are accepted.
For jets of polynomials on cells, built from exact ranges rounded outward, the results must contain
the exact value and derivatives of the sum, the product, and the affine image at sample points of
the cell.  For jetAffine the statuses, the distances of the interval affine maps, and acceptance.
For jetTanh the statuses, the range [-1, 1] of the value, acceptance, and, for jets of affine
functions on cells, the inclusion of tanh, its first, and its second derivative at sample points,
from enclosures of exp by Taylor series with Lagrange remainders.  A network of two affine layers
with a pointwise square between them measures the widths of the value and the derivatives against
the exact ranges as the cell shrinks, and a network with tanh between them measures the widths
against the spread of sampled values, with weights in the saturated range of tanh as well.  With
--fault NAME the results are corrupted before the checks (widen: an upper end of a product's second
derivative raised by 1; accept: status 0 in place of 1 for a product's value; sign: the second
derivative of a tanh jet negated; vec: the first derivatives of jetTanhVec and jetLayer negated;
sharp: an upper end of jetTanhSharp's second derivative raised by 1; loose: a lower end of
jetTanhSharp's second derivative lowered by one step), and the run succeeds only when the checks
detect the fault.  For jetTanhSharp the clauses of JetTanhSharpSpec of
Library/Numerics/Interval/Jets/SharpSpec.lean: the statuses, acceptance, the range [-1, 1] and the
distance 2^-47 of the value, and the distances E1 and E2 of the derivatives beyond the exact ranges
of the factors over the result's value interval; on jets of quadratics on cells the inclusion of
tanh and its derivatives at sample points; equality with jetTanh's value interval and first
derivative; each end of the second derivative at least as tight as jetTanh's when that one is
accepted; and the widths of both on the tanh network and on a network with two tanh layers.
jetLayer must equal jetAffine followed by jetTanhVec and by jetTanh on each coordinate, and contain
tanh of the layer and its derivatives at sampled points; jetTanhVec must report the statuses of
invalid and overflowing input.  Usage: uv run tests/jets/check.py [--jobs N] HOST MODULE
[--fault NAME].  It runs N calls at a time with --jobs N and four without.  Fails on any violated
clause."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

INF = float("inf")
JET = "list:i64,f64,f64,i64,f64,f64,i64,f64,f64"
VEC = "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"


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


def finite(x: float) -> bool:
    return math.isfinite(x)


# An interval is (status, lo, hi) with float ends; a jet is three intervals.

def ival(lo: float, hi: float) -> tuple[int, float, float]:
    return (0, lo, hi)


def jet_args(j) -> list[str]:
    return [w for (s, lo, hi) in j for w in (f"i64:{s}", f"f64:{bits(lo)}", f"f64:{bits(hi)}")]


def parse_jet(out: str):
    w = [int(x) for x in out.split()]
    return tuple((w[3 * k], unbits(w[3 * k + 1]), unbits(w[3 * k + 2])) for k in range(3))


def lo(i) -> Q:
    return Q(i[1])


def hi(i) -> Q:
    return Q(i[2])


def mag(i) -> Q:
    return max(abs(lo(i)), abs(hi(i)))


def mul_lo(i, j) -> Q:
    return min(lo(i) * lo(j), lo(i) * hi(j), hi(i) * lo(j), hi(i) * hi(j))


def mul_hi(i, j) -> Q:
    return max(lo(i) * lo(j), lo(i) * hi(j), hi(i) * lo(j), hi(i) * hi(j))


def near(r, l: Q, u: Q, e: Q) -> bool:
    return finite(r[1]) and finite(r[2]) and abs(lo(r) - l) <= e and abs(hi(r) - u) <= e


def accepted(j) -> bool:
    return all(c[0] == 0 for c in j)


def proper(c) -> bool:
    return c[0] == 0 and finite(c[1]) and finite(c[2]) and lo(c) <= hi(c)


def valid(j) -> bool:
    return all(proper(c) for c in j)


def small(j, bound: Q) -> bool:
    return valid(j) and all(mag(c) <= bound for c in j)


def well_formed(j) -> bool:
    return all(proper(c) or c[0] == 1 for c in j)


def check_status(operands, R, label: str) -> bool:
    """Status 3 in every interval exactly for a malformed operand, 0 or 1 otherwise."""
    ok_in = all(well_formed(j) for j in operands)
    if not ok_in:
        if not all(c[0] == 3 for c in R):
            fail(f"{label}: malformed operand without status 3")
        return False
    if not all(c[0] in (0, 1) for c in R):
        fail(f"{label}: status other than 0 or 1 for valid operands")
    return True


class Session:
    """Calls of the module's exports, `jobs` at a time, on the module that the host compiles once to
    MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, fault: str | None, jobs: int):
        self.host, self.module, self.fault = host, str(Path(module).with_suffix(".cwasm")), fault
        self.jobs = jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[tuple[str, list[str]]] = []

    def add(self, name: str, kind: str, args: list[str]) -> int:
        self.calls.append((name, [self.host, "call", self.module, name, kind] + args))
        return len(self.calls) - 1

    def run(self) -> list[str]:
        def one(call):
            name, command = call
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return corrupt(self.fault, name, out) if self.fault else out
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def corrupt(fault: str, name: str, out: str) -> str:
    if fault == "vec" and name in ("jetTanhVec", "jetLayer"):
        w = out.strip().split("\n")
        if w[0] == "0" and w[3] != "[]":
            lo_ = [unbits(int(x)) for x in w[3].strip()[1:-1].split(",")]
            hi_ = [unbits(int(x)) for x in w[4].strip()[1:-1].split(",")]
            w[3] = "[" + ", ".join(str(bits(-x)) for x in hi_) + "]"
            w[4] = "[" + ", ".join(str(bits(-x)) for x in lo_) + "]"
        return "\n".join(w) + "\n"
    if name not in ("jetMul", "jetTanh", "jetTanhSharp"):
        return out
    w = out.split()
    if fault == "sharp" and name == "jetTanhSharp" and w[6] == "0":
        w[8] = str(bits(unbits(int(w[8])) + 1.0))
        return "\n".join(w) + "\n"
    if fault == "loose" and name == "jetTanhSharp" and w[6] == "0":
        w[7] = str(bits(math.nextafter(unbits(int(w[7])), -math.inf)))
        return "\n".join(w) + "\n"
    if fault == "widen" and name == "jetMul" and w[6] == "0":
        w[8] = str(bits(unbits(int(w[8])) + 1.0))
    elif fault == "accept" and name == "jetMul" and w[0] == "1":
        w[0] = "0"
    elif fault == "sign" and name == "jetTanh" and w[6] == "0":
        lo_, hi_ = unbits(int(w[7])), unbits(int(w[8]))
        w[7], w[8] = str(bits(-hi_)), str(bits(-lo_))
    return "\n".join(w) + "\n"


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def check_add(A, B, R, label: str) -> None:
    check_status([A, B], R, label)
    if accepted(R):
        if not (valid(A) and valid(B)):
            fail(f"{label}: accepted sum of a rejected operand")
            return
        for a, b, r in zip(A, B, R):
            e = (mag(a) + mag(b)) / 2**51 + Q(1, 2**1074)
            if not near(r, lo(a) + lo(b), hi(a) + hi(b), e):
                fail(f"{label}: sum interval {r} not near the exact sum")
    if small(A, Q(2) ** 888) and small(B, Q(2) ** 888) and not accepted(R):
        fail(f"{label}: sum of small operands rejected")


def check_mul(A, B, R, label: str) -> None:
    check_status([A, B], R, label)
    if accepted(R):
        if not (valid(A) and valid(B)):
            fail(f"{label}: accepted product of a rejected operand")
            return
        (av, a1, a2), (bv, b1, b2) = A, B
        e0 = mag(av) * mag(bv) / 2**51 + Q(1, 2**1073)
        e1 = (mag(a1) * mag(bv) + mag(av) * mag(b1)) / 2**49 + Q(1, 2**1071)
        e2 = (mag(a2) * mag(bv) + 2 * mag(a1) * mag(b1) + mag(av) * mag(b2)) / 2**48 + \
            Q(1, 2**1068)
        if not near(R[0], mul_lo(av, bv), mul_hi(av, bv), e0):
            fail(f"{label}: value {R[0]} not near the exact product")
        if not near(R[1], mul_lo(a1, bv) + mul_lo(av, b1), mul_hi(a1, bv) + mul_hi(av, b1), e1):
            fail(f"{label}: first derivative {R[1]} not near the exact rule")
        l2 = mul_lo(a2, bv) + 2 * mul_lo(a1, b1) + mul_lo(av, b2)
        u2 = mul_hi(a2, bv) + 2 * mul_hi(a1, b1) + mul_hi(av, b2)
        if not near(R[2], l2, u2, e2):
            fail(f"{label}: second derivative {R[2]} not near the exact rule")
    if small(A, Q(2) ** 200) and small(B, Q(2) ** 200) and not accepted(R):
        fail(f"{label}: product of small operands rejected")


# Polynomials with rational coefficients, constant term first.

def peval(c: list[Q], t: Q) -> Q:
    s = Q(0)
    for x in reversed(c):
        s = s * t + x
    return s


def pderiv(c: list[Q]) -> list[Q]:
    return [k * x for k, x in enumerate(c)][1:] or [Q(0)]


def pmul(c: list[Q], d: list[Q]) -> list[Q]:
    r = [Q(0)] * (len(c) + len(d) - 1)
    for i, x in enumerate(c):
        for j, y in enumerate(d):
            r[i + j] += x * y
    return r


def prange(c: list[Q], a: Q, b: Q) -> tuple[Q, Q]:
    """The exact range of a polynomial of degree at most 2 on [a, b]."""
    pts = [a, b]
    if len(c) >= 3 and c[2] != 0:
        v = -c[1] / (2 * c[2])
        if a < v < b:
            pts.append(v)
    if len(c) > 3 and any(x != 0 for x in c[3:]):
        raise ValueError("degree above 2")
    vals = [peval(c, t) for t in pts]
    return min(vals), max(vals)


def poly_jet(c: list[Q], a: Q, b: Q):
    """The jet of a polynomial of degree at most 2 on [a, b], each exact range rounded outward."""
    out = []
    for p in (c, pderiv(c), pderiv(pderiv(c))):
        l, u = prange(p + [Q(0)] * 3, a, b)
        out.append(ival(down(l), up(u)))
    return tuple(out)


def contains(i, x: Q) -> bool:
    return i[0] == 0 and lo(i) <= x <= hi(i)


def outward(lo_: Q, hi_: Q, bits_: int = 200) -> tuple[Q, Q]:
    """[lo, hi] widened to dyadic rationals of `bits_` fractional bits."""
    s = 2 ** bits_
    return Q(math.floor(lo_ * s), s), Q(math.ceil(hi_ * s), s)


def exp_interval(q: Q) -> tuple[Q, Q]:
    """An enclosure of exp q from the Taylor series at q / 2^k with its Lagrange remainder, then k
    squarings."""
    k = 0
    while abs(q) > Q(1, 2) * 2 ** k:
        k += 1
    r = q / 2 ** k
    s, term = Q(0), Q(1)
    for i in range(40):
        s += term
        term = term * r / (i + 1)
    rem = 2 * abs(term)
    lo_, hi_ = outward(s - rem, s + rem)
    for _ in range(k):
        lo_, hi_ = outward(lo_ * lo_, hi_ * hi_)
    return lo_, hi_


def tanh_interval(q: Q) -> tuple[Q, Q]:
    e1, e2 = exp_interval(2 * q)
    return 1 - 2 / (e1 + 1), 1 - 2 / (e2 + 1)


def imul(a: tuple[Q, Q], b: tuple[Q, Q]) -> tuple[Q, Q]:
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(p), max(p)


def tanh_jet_at(t1: tuple[Q, Q], z1: Q, z2: Q):
    """Enclosures of y' = (1 - y^2) z1 and y'' = (1 - y^2)(z2 - 2 y z1^2) for y in t1."""
    y2 = imul(t1, t1) if t1[0] >= 0 or t1[1] <= 0 else (Q(0), max(t1[0] ** 2, t1[1] ** 2))
    s = (1 - y2[1], 1 - y2[0])
    d1 = imul(s, (z1, z1))
    inner = (z2 - 2 * t1[1] * z1 * z1, z2 - 2 * t1[0] * z1 * z1)
    inner = (min(inner), max(inner))
    return d1, imul(s, inner)


def encloses(i, rng: tuple[Q, Q]) -> str:
    if i[0] != 0:
        return "rejected"
    if lo(i) <= rng[0] and rng[1] <= hi(i):
        return "in"
    if rng[1] < lo(i) or hi(i) < rng[0]:
        return "out"
    return "?"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host, module, fault = args.host, args.module, args.fault
    session = Session(host, module, fault, args.jobs)
    jobs = []
    rng = random.Random(20261204)

    def dyadic(scale: int) -> float:
        return rng.randint(-1024, 1024) / 256.0 * 2.0 ** rng.randint(-scale, scale)

    def rand_jet():
        comps = []
        for _ in range(3):
            a, b = sorted((dyadic(8), dyadic(8)))
            comps.append(ival(a, b))
        if rng.random() < 0.05:
            k = rng.randrange(3)
            comps[k] = (1, 0.0, 0.0)
        if rng.random() < 0.03:
            k = rng.randrange(3)
            comps[k] = (0, 2.0 ** rng.randint(500, 1023), 2.0 ** 1023)
        return tuple(comps)

    special = [
        (ival(1.0, 2.0), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(-0.5, 0.25), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(3.0, 3.0), ival(0.0, 0.0), ival(0.0, 0.0)),
        (ival(-0.0, 0.0), ival(5e-324, 1e-323), ival(-1e-308, 1e-308)),
        (ival(2.0 ** 200, 2.0 ** 200), ival(-2.0 ** 200, 2.0 ** 200), ival(1.0, 2.0 ** 200)),
        (ival(1e300, 1e300), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(1.7976931348623157e308, 1.7976931348623157e308), ival(0.0, 0.0), ival(0.0, 0.0)),
    ]
    pairs = [(A, B) for A in special for B in special] + [(rand_jet(), rand_jet()) for _ in range(600)]
    for A, B in pairs:
        ka = session.add("jetAdd", JET, jet_args(A) + jet_args(B))
        km = session.add("jetMul", JET, jet_args(A) + jet_args(B))
        jobs.append(("pair", (A, B, ka, km)))

    # Polynomial jets on cells: f, g of degree at most 1, so f g has degree at most 2.
    poly_cases = []
    for _ in range(150):
        a = Q(rng.randint(-64, 64), 16)
        h = Q(1, 2 ** rng.randint(0, 6))
        f = [Q(rng.randint(-40, 40), 8), Q(rng.randint(-40, 40), 8)]
        g = [Q(rng.randint(-40, 40), 8), Q(rng.randint(-40, 40), 8)]
        A, B = poly_jet(f, a, a + h), poly_jet(g, a, a + h)
        ka = session.add("jetAdd", JET, jet_args(A) + jet_args(B))
        km = session.add("jetMul", JET, jet_args(A) + jet_args(B))
        poly_cases.append((f, g, a, h, ka, km))

    # Two layers on z(t) = t over cells of width h: y = W1 z + b1 (4 channels), s = y * y,
    # out = W2 s + b2.
    W1 = [1.5, -2.0, 0.75, 3.0]
    b1 = [0.25, 1.0, -0.5, 0.0]
    W2 = [0.5, -0.25, 1.0, 0.125]
    b2 = [2.0]
    net_jobs = []
    for h in (Q(1), Q(1, 4), Q(1, 16), Q(1, 64)):
        a = Q(1, 3)
        a_f, b_f = down(a), up(a + h)
        z = (ival(a_f, b_f), ival(1.0, 1.0), ival(0.0, 0.0))
        k1 = session.add("jetAffine", VEC, [
            "array-u64:" + ",".join(str(bits(w)) for w in W1),
            "array-u64:" + ",".join(str(bits(w)) for w in b1),
            f"array-u64:{bits(a_f)}", f"array-u64:{bits(b_f)}", f"array-u64:{bits(1.0)}",
            f"array-u64:{bits(1.0)}", f"array-u64:{bits(0.0)}", f"array-u64:{bits(0.0)}",
            "i64:4", "i64:1"])
        net_jobs.append((a, h, z, k1))

    # tanh jets: special operands, random ones, and jets of affine functions z = p t + q on cells.
    tanh_cases = special + [rand_jet() for _ in range(300)] + [
        (ival(-float("inf"), float("inf")), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(2.0, 1.0), ival(1.0, 1.0), ival(0.0, 0.0))]
    tanh_jobs = [(Z, session.add("jetTanh", JET, jet_args(Z))) for Z in tanh_cases]
    affine_tanh = []
    for _ in range(120):
        a = Q(rng.randint(-64, 64), 16)
        h = Q(1, 2 ** rng.randint(0, 6))
        p_, q_ = Q(rng.randint(-160, 160), 16), Q(rng.randint(-160, 160), 16)
        zl, zh = sorted((p_ * a + q_, p_ * (a + h) + q_))
        Z = (ival(down(zl), up(zh)), ival(float(p_), float(p_)), ival(0.0, 0.0))
        affine_tanh.append((p_, q_, a, h, session.add("jetTanh", JET, jet_args(Z))))

    outputs = session.run()

    for kind, data in jobs:
        A, B, ka, km = data
        label = f"A={A} B={B}"
        check_add(A, B, parse_jet(outputs[ka]), label)
        check_mul(A, B, parse_jet(outputs[km]), label)

    for Z, k in tanh_jobs:
        R = parse_jet(outputs[k])
        label = f"tanh of {Z}"
        if check_status([Z], R, label) and accepted(R):
            if not (Q(-1) <= lo(R[0]) and hi(R[0]) <= 1):
                fail(f"{label}: value {R[0]} outside [-1, 1]")
        if small(Z, Q(2) ** 200) and not accepted(R):
            fail(f"{label}: small operand rejected")
    tanh_ambiguous = 0
    for p_, q_, a, h, k in affine_tanh:
        R = parse_jet(outputs[k])
        if not accepted(R):
            fail(f"tanh of {p_} t + {q_} on [{a}, {a + h}] rejected")
            continue
        for j in range(9):
            t = a + h * j / 8
            th = tanh_interval(p_ * t + q_)
            d1, d2 = tanh_jet_at(th, p_, Q(0))
            for comp, rng_ in zip(R, (th, d1, d2)):
                verdict = encloses(comp, rng_)
                if verdict == "out":
                    fail(f"tanh of {p_} t + {q_} at {t}: {rng_} outside {comp}")
                elif verdict == "?":
                    tanh_ambiguous += 1

    for f, g, a, h, ka, km in poly_cases:
        S, P = parse_jet(outputs[ka]), parse_jet(outputs[km])
        fs = [x + y for x, y in zip(f, g)]
        fp = pmul(f, g)
        for j in range(9):
            t = a + h * j / 8
            for R, c, name in ((S, fs, "sum"), (P, fp, "product")):
                if not accepted(R):
                    fail(f"{name} of polynomial jets rejected")
                    continue
                for comp, p in zip(R, (c, pderiv(c), pderiv(pderiv(c)))):
                    if not contains(comp, peval(p, t)):
                        fail(f"{name} of {f} and {g} at {t}: {peval(p, t)} outside {comp}")

    # Second session: the pointwise squares and the second layer of the network.
    second = Session(host, module, fault, args.jobs)
    net2 = []
    for a, h, z, k1 in net_jobs:
        w = outputs[k1].split("\n")
        status = int(w[0])
        arrays = [[unbits(int(x)) for x in line.strip()[1:-1].split(",")] for line in w[1:7]]
        if status != 0:
            fail(f"network layer 1 at h = {h}: status {status}")
            continue
        ys = [tuple(ival(arrays[2 * k][i], arrays[2 * k + 1][i]) for k in range(3))
              for i in range(4)]
        ks = [second.add("jetMul", JET, jet_args(y) + jet_args(y)) for y in ys]
        net2.append((a, h, ks))
    out2 = second.run()
    second2 = Session(host, module, fault, args.jobs)
    net3 = []
    for a, h, ks in net2:
        sq = [parse_jet(out2[k]) for k in ks]
        if not all(accepted(s) for s in sq):
            fail(f"network squares at h = {h} rejected")
            continue
        arr = lambda k, e: "array-u64:" + ",".join(str(bits(s[k][e])) for s in sq)
        k2 = second2.add("jetAffine", VEC, [
            "array-u64:" + ",".join(str(bits(w)) for w in W2),
            "array-u64:" + ",".join(str(bits(w)) for w in b2),
            arr(0, 1), arr(0, 2), arr(1, 1), arr(1, 2), arr(2, 1), arr(2, 2), "i64:1", "i64:4"])
        net3.append((a, h, k2))
    out3 = second2.run()
    widths = []
    for a, h, k2 in net3:
        w = out3[k2].split("\n")
        if int(w[0]) != 0:
            fail(f"network layer 2 at h = {h}: status {w[0]}")
            continue
        ends = [Q(unbits(int(line.strip()[1:-1]))) for line in w[1:7]]
        # out(t) = sum_i W2_i (W1_i t + b1_i)^2 + b2, a quadratic in t.
        c = [Q(b2[0]), Q(0), Q(0)]
        for wi, vi, ui in zip(W2, W1, b1):
            c = [c[0] + Q(wi) * Q(ui) ** 2, c[1] + 2 * Q(wi) * Q(vi) * Q(ui),
                 c[2] + Q(wi) * Q(vi) ** 2]
        rows = []
        for k, p in enumerate((c, pderiv(c), pderiv(pderiv(c)))):
            l, u = prange(p + [Q(0)] * 3, a, a + h)
            lo_, hi_ = ends[2 * k], ends[2 * k + 1]
            if not (lo_ <= l and u <= hi_):
                fail(f"network at h = {h}: range [{l}, {u}] of derivative {k} outside [{lo_}, {hi_}]")
            rows.append((float(hi_ - lo_), float(u - l)))
        widths.append((h, rows))

    tanh_widths = run_tanh_net(host, module, fault, args.jobs)
    layer_calls = run_layers(host, module, fault, args.jobs)
    sharp = run_sharp(host, module, fault, args.jobs)
    if fault:
        print(f"seeded fault {fault}: {len(failures)} failures" +
              (f"; first: {failures[0][:200]}" if failures else ""))
        return 0 if failures else 1
    print(f"{len(session.calls) + len(second.calls) + len(second2.calls)} calls")
    print("network of two affine layers with squares: cell width, then for the value and the two "
          "derivatives the computed width and the exact range's width")
    for h, rows in widths:
        print(f"  {h}: " + "; ".join(f"{c:.6g} / {e:.6g}" for c, e in rows))
    print(f"tanh enclosures undecided at {tanh_ambiguous} sample points")
    print("network of two affine layers with tanh: weight scale, cell width, then for the value and "
          "the two derivatives the computed width and the spread of 17 sampled values")
    for scale, h, rows in tanh_widths:
        print(f"  {scale}, {h}: " + "; ".join(f"{c:.6g} / {e:.6g}" for c, e in rows))
    print(f"jetLayer and jetTanhVec: {layer_calls} calls")
    print_sharp(sharp)
    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def parse_vec(out: str):
    w = out.split("\n")
    status = int(w[0])
    arrays = [[unbits(int(x)) for x in line.strip()[1:-1].split(",")] if line.strip() != "[]" else []
              for line in w[1:7]]
    return status, arrays


def run_tanh_net(host: str, module: str, fault: str | None, jobs: int):
    """z(t) = t; y = W1 z + b1 (4 channels); u = tanh y; out = W2 u + b2, on cells [1/3, 1/3 + h],
    with W1 scaled by 1 and by 20 (saturated).  Each output jet must contain the values and
    derivatives at sampled points; returns the widths against the sampled spreads."""
    W1 = [Q(3, 2), Q(-2), Q(3, 4), Q(3)]
    b1 = [Q(1, 4), Q(1), Q(-1, 2), Q(0)]
    W2 = [Q(1, 2), Q(-1, 4), Q(1), Q(1, 8)]
    b2 = Q(2)
    results = []
    for scale in (1, 20):
        for h in (Q(1), Q(1, 4), Q(1, 16), Q(1, 64)):
            a = Q(1, 3)
            s1 = Session(host, module, fault, jobs)
            a_f, b_f = down(a), up(a + h)
            k1 = s1.add("jetAffine", VEC, [arr([float(w * scale) for w in W1]),
                                          arr([float(b * scale) for b in b1]),
                                          arr([a_f]), arr([b_f]), arr([1.0]), arr([1.0]),
                                          arr([0.0]), arr([0.0]), "i64:4", "i64:1"])
            st, ys = parse_vec(s1.run()[k1])
            if st != 0:
                fail(f"tanh network layer 1 at scale {scale}, h = {h}: status {st}")
                continue
            s2 = Session(host, module, fault, jobs)
            ks = [s2.add("jetTanh", JET, jet_args(tuple(ival(ys[2 * c][i], ys[2 * c + 1][i])
                                                         for c in range(3)))) for i in range(4)]
            us = [parse_jet(o) for o in (lambda outs: [outs[k] for k in ks])(s2.run())]
            if not all(accepted(u) for u in us):
                fail(f"tanh network tanh at scale {scale}, h = {h} rejected")
                continue
            s3 = Session(host, module, fault, jobs)
            k3 = s3.add("jetAffine", VEC, [arr([float(w) for w in W2]), arr([float(b2)]),
                                          arr([u[0][1] for u in us]), arr([u[0][2] for u in us]),
                                          arr([u[1][1] for u in us]), arr([u[1][2] for u in us]),
                                          arr([u[2][1] for u in us]), arr([u[2][2] for u in us]),
                                          "i64:1", "i64:4"])
            st, out = parse_vec(s3.run()[k3])
            if st != 0:
                fail(f"tanh network layer 2 at scale {scale}, h = {h}: status {st}")
                continue
            comps = [ival(out[2 * c][0], out[2 * c + 1][0]) for c in range(3)]
            samples = [[], [], []]
            for j in range(17):
                t = a + h * j / 16
                v, d1, d2 = (Q(0), Q(0)), (Q(0), Q(0)), (Q(0), Q(0))
                for w1, c1, w2 in zip(W1, b1, W2):
                    th = tanh_interval(scale * (w1 * t + c1))
                    e1, e2 = tanh_jet_at(th, scale * w1, Q(0))
                    v = (v[0] + min(w2 * th[0], w2 * th[1]), v[1] + max(w2 * th[0], w2 * th[1]))
                    d1 = (d1[0] + min(w2 * e1[0], w2 * e1[1]), d1[1] + max(w2 * e1[0], w2 * e1[1]))
                    d2 = (d2[0] + min(w2 * e2[0], w2 * e2[1]), d2[1] + max(w2 * e2[0], w2 * e2[1]))
                v = (v[0] + b2, v[1] + b2)
                for k, rng_ in enumerate((v, d1, d2)):
                    if encloses(comps[k], rng_) == "out":
                        fail(f"tanh network scale {scale}, h = {h}, t = {t}: derivative {k} {rng_} "
                             f"outside {comps[k]}")
                    samples[k].append((rng_[0] + rng_[1]) / 2)
            rows = [(float(hi(c) - lo(c)), float(max(sm) - min(sm))) for c, sm in zip(comps, samples)]
            results.append((scale, h, rows))
    return results


# ---- jetTanhSharp -------------------------------------------------------------------------------

def tanh_bounds(q: Q) -> tuple[Q, Q]:
    """Bounds of tanh q; beyond 40 in magnitude, tanh lies within 2^-100 of its limit."""
    if q > 40:
        return Q(1) - Q(1, 2 ** 100), Q(1)
    if q < -40:
        return Q(-1), Q(-1) + Q(1, 2 ** 100)
    return tanh_interval(q)


# 4/(3 sqrt 3) between two rationals 2^-120 apart
K_LO = Q(math.isqrt(16 * 2 ** 240 // 27), 2 ** 120)
K_HI = K_LO + Q(1, 2 ** 120)
assert K_LO ** 2 <= Q(16, 27) <= K_HI ** 2


def holds_crit(a: Q, b: Q) -> bool:
    """Whether [a, b] holds 1/sqrt 3."""
    return (a <= 0 or 3 * a * a <= 1) and b >= 0 and 3 * b * b >= 1


def slope_range(a: Q, b: Q) -> tuple[Q, Q]:
    """The exact range of 1 - t^2 on [a, b]."""
    hi_ = Q(1) if a <= 0 <= b else 1 - min(a * a, b * b)
    return 1 - max(a * a, b * b), hi_


def curv(t: Q) -> Q:
    return -2 * t * (1 - t * t)


def curv_range(a: Q, b: Q) -> tuple[Q, Q]:
    """Bounds of the range of -2t(1 - t^2) on [a, b], exact but for the irrational critical value,
    which K_LO and K_HI bracket on the outer side."""
    vals = [curv(a), curv(b)]
    lo_, hi_ = min(vals), max(vals)
    if holds_crit(a, b):
        lo_ = min(lo_, -K_HI)
    if holds_crit(-b, -a):
        hi_ = max(hi_, K_HI)
    return lo_, hi_


def sq_range(a: Q, b: Q) -> tuple[Q, Q]:
    lo_ = Q(0) if a <= 0 <= b else min(a * a, b * b)
    return lo_, max(a * a, b * b)


def check_sharp(Z, R, label: str) -> None:
    """The clauses of JetTanhSharpSpec of Library/Numerics/Interval/Jets/SharpSpec.lean."""
    if not check_status([Z], R, label):
        return
    if valid(Z) and mag(Z[1]) <= Q(2) ** 200 and mag(Z[2]) <= Q(2) ** 200 and not accepted(R):
        fail(f"{label}: valid operand with small derivatives rejected")
    if not accepted(R):
        return
    if not valid(Z):
        fail(f"{label}: accepted result of an operand that is not valid")
        return
    if not all(proper(c) for c in R):
        fail(f"{label}: accepted result with an improper interval")
        return
    y, d1, d2 = R
    if not (Q(-1) <= lo(y) and hi(y) <= 1):
        fail(f"{label}: value {y} outside [-1, 1]")
    D = Q(1, 2 ** 47)
    if lo(y) < tanh_bounds(lo(Z[0]))[0] - D or hi(y) > tanh_bounds(hi(Z[0]))[1] + D:
        fail(f"{label}: value {y} more than 2^-47 beyond the range of tanh")
    S = slope_range(lo(y), hi(y))
    C = curv_range(lo(y), hi(y))
    W = sq_range(lo(Z[1]), hi(Z[1]))
    e1 = imul(S, (lo(Z[1]), hi(Z[1])))
    a2, b2 = imul(C, W), imul(S, (lo(Z[2]), hi(Z[2])))
    e2 = (a2[0] + b2[0], a2[1] + b2[1])
    E1 = mag(Z[1]) / 2 ** 48 + Q(1, 2 ** 1072)
    E2 = (mag(Z[1]) ** 2 + mag(Z[2])) / 2 ** 45 + Q(1, 2 ** 1066)
    if lo(d1) < e1[0] - E1 or hi(d1) > e1[1] + E1:
        fail(f"{label}: first derivative {d1} more than E1 beyond {e1}")
    if lo(d2) < e2[0] - E2 or hi(d2) > e2[1] + E2:
        fail(f"{label}: second derivative {d2} more than E2 beyond {e2}")


def check_tight(R, T, label: str) -> None:
    """The clause that each end of jetTanhSharp's second derivative is at least as tight as the
    corresponding end of jetTanh's when that one is accepted."""
    if accepted(R) and T[2][0] == 0 and (lo(R[2]) < lo(T[2]) or hi(R[2]) > hi(T[2])):
        fail(f"{label}: second derivative {R[2]} not within jetTanh's {T[2]}")


def run_sharp(host: str, module: str, fault: str | None, jobs: int):
    """jetTanhSharp against JetTanhSharpSpec on special, random, and polynomial operands, beside
    jetTanh on the same operands, and the networks of run_tanh_net with both."""
    rng = random.Random(20261205)
    S = Session(host, module, fault, jobs)

    def dyadic(scale: int) -> float:
        return rng.randint(-1024, 1024) / 256.0 * 2.0 ** rng.randint(-scale, scale)

    def rand_jet():
        comps = []
        for k in range(3):
            a, b = sorted((dyadic(3 if k == 0 else 6), dyadic(3 if k == 0 else 6)))
            comps.append(ival(a, b))
        if rng.random() < 0.05:
            comps[rng.randrange(3)] = (1, 0.0, 0.0)
        return tuple(comps)

    c = 0.6584789484624084  # atanh(1/sqrt 3)
    special = [
        (ival(0.6, 0.7), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(-0.7, -0.6), ival(-1.0, 2.0), ival(-3.0, 1.0)),
        (ival(0.55, 1.3), ival(1.0, 1.0), ival(-10.0, 10.0)),
        (ival(-1.0, 1.0), ival(0.5, 0.5), ival(0.25, 0.25)),
        (ival(c, c), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(math.nextafter(c, 0), c), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(-c, -c), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(0.1, 0.2), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(20.0, 30.0), ival(1.0, 1.0), ival(0.0, 0.0)),
        (ival(-1e300, 1e300), ival(1.0, 1.0), ival(1.0, 1.0)),
        (ival(1e300, 1e300), ival(-2.0 ** 200, 2.0 ** 200), ival(-2.0 ** 200, 2.0 ** 200)),
        (ival(0.0, 0.0), ival(2.0 ** 201, 2.0 ** 201), ival(0.0, 0.0)),
        (ival(1.0, 2.0), ival(1.0, float("inf")), ival(0.0, 0.0)),
        (ival(2.0, 1.0), ival(1.0, 1.0), ival(0.0, 0.0)),
        ((1, 0.0, 0.0), ival(1.0, 1.0), ival(0.0, 0.0)),
    ]
    operands = special + [rand_jet() for _ in range(400)]
    calls = [(Z, S.add("jetTanhSharp", JET, jet_args(Z)), S.add("jetTanh", JET, jet_args(Z)))
             for Z in operands]
    # jets of quadratics z = r t^2 + p t + q on cells, so that z'' = 2r is not zero
    quad = []
    for _ in range(120):
        a = Q(rng.randint(-32, 32), 16)
        h = Q(1, 2 ** rng.randint(0, 6))
        cf = [Q(rng.randint(-64, 64), 32), Q(rng.randint(-96, 96), 32), Q(rng.randint(-64, 64), 32)]
        Z = poly_jet(cf, a, a + h)
        quad.append((cf, a, h, Z, S.add("jetTanhSharp", JET, jet_args(Z)),
                     S.add("jetTanh", JET, jet_args(Z))))
    out = S.run()
    narrower = wider = same = 0
    ratios = []
    for Z, ks, kt in calls:
        R, T = parse_jet(out[ks]), parse_jet(out[kt])
        check_sharp(Z, R, f"jetTanhSharp of {Z}")
        check_tight(R, T, f"jetTanhSharp of {Z}")
        if accepted(R) and accepted(T) and R[0] != T[0]:
            fail(f"jetTanhSharp of {Z}: value interval {R[0]} differs from jetTanh's {T[0]}")
    undecided = 0
    for cf, a, h, Z, ks, kt in quad:
        R, T = parse_jet(out[ks]), parse_jet(out[kt])
        label = f"jetTanhSharp of {cf} on [{a}, {a + h}]"
        check_sharp(Z, R, label)
        check_tight(R, T, label)
        if not accepted(R) or not accepted(T):
            fail(f"{label}: rejected")
            continue
        for j in range(9):
            t = a + h * j / 8
            z0, z1, z2 = peval(cf, t), peval(pderiv(cf), t), peval(pderiv(pderiv(cf)), t)
            th = tanh_bounds(z0)
            e1, e2 = tanh_jet_at(th, z1, z2)
            for comp, rng_ in zip(R, (th, e1, e2)):
                v = encloses(comp, rng_)
                if v == "out":
                    fail(f"{label} at {t}: {rng_} outside {comp}")
                elif v == "?":
                    undecided += 1
        ws, wt = hi(R[2]) - lo(R[2]), hi(T[2]) - lo(T[2])
        if ws < wt:
            narrower += 1
        elif ws > wt:
            wider += 1
        else:
            same += 1
        if wt > 0:
            ratios.append(float(ws / wt))
        if R[1] != T[1]:
            fail(f"{label}: first derivative {R[1]} differs from jetTanh's {T[1]}")
    nets = run_tanh_net2(host, module, fault, jobs)
    return {"calls": len(S.calls), "narrower": narrower, "wider": wider, "same": same,
            "ratios": sorted(ratios), "undecided": undecided, "nets": nets}


def print_sharp(r) -> None:
    rs = r["ratios"]
    print(f"jetTanhSharp and jetTanh: {r['calls']} calls; on the jets of quadratics the second "
          f"derivative is narrower than jetTanh's {r['narrower']} times, wider {r['wider']}, equal "
          f"{r['same']}; width ratio min {rs[0]:.3g}, median {rs[len(rs) // 2]:.3g}, max {rs[-1]:.3g}; "
          f"undecided enclosures {r['undecided']}")
    print("networks with jetTanh and jetTanhSharp: network, weight scale, cell width, then for the "
          "value and the two derivatives the widths with jetTanh and jetTanhSharp and the sampled spread")
    for name, scale, h, rows in r["nets"]:
        print(f"  {name}, {scale}, {h}: " + "; ".join(f"{a:.4g} / {b:.4g} / {c:.4g}" for a, b, c in rows))


def iadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def tanh_jet_box(v, z1, z2):
    """Enclosures of tanh z, (tanh z)', and (tanh z)'' from enclosures of z, z', and z''."""
    th = (tanh_bounds(v[0])[0], tanh_bounds(v[1])[1])
    y2 = sq_range(th[0], th[1])
    sl = (1 - y2[1], 1 - y2[0])
    z1sq = sq_range(z1[0], z1[1])
    two_y = (2 * th[0], 2 * th[1])
    inner = iadd(z2, imul((-two_y[1], -two_y[0]), z1sq))
    return th, imul(sl, z1), imul(sl, inner)


def exact_net(layers, t: Q):
    """Tight enclosures of the network's output and its two derivatives at t, for z(t) = t."""
    xs = [((t, t), (Q(1), Q(1)), (Q(0), Q(0)))]
    for W, b, m, n, act in layers:
        ys = []
        for i in range(m):
            v, d1, d2 = (b[i], b[i]), (Q(0), Q(0)), (Q(0), Q(0))
            for j in range(n):
                w = (W[i * n + j], W[i * n + j])
                v, d1, d2 = iadd(v, imul(w, xs[j][0])), iadd(d1, imul(w, xs[j][1])), \
                    iadd(d2, imul(w, xs[j][2]))
            ys.append(tanh_jet_box(v, d1, d2) if act else (v, d1, d2))
        xs = [tuple(outward(c[0], c[1]) for c in y) for y in ys]
    return xs[0]


def jet_net(host: str, module: str, fault: str | None, jobs: int, layers, a: Q, h: Q, tanh_name: str):
    """The output jet of the network on the cell [a, a + h] with z(t) = t, the activation computed
    by the export tanh_name, or None if a step is rejected."""
    boxes = [[down(a)], [up(a + h)], [1.0], [1.0], [0.0], [0.0]]
    for W, b, m, n, act in layers:
        s1 = Session(host, module, fault, jobs)
        k = s1.add("jetAffine", VEC, [arr([float(w) for w in W]), arr([float(x) for x in b])] +
                   [arr(x) for x in boxes] + [f"i64:{m}", f"i64:{n}"])
        st, boxes = parse_vec(s1.run()[k])
        if st != 0:
            return None
        if act:
            s2 = Session(host, module, fault, jobs)
            ks = [s2.add(tanh_name, JET, jet_args(tuple(ival(boxes[2 * c][i], boxes[2 * c + 1][i])
                                                          for c in range(3)))) for i in range(m)]
            outs = s2.run()
            us = [parse_jet(outs[k]) for k in ks]
            if not all(accepted(u) for u in us):
                return None
            boxes = [[u[c][e] for u in us] for c in range(3) for e in (1, 2)]
    return [ival(boxes[2 * c][0], boxes[2 * c + 1][0]) for c in range(3)]


def run_tanh_net2(host: str, module: str, fault: str | None, jobs: int):
    """The network of run_tanh_net, and a network with a second tanh layer, with jetTanh and with
    jetTanhSharp, against the spread of 17 sampled values."""
    W1 = [Q(3, 2), Q(-2), Q(3, 4), Q(3)]
    b1 = [Q(1, 4), Q(1), Q(-1, 2), Q(0)]
    W2 = [Q(1, 2), Q(-1, 4), Q(1), Q(1, 8)]
    b2 = [Q(2)]
    Wm = [Q(1), Q(-1, 2), Q(3, 4), Q(1, 4), Q(-3, 4), Q(1), Q(1, 2), Q(-1), Q(1, 2), Q(1, 4), Q(-1),
          Q(3, 4)]
    bm = [Q(1, 4), Q(-1, 2), Q(0)]
    W3 = [Q(1), Q(-1, 2), Q(3, 4)]
    b3 = [Q(-1, 4)]
    nets = []
    for scale in (1, 20):
        nets.append(("one tanh layer", scale, [([w * scale for w in W1], [x * scale for x in b1], 4, 1,
                                                True), (W2, b2, 1, 4, False)]))
    for scale in (1, 3):
        nets.append(("two tanh layers", scale, [([w * scale for w in W1], [x * scale for x in b1], 4,
                                                 1, True), (Wm, bm, 3, 4, True),
                                                (W3, b3, 1, 3, False)]))
    results = []
    for name, scale, layers in nets:
        for h in (Q(1), Q(1, 4), Q(1, 16), Q(1, 64)):
            a = Q(1, 3)
            old = jet_net(host, module, fault, jobs, layers, a, h, "jetTanh")
            new = jet_net(host, module, fault, jobs, layers, a, h, "jetTanhSharp")
            if old is None or new is None:
                fail(f"{name} at scale {scale}, h = {h}: a step was rejected")
                continue
            samples = [[], [], []]
            for j in range(17):
                t = a + h * j / 16
                ex = exact_net(layers, t)
                for k in range(3):
                    for comp in (old[k], new[k]):
                        if encloses(comp, ex[k]) == "out":
                            fail(f"{name} at scale {scale}, h = {h}, t = {t}: derivative {k} "
                                 f"{ex[k]} outside {comp}")
                    samples[k].append((ex[k][0] + ex[k][1]) / 2)
            rows = [(float(hi(o) - lo(o)), float(hi(n_) - lo(n_)), float(max(sm) - min(sm)))
                    for o, n_, sm in zip(old, new, samples)]
            results.append((name, scale, h, rows))
    return results


def tanh_ranges(t: Q, p: Q, q: Q, scale: int = 1):
    """Enclosures of tanh z, (tanh z)', and (tanh z)'' at t for z(t) = scale (p t + q)."""
    th = tanh_interval(scale * (p * t + q))
    e1, e2 = tanh_jet_at(th, scale * p, Q(0))
    return th, e1, e2


def run_layers(host: str, module: str, fault: str | None, jobs: int) -> int:
    """jetLayer on the first layer of the tanh network and on random layers, and jetTanhVec on
    vectors of jets of affine functions: the statuses of valid and invalid input, the value range,
    the inclusion of tanh and its two derivatives at 17 points of each cell, and equality with
    jetAffine followed by jetTanh on each coordinate, all in the compiled module."""
    calls = 0
    W1 = [Q(3, 2), Q(-2), Q(3, 4), Q(3)]
    b1 = [Q(1, 4), Q(1), Q(-1, 2), Q(0)]
    cases = []
    for scale in (1, 20):
        for h in (Q(1), Q(1, 16)):
            cases.append(([w * scale for w in W1], [c * scale for c in b1], Q(1, 3), h))
    rng = random.Random(17)
    for _ in range(12):
        m = rng.randint(1, 4)
        Wq = [Q(rng.randint(-64, 64), 16) for _ in range(m)]
        bq = [Q(rng.randint(-64, 64), 16) for _ in range(m)]
        cases.append((Wq, bq, Q(rng.randint(-8, 8), 4), Q(1, 2 ** rng.randint(0, 6))))
    for Wq, bq, a, h in cases:
        m = len(Wq)
        S = Session(host, module, fault, jobs)
        a_f, b_f = down(a), up(a + h)
        args = [arr([float(w) for w in Wq]), arr([float(c) for c in bq]), arr([a_f]), arr([b_f]),
                arr([1.0]), arr([1.0]), arr([0.0]), arr([0.0]), f"i64:{m}", "i64:1"]
        kl = S.add("jetLayer", VEC, args)
        ka = S.add("jetAffine", VEC, args)
        outs = S.run()
        calls += 2
        st, ys = parse_vec(outs[kl])
        sa, ya = parse_vec(outs[ka])
        if st != 0 or sa != 0:
            fail(f"jetLayer on {Wq}, {bq}, [{a}, {a + h}]: statuses {st}, {sa}")
            continue
        # jetTanhVec on the affine boxes, and jetTanh on each coordinate
        S2 = Session(host, module, fault, jobs)
        kv = S2.add("jetTanhVec", VEC, [arr(x) for x in ya] + [f"i64:{m}"])
        ks = [S2.add("jetTanh", JET, jet_args(tuple(ival(ya[2 * c][i], ya[2 * c + 1][i])
                                                   for c in range(3)))) for i in range(m)]
        outs2 = S2.run()
        calls += 1 + m
        sv, yv = parse_vec(outs2[kv])
        if sv != 0 or yv != ys:
            fail(f"jetLayer on {Wq}, {bq}: differs from jetAffine and jetTanhVec")
        for i, k in enumerate(ks):
            u = parse_jet(outs2[k])
            if not accepted(u) or any(bits(u[c][1]) != bits(ys[2 * c][i]) or
                                      bits(u[c][2]) != bits(ys[2 * c + 1][i]) for c in range(3)):
                fail(f"jetLayer on {Wq}, {bq}: coordinate {i} differs from jetTanh")
        for i in range(m):
            if not (-1 <= Q(ys[0][i]) and Q(ys[1][i]) <= 1):
                fail(f"jetLayer on {Wq}, {bq}: value outside [-1, 1]")
            comps = [ival(ys[2 * c][i], ys[2 * c + 1][i]) for c in range(3)]
            for j in range(17):
                t = a + h * j / 16
                for c, rng_ in enumerate(tanh_ranges(t, Wq[i], bq[i])):
                    if encloses(comps[c], rng_) == "out":
                        fail(f"jetLayer {Wq}, {bq}, t = {t}: derivative {c} of output {i} outside")
    # statuses on invalid input and on input whose derivatives overflow
    S3 = Session(host, module, fault, jobs)
    bad = [
        ([0.0, 1.0], [0.5], [0.0, 0.0], [0.0, 0.0], [0.0], [0.0], 2, 3),
        ([1.0], [0.5], [0.0], [0.0], [0.0], [0.0], 1, 3),
        ([float("nan")], [1.0], [0.0], [0.0], [0.0], [0.0], 1, 3),
        ([0.0], [0.0], [-1e200], [1e200], [1e300], [1e300], 1, 1),
        ([], [], [], [], [], [], 0, 0),
    ]
    ks = [(S3.add("jetTanhVec", VEC, [arr(x) for x in case[:6]] + [f"i64:{case[6]}"]), case)
          for case in bad]
    outs3 = S3.run()
    calls += len(bad)
    for k, case in ks:
        st, _ = parse_vec(outs3[k])
        if st != case[7]:
            fail(f"jetTanhVec status {st} on {case[:7]}, expected {case[7]}")
    return calls


if __name__ == "__main__":
    sys.exit(main())
