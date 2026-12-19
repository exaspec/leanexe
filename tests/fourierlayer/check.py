# /// script
# requires-python = ">=3.12"
# ///
"""The continuum Fourier layer of build/verified/fourierlayer.wasm against an exact reference.

For an input family given by coefficient boxes, the check calls the export trigJets for the input
jets on the cells of a mesh of [0, L] and the export fourierLayer for the jets of the layer
y = tanh(w z + b + Re S(z)), S(z)(x) = sum_k R_k zhat_k e^(2 pi i k x / L).  For sample members z of
the family, real trigonometric series whose coefficients zhat_k lie in the boxes, it computes with
Python's integers and fractions enclosures of y, y', and y'' at sample points of every cell: pi lies
between partial sums of Machin's formula, cos and sin of 2 pi r for the exact rational turn r between
partial sums of Taylor's series, and tanh from exp by Taylor's series with its remainder and
squarings.  It fails unless every accepted interval contains these enclosures, unless the statuses
follow FourierLayerSpec and TrigJetsSpec (3 exactly for invalid input, 0 or 1 otherwise), or unless
the inputs of moderate magnitude are accepted.  An interval reference evaluator bounds the range of
y on each cell by evaluating y with the derivative bound on 32 subcells; the check prints the
widths of the program's intervals against it as the mesh is refined.  It prints the paper's
grid-blind perturbation, whose samples at the grid nodes equal those of the unperturbed input, with
the two inputs' enclosures on the cell at a node, and the time per call.  With --fault it corrupts
the host's output and fails unless it detects the corruption.
Usage: uv run tests/fourierlayer/check.py [--jobs N] HOST MODULE [--fault narrow|status|sign].  It
runs N calls of the host at a time with --jobs N and four without, and times each call alone."""
import argparse
import concurrent.futures
import math
import struct
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def alternating(first: Q, ratio, terms: int) -> tuple[Q, Q]:
    s, t = Q(0), first
    for k in range(terms):
        s += t if k % 2 == 0 else -t
        t = t * ratio(k)
    return (s, s + t) if terms % 2 == 0 else (s - t, s)


def arctan_bounds(x: Q, terms: int) -> tuple[Q, Q]:
    return alternating(x, lambda k: x * x * (2 * k + 1) / (2 * k + 3), terms)


A5, A239 = arctan_bounds(Q(1, 5), 40), arctan_bounds(Q(1, 239), 16)
PI = (16 * A5[0] - 4 * A239[1], 16 * A5[1] - 4 * A239[0])


def rnd(x: Q, up_: bool) -> Q:
    n = (x.numerator << 120) // x.denominator if not up_ else -((-x.numerator << 120) // x.denominator)
    return Q(n, 2**120)


def octant(c: Q):
    lo, hi = rnd(c * PI[0], False), rnd(c * PI[1], True)
    sin = lambda x: alternating(x, lambda k: x * x / ((2 * k + 2) * (2 * k + 3)), 16)
    cos = lambda x: alternating(Q(1), lambda k: x * x / ((2 * k + 1) * (2 * k + 2)), 16)
    return (cos(hi)[0], cos(lo)[1]), (sin(lo)[0], sin(hi)[1])


def turn(r: Q):
    """Bounds of cos(2 pi r) and sin(2 pi r)."""
    r = r - math.floor(r)
    quadrant = int(4 * r)
    c = 2 * (r - Q(quadrant, 4))
    if c > Q(1, 4):
        (sl, sh), (cl, ch) = octant(Q(1, 2) - c)
    else:
        (cl, ch), (sl, sh) = octant(c)
    if quadrant == 1:
        (cl, ch), (sl, sh) = (-sh, -sl), (cl, ch)
    elif quadrant == 2:
        (cl, ch), (sl, sh) = (-ch, -cl), (-sh, -sl)
    elif quadrant == 3:
        (cl, ch), (sl, sh) = (sl, sh), (-ch, -cl)
    return (cl, ch), (sl, sh)


def out(lo: Q, hi: Q):
    """The interval rounded outward to multiples of 2^-120, which keeps the denominators small."""
    return (rnd(lo, False), rnd(hi, True))


def iadd(*xs):
    return out(sum(x[0] for x in xs), sum(x[1] for x in xs))


def ineg(a):
    return (-a[1], -a[0])


def imul(a, b):
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return out(min(p), max(p))


def sc(s: Q, a):
    return out(s * a[0], s * a[1]) if s >= 0 else out(s * a[1], s * a[0])


def exp_interval(q: Q) -> tuple[Q, Q]:
    k = 0
    while abs(q) > Q(1, 2) * 2 ** k:
        k += 1
    r = q / 2 ** k
    s, term = Q(0), Q(1)
    for i in range(30):
        s += term
        term = term * r / (i + 1)
    lo, hi = rnd(s - 2 * abs(term), False), rnd(s + 2 * abs(term), True)
    for _ in range(k):
        lo, hi = rnd(lo * lo, False), rnd(hi * hi, True)
    return lo, hi


def tanh_range(u):
    e_lo, e_hi = exp_interval(2 * u[0])[0], exp_interval(2 * u[1])[1]
    return (1 - 2 / (e_lo + 1), 1 - 2 / (e_hi + 1))


def series(coeffs: dict, L: Q, x: Q):
    """Enclosures of the parts of sum_k c_k (i w_k)^m e^(i w_k x), m = 0, 1, 2, w_k = 2 pi k / L."""
    out = [(Q(0), Q(0))] * 6
    for k, (cr, ci) in coeffs.items():
        C, S = turn(k * x / L)
        u = iadd(sc(cr, C), ineg(sc(ci, S)))
        v = iadd(sc(cr, S), sc(ci, C))
        w = sc(Q(2 * k) / L, PI)
        w2 = imul(w, w)
        terms = [u, ineg(imul(w, v)), ineg(imul(w2, u)), v, imul(w, u), ineg(imul(w2, v))]
        out = [iadd(o, t) for o, t in zip(out, terms)]
    return out


def layer_jet(zc: dict, R: dict, L: Q, w: Q, b: Q, x: Q):
    """Enclosures of y, y', y'' of the exact layer at x for the input with coefficients zc."""
    z = series(zc, L, x)
    sc_ = {k: (R[k][0] * c[0] - R[k][1] * c[1], R[k][0] * c[1] + R[k][1] * c[0])
           for k, c in zc.items() if k in R}
    s = series(sc_, L, x)
    u0 = iadd(sc(w, z[0]), (b, b), s[0])
    u1 = iadd(sc(w, z[1]), s[1])
    u2 = iadd(sc(w, z[2]), s[2])
    y = tanh_range(u0)
    y2 = imul(y, y) if y[0] >= 0 or y[1] <= 0 else (Q(0), max(y[0] ** 2, y[1] ** 2))
    one = (1 - y2[1], 1 - y2[0])
    d1 = imul(one, u1)
    d2 = imul(one, iadd(u2, ineg(sc(Q(2), imul(y, imul(u1, u1))))))
    return [y, d1, d2]


def slope_bound(zc: dict, R: dict, L: Q, w: Q) -> Q:
    """An upper bound of |u'| on the whole line."""
    tot = Q(0)
    for k, (cr, ci) in zc.items():
        om = abs(Q(2 * k) / L) * PI[1]
        tot += abs(w) * (abs(cr) + abs(ci)) * om
        if k in R:
            rr, ri = R[k]
            tot += (abs(rr) + abs(ri)) * (abs(cr) + abs(ci)) * om
    return tot


def reference_range(zc, R, L, w, b, a: Q, c: Q, sub: int = 32):
    """An interval that contains y on [a, c], from 32 subcells and the slope bound of u."""
    U1 = slope_bound(zc, R, L, w)
    lo = hi = None
    for j in range(sub):
        p, q = a + (c - a) * j / sub, a + (c - a) * (j + 1) / sub
        m = (p + q) / 2
        z = series(zc, L, m)
        sc_ = {k: (R[k][0] * cc[0] - R[k][1] * cc[1], R[k][0] * cc[1] + R[k][1] * cc[0])
               for k, cc in zc.items() if k in R}
        s = series(sc_, L, m)
        u = iadd(sc(w, z[0]), (b, b), s[0])
        r = U1 * (q - p) / 2
        y = tanh_range((u[0] - r, u[1] + r))
        lo = y[0] if lo is None else min(lo, y[0])
        hi = y[1] if hi is None else max(hi, y[1])
    return lo, hi


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


KIND = "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"


class Host:
    def __init__(self, host: str, module: str, fault, jobs: int):
        self.host, self.fault, self.jobs = host, fault, jobs
        self.module = str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)

    def map(self, fn, items):
        """fn on each item, `jobs` at a time, with the results in the items' order."""
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(fn, items))

    def run(self, name: str, args: list[str]):
        out = subprocess.run([self.host, "call", self.module, name, KIND] + args,
                             capture_output=True, text=True, check=True).stdout
        return parse(out)

    def trig(self, xs, L, boxes):
        return self.run("trigJets", [arr(xs), f"f64:{bits(L)}"] + [arr(a) for a in boxes])

    def layer(self, xs, q, L, w, b, rre, rim):
        st, *a = q
        args = [arr(xs)] + [arr(v) for v in a] + [f"f64:{bits(L)}", f"f64:{bits(w)}",
                                                  f"f64:{bits(b)}", arr(rre), arr(rim)]
        return corrupt(self.fault, self.run("fourierLayer", args))

    def bench(self, xs, q, L, w, b, rre, rim) -> float:
        st, *a = q
        args = [arr(xs)] + [arr(v) for v in a] + [f"f64:{bits(L)}", f"f64:{bits(w)}",
                                                  f"f64:{bits(b)}", arr(rre), arr(rim)]
        out = subprocess.run([self.host, "bench", self.module, "1", "1000", "fourierLayer", KIND]
                             + args, capture_output=True, text=True, check=True).stdout
        line = next(x for x in out.splitlines() if x.startswith("bench "))
        count, total = map(int, line.split()[1:])
        return total / count / 1000


def parse(out: str):
    """The status and six arrays of a vector of jets, from the host's words."""
    lines = out.split("\n")
    st = int(lines[0])
    arrays = []
    for ln in lines[1:7]:
        ws = [w for w in ln.strip().strip("[]").replace(",", " ").split() if w]
        arrays.append([unbits(int(w)) for w in ws])
    return [st] + arrays


def corrupt(fault, r):
    if r[0] != 0 and not (fault == "status" and r[0] == 3):
        return r
    if fault == "narrow":
        r[1] = [lo + (hi - lo) / 4 for lo, hi in zip(r[1], r[2])]
    elif fault == "status" and r[0] == 3:
        r = [0] + [[0.0]] * 6
    elif fault == "sign":
        r[3], r[4] = [-h for h in r[4]], [-l for l in r[3]]
    return r


def mesh(n: int, L: float) -> list[float]:
    return [L * i / n for i in range(n + 1)]


def boxes_of(coeffs: dict[int, tuple[float, float, float, float]], K: int):
    """The four arrays of boxes [rl, rh] + i [il, ih] for the modes -K..K."""
    out = ([], [], [], [])
    for k in range(-K, K + 1):
        rl, rh, il, ih = coeffs.get(k, (0.0, 0.0, 0.0, 0.0))
        for a, v in zip(out, (rl, rh, il, ih)):
            a.append(v)
    return out


SIN = {1: (0.0, 0.0, -0.5, -0.5), -1: (0.0, 0.0, 0.5, 0.5)}
PERT = {**SIN, 0: (0.0, 0.1, 0.0, 0.0), 4: (-0.05, 0.0, 0.0, 0.0), -4: (-0.05, 0.0, 0.0, 0.0)}
R1 = ([0.5, 1.0, 0.5], [0.0, 0.0, 0.0])


def members(family: dict) -> list[dict]:
    """Sample real series of the family: coefficients at the boxes' ends and middles, with
    zhat_(-k) = conj zhat_k."""
    out = []
    for t in (Q(0), Q(1, 2), Q(1)):
        zc = {}
        for k, (rl, rh, il, ih) in family.items():
            if k < 0:
                continue
            re = Q(rl) + (Q(rh) - Q(rl)) * t
            im = Q(il) + (Q(ih) - Q(il)) * t
            zc[k] = (re, im)
            if k > 0:
                zc[-k] = (re, -im)
        out.append(zc)
    return out


def check_layer(host, failures, label, xs, L, family, K, w, b, R, expect_accept=True):
    q = host.trig(xs, L, boxes_of(family, K))
    if q[0] != 0:
        failures.append(f"{label}: trigJets did not accept")
        return None
    r = host.layer(xs, q, L, w, b, *R)
    if r[0] not in (0, 1):
        failures.append(f"{label}: status {r[0]} for valid input")
        return None
    if r[0] != 0:
        if expect_accept:
            failures.append(f"{label}: moderate input rejected")
        return r
    Rd = {j - len(R[0]) // 2: (Q(R[0][j]), Q(R[1][j])) for j in range(len(R[0]))}
    checks = 0
    for zc in members(family):
        for i in range(len(xs) - 1):
            a, c = Q(xs[i]), Q(xs[i + 1])
            for x in (a, c, (a + c) / 2, a + (c - a) / 4):
                ref = layer_jet(zc, Rd, Q(L), Q(w), Q(b), x)
                for m, (lo_r, hi_r) in enumerate(ref):
                    lo_p, hi_p = r[1 + 2 * m][i], r[2 + 2 * m][i]
                    checks += 1
                    if not (Q(lo_p) <= lo_r and hi_r <= Q(hi_p)):
                        failures.append(f"{label}: cell {i} misses the exact enclosure of the "
                                        f"derivative {m} at x = {float(x):.4f}")
    return r, checks


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    fault = args.fault
    host = Host(args.host, args.module, fault, args.jobs)
    failures: list[str] = []
    total = 0
    cases = [("one-mode example, 8 cells", mesh(8, 1.0), 1.0, SIN, 1, 0.5, 0.0, R1),
             ("one-mode example, w = -1, b = 1/4", mesh(16, 1.0), 1.0, SIN, 1, -1.0, 0.25, R1),
             ("perturbation family, 16 cells", mesh(16, 1.0), 1.0, PERT, 4, 0.5, 0.0, R1),
             ("complex multipliers", mesh(8, 1.0), 1.0, SIN, 1, 0.5, 0.0,
              ([0.25, 1.0, 0.25], [0.25, 0.0, -0.25])),
             ("period 2, constant mode", mesh(8, 2.0), 2.0, {0: (0.75, 0.75, 0.0, 0.0)}, 0, 2.0,
              -1.0, ([0.5], [0.0]))]
    for res in host.map(lambda c: check_layer(host, failures, *c), cases):
        if res:
            total += res[1]
    # statuses of invalid and overflowing input
    xs = mesh(4, 1.0)
    q = host.trig(xs, 1.0, boxes_of(SIN, 1))
    invalid = [(xs, 2.0, 0.5, 0.0, R1), ([0.125] + xs[1:], 1.0, 0.5, 0.0, R1),
               (xs, 1.0, math.nan, 0.0, R1), (xs, 1.0, 0.5, math.inf, R1),
               (xs, 1.0, 0.5, 0.0, ([0.5, 1.0], [0.0, 0.0])),
               (xs, 1.0, 0.5, 0.0, ([0.5, math.nan, 0.5], [0.0, 0.0, 0.0]))]
    for r in host.map(lambda c: host.layer(c[0], q, c[1], c[2], c[3], *c[4]), invalid):
        if r[0] != 3:
            failures.append(f"invalid input with status {r[0]}")
    bad = [q[0], q[2], q[1]] + q[3:]
    if host.layer(xs, bad, 1.0, 0.5, 0.0, *R1)[0] != 3:
        failures.append("reversed input jets without status 3")
    sin = boxes_of(SIN, 1)
    trig_invalid = [([0.0], 1.0, sin), ([], 1.0, sin), ([0.0, 0.75, 0.5, 1.0], 1.0, sin),
                    ([0.0, math.nan, 1.0], 1.0, sin), (xs, 0.0, sin), (xs, math.nan, sin),
                    (xs, 1.0, tuple(a[:2] for a in sin)),
                    (xs, 1.0, (sin[0], sin[1], sin[2], [0.4] + sin[3][1:])),
                    (xs, 1.0, (sin[0], [0.0, math.nan, 0.0], sin[2], sin[3]))]
    for r in host.map(lambda c: host.trig(*c), trig_invalid):
        if r[0] != 3:
            failures.append(f"invalid input of trigJets with status {r[0]}")
    overflow = ((1e300, R1), (0.5, ([1e300, 1.0, 1e300], [0.0, 0.0, 0.0])))
    for r in host.map(lambda c: host.layer(xs, q, 1.0, c[0], 0.0, *c[1]), overflow):
        if r[0] != 1:
            failures.append("overflowing input not rejected with status 1")
    print(f"{total} containments of exact enclosures of y, y', y'' at sample points of every cell "
          f"for three members of each input family; {len(invalid) + 1} invalid inputs of "
          f"fourierLayer, {len(trig_invalid)} of trigJets, and 2 overflowing inputs checked for "
          f"their statuses")
    if fault:
        if failures:
            print(f"fault {fault}: detected, {len(failures)} violations")
            sys.exit(0)
        print(f"FAIL: fault {fault} not detected")
        sys.exit(1)
    for f in failures[:20]:
        print("FAIL " + f)
    if failures:
        print(f"{len(failures)} failures")
        sys.exit(1)
    # the paper's grid-blind perturbation
    eps, N = Q(1, 5), 8
    a_fam = SIN
    ar_fam = {**SIN, 0: (math.nextafter(0.1, 0.0), 0.1, 0.0, 0.0),
              N: (-0.05, math.nextafter(-0.05, 0.0), 0.0, 0.0),
              -N: (-0.05, math.nextafter(-0.05, 0.0), 0.0, 0.0)}
    nodes = [Q(j, N) for j in range(N + 1)]
    za = {1: (Q(0), Q(-1, 2)), -1: (Q(0), Q(1, 2))}
    rc = {0: (eps / 2, Q(0)), N: (-eps / 4, Q(0)), -N: (-eps / 4, Q(0))}
    encl = [series(rc, Q(1), x)[0] for x in nodes]
    if not all(e[0] <= 0 <= e[1] and e[1] - e[0] < Q(1, 2**100) for e in encl):
        print("FAIL: the perturbation does not vanish at the grid nodes")
        sys.exit(1)
    print("the paper's perturbation r = (eps/2)(1 - cos(2 pi N x)), eps = 1/5, N = 8, is 0 at the "
          "grid nodes j/8 (enclosed in intervals of width below 2^-100 around 0), so the samples "
          "of a = sin(2 pi x) and a + r there agree and a "
          "certificate computed from those samples is the same for both inputs")
    print("cells [0, 1/n] at the node 0: enclosures of y for a and for a + r, w = 1/2, b = 0")
    print("n      y(a)                      y(a + r)                  disjoint")
    def pair(n):
        xs = mesh(n, 1.0)
        qa = host.trig(xs, 1.0, boxes_of(a_fam, N))
        qr = host.trig(xs, 1.0, boxes_of(ar_fam, N))
        return host.layer(xs, qa, 1.0, 0.5, 0.0, *R1), host.layer(xs, qr, 1.0, 0.5, 0.0, *R1)
    for n, (ra, rr) in zip((64, 256, 1024), host.map(pair, (64, 256, 1024))):
        if ra[0] != 0 or rr[0] != 0:
            print(f"{n:<6} rejected")
            continue
        la, ha, lr, hr = ra[1][0], ra[2][0], rr[1][0], rr[2][0]
        print(f"{n:<6} [{la:.5f}, {ha:.5f}]     [{lr:.5f}, {hr:.5f}]     {ha < lr or hr < la}")
    # widths under refinement against the interval reference evaluator
    print("one-mode example, w = 1/2, b = 0: largest widths over the cells as the mesh is refined, "
          "against the interval reference evaluator's range of y")
    print("n      y width    reference   ratio      y' width   y'' width   time (ms)")
    Rd = {-1: (Q(1, 2), Q(0)), 0: (Q(1), Q(0)), 1: (Q(1, 2), Q(0))}
    def refine(n):
        xs = mesh(n, 1.0)
        q = host.trig(xs, 1.0, boxes_of(SIN, 1))
        return xs, q, host.layer(xs, q, 1.0, 0.5, 0.0, *R1)
    sizes = (8, 16, 32, 64, 128, 256)
    for n, (xs, q, r) in zip(sizes, host.map(refine, sizes)):
        if r[0] != 0:
            print(f"{n:<6} rejected")
            continue
        wy = max(h - l for l, h in zip(r[1], r[2]))
        wd1 = max(h - l for l, h in zip(r[3], r[4]))
        wd2 = max(h - l for l, h in zip(r[5], r[6]))
        refw = Q(0)
        step = max(1, n // 8)
        for i in range(0, n, step):
            lo, hi = reference_range(za, Rd, Q(1), Q(1, 2), Q(0), Q(xs[i]), Q(xs[i + 1]))
            refw = max(refw, hi - lo)
        t = host.bench(xs, q, 1.0, 0.5, 0.0, *R1)
        print(f"{n:<6} {wy:<10.4f} {float(refw):<11.4f} {wy / float(refw):<10.2f} {wd1:<10.3f} "
              f"{wd2:<11.2f} {t / 1000:.2f}")


main()
