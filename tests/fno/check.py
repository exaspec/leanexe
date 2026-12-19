# /// script
# requires-python = ">=3.12"
# ///
"""The small continuum Fourier neural operator of build/verified/fno.wasm against an independent
exact-rational reference.

The check calls the export trigJets for the jets of the input sin(2 pi x) on the cells of a mesh of
[0, 1] and the export fno for the output jets of synthetic networks of affine, tanh, and Fourier
layers with the weights of the case generator.  An independent reference, written with Python's
integers and fractions, encloses the exact continuum model's output and its first two derivatives
at sample points of every cell: it propagates value and derivative enclosures through the layers at
the point, the Fourier coefficients of each channel exactly through the linear layers, and after a
tanh layer by the midpoint rule on 128 subintervals with an error bound from bounds of the
channel's derivatives on the whole interval.  The check fails unless every reference interval lies
inside the program's interval for the cell, unless the statuses of invalid, unsupported, and
overflowing networks are 3, 3, and 1, and unless a valid network is accepted.  It prints the
prediction of the discrete network on a grid, which samples the input and computes coefficients by
the discrete Fourier transform, against the reference, the widths of the output intervals against
the reference's variation on the cells as the mesh is refined, and the time per call.  With --fault
it corrupts the host's output, by collapsing each interval to its midpoint, by a status of 0 for
invalid input, or by moving each first-derivative interval above its upper end, and fails unless it
detects the corruption.
Usage: uv run tests/fno/check.py [--jobs N] HOST MODULE [--fault narrow|status|shift].  It runs N
calls of the host at a time with --jobs N and four without, and times each call alone."""
import argparse
import concurrent.futures
import cmath
import math
import struct
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


# ---------------------------------------------------------------------------------------------
# Exact interval arithmetic: pi, cos and sin of 2 pi r, exp, tanh.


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


def out(lo: Q, hi: Q):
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


def pt(q: Q):
    return (q, q)


def mag(a) -> Q:
    return max(abs(a[0]), abs(a[1]))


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
    return out(1 - 2 / (e_lo + 1), 1 - 2 / (e_hi + 1))


def tanh_jet(j):
    """Enclosures of tanh(z), its first and second derivatives, from those of z, z', z''."""
    y = tanh_range(j[0])
    y2 = imul(y, y) if y[0] >= 0 or y[1] <= 0 else (Q(0), max(y[0] ** 2, y[1] ** 2))
    one = (1 - y2[1], 1 - y2[0])
    d1 = imul(one, j[1])
    d2 = imul(one, iadd(j[2], ineg(sc(Q(2), imul(y, imul(j[1], j[1]))))))
    return [y, d1, d2]


# ---------------------------------------------------------------------------------------------
# The synthetic networks of the case generator.


def wgt(seed: int, i: int) -> float:
    return (float((i * 37 + seed * 11) % 17) - 8.0) / 16.0


def layer_params(seed: int, layer) -> list[float]:
    kind, cin, cout, K = layer
    if kind == 0:
        return [wgt(seed, i) for i in range(cout * cin + cout)]
    if kind == 2:
        m = 2 * K + 1
        return ([wgt(seed, i) for i in range(cout * cin + cout)]
                + [wgt(seed + 1, i) / float(m) for i in range(2 * cout * cin * m)])
    return []


def net(seed: int, layers):
    params = []
    for k, layer in enumerate(layers):
        params += layer_params(seed + 3 * k, layer)
    kinds = [l[0] for l in layers]
    widths = [layers[0][1]] + [l[2] for l in layers]
    modes = [l[3] for l in layers]
    return {"layers": layers, "params": params, "kinds": kinds, "widths": widths, "modes": modes}


NET1 = net(1, [(0, 1, 2, 0), (2, 2, 2, 1), (1, 2, 2, 0), (0, 2, 1, 0)])
NET2 = net(2, [(0, 1, 2, 0), (2, 2, 2, 2), (1, 2, 2, 0), (2, 2, 2, 2), (1, 2, 2, 0), (0, 2, 1, 0)])
NET3 = net(3, [(0, 1, 3, 0), (2, 3, 3, 1), (1, 3, 3, 0), (2, 3, 1, 1)])
SIN = {1: (Q(0), Q(-1, 2)), -1: (Q(0), Q(1, 2))}
SIN_BOXES = ([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.5, 0.0, -0.5], [0.5, 0.0, -0.5])


# ---------------------------------------------------------------------------------------------
# The independent reference of the exact continuum model on [0, L], L = 1.


class Reference:
    """Enclosures of the exact model of a network for the input sum_k zeta_k e^(2 pi i k x), real."""

    def __init__(self, network, zeta: dict, L: Q = Q(1), quad: int = 128):
        self.layers = network["layers"]
        self.P = [Q(p) for p in network["params"]]
        self.zeta, self.L, self.quad = zeta, L, quad
        self.offsets = [0]
        for layer in self.layers:
            self.offsets.append(self.offsets[-1] + len(layer_params(0, layer)))
        self.point_cache: dict = {}
        self.coef_cache: dict = {}
        self.bound_cache: dict = {}

    def mult(self, l: int, c: int, j: int, k: int):
        kind, cin, cout, K = self.layers[l]
        m = 2 * K + 1
        off = self.offsets[l] + cout * cin + cout
        idx = (c * cin + j) * m + k + K
        return self.P[off + idx], self.P[off + cout * cin * m + idx]

    def point(self, l: int, x: Q):
        """Jets (value, d1, d2) of every channel after l layers at x."""
        key = (l, x)
        if key in self.point_cache:
            return self.point_cache[key]
        if l == 0:
            res = [self.series(self.zeta, x)]
        else:
            kind, cin, cout, K = self.layers[l - 1]
            z = self.point(l - 1, x)
            if kind == 1:
                res = [tanh_jet(zc) for zc in z]
            else:
                off = self.offsets[l - 1]
                res = []
                for c in range(cout):
                    acc = [pt(self.P[off + cout * cin + c]), pt(Q(0)), pt(Q(0))]
                    for j in range(cin):
                        w = self.P[off + c * cin + j]
                        acc = [iadd(acc[m], sc(w, z[j][m])) for m in range(3)]
                    if kind == 2:
                        coefs = self.coeffs(l - 1, K)
                        for j in range(cin):
                            sj = {}
                            for k in range(-K, K + 1):
                                rr, ri = self.mult(l - 1, c, j, k)
                                zr, zi = coefs[j][k]
                                sj[k] = (iadd(sc(rr, zr), ineg(sc(ri, zi))), iadd(sc(rr, zi), sc(ri, zr)))
                            s = self.series_boxes(sj, x)
                            acc = [iadd(acc[m], s[m]) for m in range(3)]
                    res.append(acc)
        self.point_cache[key] = res
        return res

    def series(self, coeffs: dict, x: Q):
        """Jets of Re sum_k c_k e^(2 pi i k x / L) for exact c_k = (re, im)."""
        return self.series_boxes({k: (pt(a), pt(b)) for k, (a, b) in coeffs.items()}, x)

    def series_boxes(self, coeffs: dict, x: Q):
        acc = [pt(Q(0))] * 3
        for k, (cr, ci) in coeffs.items():
            C, S = turn(k * x / self.L)
            u = iadd(imul(cr, C), ineg(imul(ci, S)))
            v = iadd(imul(cr, S), imul(ci, C))
            w = sc(Q(2 * k) / self.L, PI)
            w2 = imul(w, w)
            acc = [iadd(acc[0], u), iadd(acc[1], ineg(imul(w, v))), iadd(acc[2], ineg(imul(w2, u)))]
        return acc

    def bounds(self, l: int):
        """Bounds of |z|, |z'|, |z''| of every channel after l layers on the whole line."""
        if l in self.bound_cache:
            return self.bound_cache[l]
        if l == 0:
            b = [Q(0)] * 3
            for k, (a, c) in self.zeta.items():
                om = abs(Q(2 * k) / self.L) * PI[1]
                b = [b[m] + (abs(a) + abs(c)) * om ** m for m in range(3)]
            res = [b]
        else:
            kind, cin, cout, K = self.layers[l - 1]
            z = self.bounds(l - 1)
            if kind == 1:
                res = [[Q(1), zc[1], zc[2] + 2 * zc[1] ** 2] for zc in z]
            else:
                off = self.offsets[l - 1]
                res = []
                for c in range(cout):
                    b = [abs(self.P[off + cout * cin + c]), Q(0), Q(0)]
                    for j in range(cin):
                        w = abs(self.P[off + c * cin + j])
                        b = [b[m] + w * z[j][m] for m in range(3)]
                    if kind == 2:
                        coefs = self.coeffs(l - 1, K)
                        for j in range(cin):
                            for k in range(-K, K + 1):
                                rr, ri = self.mult(l - 1, c, j, k)
                                zr, zi = coefs[j][k]
                                a = (abs(rr) + abs(ri)) * (mag(zr) + mag(zi))
                                om = abs(Q(2 * k) / self.L) * PI[1]
                                b = [b[m] + a * om ** m for m in range(3)]
                    res.append(b)
        self.bound_cache[l] = res
        return res

    def coeffs(self, l: int, K: int):
        """Intervals of the coefficients (re, im) of modes |k| <= K of every channel after l layers."""
        key = (l, K)
        if key in self.coef_cache:
            return self.coef_cache[key]
        if l == 0:
            # the real input has the coefficients (zeta_k + conj zeta_-k) / 2
            z0 = (Q(0), Q(0))
            res = [{k: (pt((self.zeta.get(k, z0)[0] + self.zeta.get(-k, z0)[0]) * Q(1, 2)),
                        pt((self.zeta.get(k, z0)[1] - self.zeta.get(-k, z0)[1]) * Q(1, 2)))
                    for k in range(-K, K + 1)}]
        else:
            kind, cin, cout, Kl = self.layers[l - 1]
            if kind == 1:
                res = self.quadrature(l, K)
            else:
                z = self.coeffs(l - 1, max(K, Kl))
                off = self.offsets[l - 1]
                res = []
                for c in range(cout):
                    d = {}
                    for k in range(-K, K + 1):
                        re = pt(self.P[off + cout * cin + c]) if k == 0 else pt(Q(0))
                        im = pt(Q(0))
                        for j in range(cin):
                            w = self.P[off + c * cin + j]
                            re, im = iadd(re, sc(w, z[j][k][0])), iadd(im, sc(w, z[j][k][1]))
                        if kind == 2 and abs(k) <= Kl:
                            # Re S has the coefficient (R_k zhat_k + conj(R_-k zhat_-k)) / 2
                            for j in range(cin):
                                rr, ri = self.mult(l - 1, c, j, k)
                                sr, si = self.mult(l - 1, c, j, -k)
                                ar, ai = z[j][k]
                                br, bi = z[j][-k]
                                p_re = iadd(sc(rr, ar), ineg(sc(ri, ai)))
                                p_im = iadd(sc(rr, ai), sc(ri, ar))
                                q_re = iadd(sc(sr, br), ineg(sc(si, bi)))
                                q_im = iadd(sc(sr, bi), sc(si, br))
                                re = iadd(re, sc(Q(1, 2), iadd(p_re, q_re)))
                                im = iadd(im, sc(Q(1, 2), iadd(p_im, ineg(q_im))))
                        d[k] = (re, im)
                    res.append(d)
        self.coef_cache[key] = res
        return res

    def quadrature(self, l: int, K: int):
        """Coefficients after a tanh layer by the midpoint rule on `quad` subintervals, with the error
        bound (L h^2 / 24) max |g''| of each integrand g = z cos(w s) or z sin(w s)."""
        N, L = self.quad, self.L
        h = L / N
        bnd = self.bounds(l)
        cout = self.layers[l - 1][2]
        res = [dict() for _ in range(cout)]
        mids = [h * (i + Q(1, 2)) for i in range(N)]
        vals = [self.point(l, s) for s in mids]
        for k in range(-K, K + 1):
            om = abs(Q(2 * k) / L) * PI[1]
            trig = [turn(k * s / L) for s in mids]
            for c in range(cout):
                b0, b1, b2 = bnd[c]
                g2 = b2 + 2 * b1 * om + b0 * om * om
                err = L * h * h / 24 * g2
                re, im = pt(Q(0)), pt(Q(0))
                for i in range(N):
                    C, S = trig[i]
                    v = vals[i][c][0]
                    re = iadd(re, imul(v, C))
                    im = iadd(im, ineg(imul(v, S)))
                re = (re[0] * h / L - err / L, re[1] * h / L + err / L)
                im = (im[0] * h / L - err / L, im[1] * h / L + err / L)
                res[c][k] = (out(*re), out(*im))
        return res

    def output(self, x: Q):
        return self.point(len(self.layers), x)


# ---------------------------------------------------------------------------------------------
# The ordinary prediction of the discrete network on a grid.


def discrete(network, N: int, x_grid):
    """The discrete network on the grid j/N: samples of sin(2 pi x), coefficients by the DFT."""
    P = network["params"]
    off = 0
    z = [[math.sin(2 * math.pi * j / N) for j in range(N)]]
    for kind, cin, cout, K in network["layers"]:
        if kind == 1:
            z = [[math.tanh(v) for v in zc] for zc in z]
        else:
            nz = []
            for c in range(cout):
                row = [P[off + cout * cin + c]] * N
                for j in range(cin):
                    w = P[off + c * cin + j]
                    row = [r + w * v for r, v in zip(row, z[j])]
                if kind == 2:
                    m = 2 * K + 1
                    base = off + cout * cin + cout
                    for j in range(cin):
                        coef = {k: sum(z[j][t] * cmath.exp(-2j * math.pi * k * t / N) for t in range(N)) / N
                                for k in range(-K, K + 1)}
                        for k in range(-K, K + 1):
                            idx = (c * cin + j) * m + k + K
                            R = complex(P[base + idx], P[base + cout * cin * m + idx])
                            row = [r + (R * coef[k] * cmath.exp(2j * math.pi * k * t / N)).real
                                   for r, t in zip(row, range(N))]
                nz.append(row)
            z = nz
        off += len(layer_params(0, (kind, cin, cout, K)))
    return z[0]


# ---------------------------------------------------------------------------------------------
# The host.

KIND = "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def words(xs) -> str:
    return "array-u64:" + ",".join(str(int(x)) for x in xs)


class Host:
    def __init__(self, host: str, module: str, fault, jobs: int = 4):
        self.host, self.fault, self.jobs = host, fault, jobs
        self.module = str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)

    def map(self, fn, items):
        """fn on each item, `jobs` at a time, with the results in the items' order."""
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(fn, items))

    def run(self, name: str, args: list[str]):
        out_ = subprocess.run([self.host, "call", self.module, name, KIND] + args,
                              capture_output=True, text=True, check=True).stdout
        return parse(out_)

    def trig(self, xs, L, boxes):
        return self.run("trigJets", [arr(xs), f"f64:{bits(L)}"] + [arr(a) for a in boxes])

    def fno_args(self, xs, q, network):
        return ([arr(xs), f"f64:{bits(1.0)}"] + [arr(v) for v in q[1:]] +
                [words(network["kinds"]), words(network["widths"]), words(network["modes"]),
                 arr(network["params"])])

    def fno(self, xs, q, network):
        return corrupt(self.fault, self.run("fno", self.fno_args(xs, q, network)))

    def bench(self, xs, q, network) -> float:
        out_ = subprocess.run([self.host, "bench", self.module, "1", "100", "fno", KIND]
                              + self.fno_args(xs, q, network), capture_output=True, text=True,
                              check=True).stdout
        line = next(x for x in out_.splitlines() if x.startswith("bench "))
        count, total = map(int, line.split()[1:])
        return total / count / 1e6


def parse(out_: str):
    lines = out_.split("\n")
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
        for a in (1, 3, 5):
            mids = [(lo + hi) / 2 for lo, hi in zip(r[a], r[a + 1])]
            r[a], r[a + 1] = mids, list(mids)
    elif fault == "status" and r[0] == 3:
        r = [0] + [[0.0]] * 6
    elif fault == "shift":
        r[3], r[4] = list(r[4]), [2 * h - l for l, h in zip(r[3], r[4])]
    return r


def mesh(n: int) -> list[float]:
    return [i / n for i in range(n + 1)]


def contains(lo: float, hi: float, ref) -> bool:
    return Q(lo) <= ref[0] and ref[1] <= Q(hi)


def main() -> int:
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
    # containment of the reference at sample points of every cell
    refs = {name: Reference(n, SIN) for name, n in (("net1", NET1), ("net2", NET2), ("net3", NET3))}
    units = (("net1", NET1, 8), ("net2", NET2, 8), ("net3", NET3, 8), ("net1", NET1, 4))

    def run_unit(unit):
        xs = mesh(unit[2])
        return host.fno(xs, host.trig(xs, 1.0, SIN_BOXES), unit[1])
    for (name, network, cells), r in zip(units, host.map(run_unit, units)):
        if r[0] != 0:
            failures.append(f"{name} on {cells} cells: status {r[0]}")
            continue
        ref = refs[name]
        for i in range(cells):
            for t in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
                x = Q(i, cells) + t / cells
                y = ref.output(x)[0]
                for m in range(3):
                    total += 1
                    if not contains(r[1 + 2 * m][i], r[2 + 2 * m][i], y[m]):
                        failures.append(f"{name} cell {i} x {x} derivative {m}")
    # statuses: invalid, unsupported, and overflowing networks
    xs = mesh(8)
    q = host.trig(xs, 1.0, SIN_BOXES)
    bad = []
    for kinds in ([0, 2, 3, 0], [0, 2, 4, 0], [0, 5, 1, 0]):
        bad.append(dict(NET1, kinds=kinds))
    bad.append(dict(NET1, widths=[1, 2, 2, 2]))
    bad.append(dict(NET1, widths=[1, 2, 2, 3, 1]))
    bad.append(dict(NET1, modes=[0, 1025, 0, 0]))
    bad.append(dict(NET1, params=NET1["params"][:-1]))
    bad.append(dict(NET1, params=[math.nan] + NET1["params"][1:]))
    for r in host.map(lambda b: host.fno(xs, q, b), bad):
        if r[0] != 3:
            failures.append(f"invalid network with status {r[0]}")
    r = host.fno(xs, q, dict(NET1, params=[1e300] + NET1["params"][1:]))
    if r[0] != 1:
        failures.append(f"overflowing network with status {r[0]}")
    print(f"{total} containments of reference enclosures of y, y', y'' at sample points of every cell "
          f"for three networks; {len(bad)} invalid or unsupported networks with status 3 and 1 "
          f"overflowing network with status 1")
    if fault:
        if failures:
            print(f"fault {fault}: detected, {len(failures)} violations")
            return 0
        print(f"fault {fault}: NOT detected")
        return 1
    if failures:
        for f in failures[:20]:
            print("FAIL", f)
        return 1
    # the discrete network's prediction on a grid against the reference
    print("discrete network on the grid j/64 against the reference at the grid points")
    print("net    max |discrete - reference|   inside the enclosure (64 cells)")
    xs = mesh(64)
    q = host.trig(xs, 1.0, SIN_BOXES)
    nets = (("net1", NET1), ("net2", NET2))
    for (name, network), r in zip(nets, host.map(lambda u: host.fno(xs, q, u[1]), nets)):
        d = discrete(network, 64, None)
        ref = refs[name]
        worst, inside = 0.0, 0
        for j in range(64):
            y = ref.output(Q(j, 64))[0][0]
            mid = float((y[0] + y[1]) / 2)
            worst = max(worst, abs(d[j] - mid))
            inside += r[1][j] <= d[j] <= r[2][j]
        print(f"{name}   {worst:.3e}                    {inside}/64")
    # widths against the reference's variation on the cells as the mesh is refined
    print("largest widths over the cells as the mesh is refined, against the variation of the "
          "reference's y over 9 points of the cell")
    print("net    n      y width    variation   ratio      y' width   y'' width   time (ms)")
    units = [(name, network, n) for name, network in nets for n in (8, 16, 32, 64, 128)]

    def refine(unit):
        xs = mesh(unit[2])
        q = host.trig(xs, 1.0, SIN_BOXES)
        return xs, q, host.fno(xs, q, unit[1])
    for (name, network, n), (xs, q, r) in zip(units, host.map(refine, units)):
        ref = refs[name]
        if r[0] != 0:
            print(f"{name}   {n:<6} status {r[0]}")
            continue
        wy = max(h - l for l, h in zip(r[1], r[2]))
        w1 = max(h - l for l, h in zip(r[3], r[4]))
        w2 = max(h - l for l, h in zip(r[5], r[6]))
        var = Q(0)
        for i in range(n) if n <= 16 else range(0, n, n // 16):
            ys = [ref.output(Q(i, n) + Q(t, 8 * n))[0][0] for t in range(9)]
            var = max(var, max(y[1] for y in ys) - min(y[0] for y in ys))
        ms = host.bench(xs, q, network)
        print(f"{name}   {n:<6} {wy:<10.4g} {float(var):<11.4g} {wy / float(var):<10.3g} "
              f"{w1:<10.4g} {w2:<11.4g} {ms:.2f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
