# /// script
# requires-python = ">=3.12"
# ///
"""The network's Poisson checker of build/verified/libpoissonfno.wasm against its specification.

The check calls the export trigJets for the jets of a trigonometric forcing on a mesh of [0, 1]
and the export fnoPoissonCheck for the report on a network, and compares every report with
PoissonFnoSpec: the status, the bound against delta + L^2 eps / 8 from below and above, the
verdict against the tolerance, and, for synthetic networks, the words against an independent
exact-rational reference, the network family's check (tests/fno/check.py): the residual word
against enclosures of |-v'' - a| at sample points of every cell, the boundary word against
enclosures of |v(0) - g0| and |v(L) - g1|, and the bound against enclosures of |v - u| for the
exact solution u.  A comparison whose enclosure straddles the word is counted as undecided.

It then takes the published 1D Poisson solution checkpoint from tests/poissonfno/companion.json,
whose SHA-256 it checks, and requires status 2 at the tolerance 0.02 on 64, 225, 256, and 1024
cells, with every report within the contract and the model within the stated limits of the
acceptance theorem.  It reports the checker's words, the widths of the output jets of the network
family's fno after each layer, the time per call, and a float64 evaluation of the continuum model,
a diagnostic and not an enclosure: its residual and error against the exact solution, whose values
and second derivatives must lie in the program's cells, and its distance from the checkpoint's
ordinary predictions at every point of every grid of the fixture, at most 1e-12 for the float64
predictions and 1e-6 for the float32 ones.  With --fault it corrupts the host's report, by halving
the bound, dividing the residual word or the boundary word by 4, giving status 0 in place of 2, or
status 0 in place of 1, and fails unless it detects the corruption.
Usage: uv run tests/poissonfno/check.py [--jobs N] HOST MODULE FNO-MODULE
  [--fault bound|residual|boundary|status|valid].  It runs N calls of the host at a time with
--jobs N and four without, and times each call alone."""
import argparse
import cmath
import concurrent.futures
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("fno_check", HERE.parent / "fno" / "check.py")
F = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(F)

REPORT = "list:i64,f64,f64,f64"
FIXTURE_SHA256 = "a8cc3838e9f3e4e440456d2377ec40af3afe182bf9f4ec4c0251e2c8b4cc0017"
failures: list[str] = []
undecided = [0]


def fail(message: str) -> None:
    failures.append(message)


def val(x: float) -> Q:
    return Q(x)


# ---------------------------------------------------------------------------------------------
# The host.


class Checker:
    def __init__(self, host: str, module: str, fault, jobs: int):
        self.host, self.fault, self.jobs = host, fault, jobs
        self.module = str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)

    def map(self, fn, items):
        """fn on each item, `jobs` at a time, with the results in the items' order."""
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(fn, items))

    def args(self, xs, L, q, net, g0, g1, tol):
        return ([F.arr(xs), f"f64:{F.bits(L)}"] + [F.arr(v) for v in q[1:]] +
                [F.words(net["kinds"]), F.words(net["widths"]), F.words(net["modes"]),
                 F.arr(net["params"]), f"f64:{F.bits(g0)}", f"f64:{F.bits(g1)}",
                 f"f64:{F.bits(tol)}"])

    def trig(self, xs, L, boxes):
        out_ = subprocess.run([self.host, "call", self.module, "trigJets", F.KIND,
                               F.arr(xs), f"f64:{F.bits(L)}"] + [F.arr(a) for a in boxes],
                              capture_output=True, text=True, check=True).stdout
        return F.parse(out_)

    def check(self, xs, L, q, net, g0, g1, tol):
        out_ = subprocess.run([self.host, "call", self.module, "fnoPoissonCheck", REPORT]
                              + self.args(xs, L, q, net, g0, g1, tol),
                              capture_output=True, text=True, check=True).stdout
        s, b, e, d = (int(w) for w in out_.split()[:4])
        return self.corrupt([s, F.unbits(b), F.unbits(e), F.unbits(d)])

    def corrupt(self, r):
        f = self.fault
        if f == "bound" and r[0] in (0, 2):
            r[1] = r[1] / 2
        elif f == "residual" and r[0] in (0, 2):
            r[2] = r[2] / 4
        elif f == "boundary" and r[0] in (0, 2):
            r[3] = r[3] / 4
        elif f == "status" and r[0] == 2:
            r[0] = 0
        elif f == "valid" and r[0] == 1:
            r = [0, 0.0, 0.0, 0.0]
        return r

    def bench(self, xs, L, q, net, g0, g1, tol) -> float:
        out_ = subprocess.run([self.host, "bench", self.module, "1", "20", "fnoPoissonCheck",
                               REPORT] + self.args(xs, L, q, net, g0, g1, tol),
                              capture_output=True, text=True, check=True).stdout
        line = next(x for x in out_.splitlines() if x.startswith("bench "))
        count, total = map(int, line.split()[1:])
        return total / count / 1e6


# ---------------------------------------------------------------------------------------------
# Forcings, exact solutions, and meshes.


def ends_mesh(n: int, L: float = 1.0) -> list[float]:
    return [0.0] + [L * i / n for i in range(n + 1)] + [L]


def boxes_of(zeta: dict, K: int):
    """Point boxes of the coefficients zeta_k = (re, im), k = -K..K."""
    re = [float(zeta.get(k, (Q(0), Q(0)))[0]) for k in range(-K, K + 1)]
    im = [float(zeta.get(k, (Q(0), Q(0)))[1]) for k in range(-K, K + 1)]
    return (re, list(re), im, list(im))


def idiv_pi2(a, k: int, L: Q):
    """a / omega_k^2 for omega_k = 2 pi k / L, with omega_k^2 enclosed by the bounds of pi."""
    lo, hi = Q(4 * k * k) * PI2[0] / (L * L), Q(4 * k * k) * PI2[1] / (L * L)
    cands = [a[0] / lo, a[0] / hi, a[1] / lo, a[1] / hi]
    return F.out(min(cands), max(cands))


PI2 = (F.PI[0] ** 2, F.PI[1] ** 2)


def solution(zeta: dict, L: Q, g0: Q, g1: Q, t: Q):
    """An enclosure of the solution of -u'' = Re sum_k zeta_k e^(2 pi i k t / L) on (0, L) with
    u(0) = g0 and u(L) = g1: each mode k != 0 divided by omega_k^2, the mean term
    Re zeta_0 t (L - t) / 2, and the linear term that matches the boundary values."""
    acc = F.pt(g0 + (g1 - g0) * t / L)
    for k, (zr, zi) in zeta.items():
        if k == 0:
            acc = F.iadd(acc, F.pt(zr * t * (L - t) / 2))
            continue
        C, S = F.turn(k * t / L)
        term = F.iadd(F.sc(zr, C), F.ineg(F.sc(zi, S)))
        acc = F.iadd(acc, idiv_pi2(term, abs(k), L), F.ineg(idiv_pi2(F.pt(zr), abs(k), L)))
    return acc


def beyond(a, w: Q) -> bool:
    """Every value of the interval a exceeds w in magnitude."""
    return a[0] > w or a[1] < -w


def straddles(a, w: Q) -> bool:
    return not beyond(a, w) and F.mag(a) > w


# ---------------------------------------------------------------------------------------------
# The contract of a report.


def contract(label, r, L: float, tol: float, valid: bool) -> bool:
    s, b, e, d = r
    if s not in (0, 1, 2, 3):
        fail(f"{label}: status {s}")
        return False
    if (s == 1) == valid:
        fail(f"{label}: status {s} for {'valid' if valid else 'invalid'} input")
        return False
    if s not in (0, 2):
        return False
    bq, eq, dq, Lq, tq = val(b), val(e), val(d), val(L), val(tol)
    if not all(math.isfinite(x) for x in (b, e, d)):
        fail(f"{label}: a word is not finite")
    if s == 0 and not bq <= tq:
        fail(f"{label}: status 0 with bound {b!r} above the tolerance {tol!r}")
    if s == 2 and not tq < bq:
        fail(f"{label}: status 2 with bound {b!r} at most the tolerance {tol!r}")
    if not dq + Lq * Lq / 8 * eq <= bq:
        fail(f"{label}: bound {b!r} below delta + L^2/8 eps")
    if not bq <= (1 + Q(1, 2 ** 48)) * (dq + Lq * Lq / 8 * eq) + (1 + Lq + Lq * Lq) / 2 ** 1070:
        fail(f"{label}: bound {b!r} above the rounding of delta + L^2/8 eps")
    return True


def reference_checks(label, r, xs, zeta, net, g0: float, g1: float, per_cell: int = 2):
    """The words against the exact-rational reference at the ends and `per_cell` interior points
    of every cell.  Returns the largest midpoint of |v - u| and of |r| over the points."""
    _, b, e, d = r
    bq, eq, dq = val(b), val(e), val(d)
    L = Q(xs[-1])
    ref = F.Reference(net, zeta, L)
    for t, g in ((Q(0), Q(g0)), (L, Q(g1))):
        v = ref.output(t)[0][0]
        gap = (v[0] - g, v[1] - g)
        if beyond(gap, dq):
            fail(f"{label}: boundary error at {t} above the boundary word {d!r}")
        elif straddles(gap, dq):
            undecided[0] += 1
    pts = set()
    for i in range(len(xs) - 1):
        a, c = Q(xs[i]), Q(xs[i + 1])
        for j in range(per_cell + 2):
            pts.add(a + (c - a) * j / (per_cell + 1))
    emax = rmax = 0.0
    for t in sorted(pts):
        v = ref.output(t)[0]
        at = ref.series(zeta, t)[0]
        res = F.iadd(F.ineg(v[2]), F.ineg(at))
        err = F.iadd(v[0], F.ineg(solution(zeta, L, Q(g0), Q(g1), t)))
        if beyond(res, eq):
            fail(f"{label}: |r({float(t)})| above the residual word {e!r}")
        elif straddles(res, eq):
            undecided[0] += 1
        if beyond(err, bq):
            fail(f"{label}: |v - u|({float(t)}) above the bound {b!r}")
        elif straddles(err, bq):
            undecided[0] += 1
        rmax = max(rmax, abs(float((res[0] + res[1]) / 2)))
        emax = max(emax, abs(float((err[0] + err[1]) / 2)))
    return emax, rmax


# ---------------------------------------------------------------------------------------------
# A float64 evaluation of the continuum model, a diagnostic: coefficients by the DFT of the
# channel's values on a fine grid, and value, first, and second derivatives propagated forward.


class FloatModel:
    def __init__(self, net, zeta: dict, L: float = 1.0, N: int = 4096):
        self.net, self.L, self.N = net, L, N
        self.zeta = {k: complex(float(a), float(c)) for k, (a, c) in zeta.items()}
        self.P = [float(p) for p in net["params"]]
        self.offsets = [0]
        for layer in net["layers"]:
            self.offsets.append(self.offsets[-1] + len(F.layer_params(0, layer)))
        self.coef: dict = {}

    def input(self, x: float):
        v = d1 = d2 = 0.0
        for k, z in self.zeta.items():
            w = 2 * math.pi * k / self.L
            e = z * cmath.exp(1j * w * x)
            v += e.real
            d1 += (1j * w * e).real
            d2 += (-w * w * e).real
        return [(v, d1, d2)]

    def jets(self, l: int, x: float):
        if l == 0:
            return self.input(x)
        kind, cin, cout, K = self.net["layers"][l - 1]
        z = self.jets(l - 1, x)
        if kind == 1:
            res = []
            for v, d1, d2 in z:
                y = math.tanh(v)
                s = 1 - y * y
                res.append((y, s * d1, s * (d2 - 2 * y * d1 * d1)))
            return res
        off = self.offsets[l - 1]
        P = self.P
        res = []
        coefs = self.coeffs(l - 1) if kind == 2 else None
        m = 2 * K + 1
        for c in range(cout):
            acc = [P[off + cout * cin + c], 0.0, 0.0]
            for j in range(cin):
                w = P[off + c * cin + j]
                acc = [acc[i] + w * z[j][i] for i in range(3)]
            if kind == 2:
                base = off + cout * cin + cout
                for j in range(cin):
                    for k in range(-K, K + 1):
                        idx = (c * cin + j) * m + k + K
                        R = complex(P[base + idx], P[base + cout * cin * m + idx])
                        om = 2 * math.pi * k / self.L
                        e = R * coefs[j][k] * cmath.exp(1j * om * x)
                        acc[0] += e.real
                        acc[1] += (1j * om * e).real
                        acc[2] += (-om * om * e).real
            res.append(tuple(acc))
        return res

    def coeffs(self, l: int):
        if l in self.coef:
            return self.coef[l]
        K = self.net["layers"][l][3]
        N, L = self.N, self.L
        vals = [self.jets(l, L * i / N) for i in range(N)]
        cin = len(vals[0])
        res = []
        for j in range(cin):
            d = {}
            for k in range(-K, K + 1):
                d[k] = sum(vals[i][j][0] * cmath.exp(-2j * math.pi * k * i / N)
                           for i in range(N)) / N
            res.append(d)
        self.coef[l] = res
        return res

    def output(self, x: float):
        return self.jets(len(self.net["layers"]), x)[0]


def float_solution(zeta: dict, L: float, g0: float, g1: float, t: float) -> float:
    u = g0 + (g1 - g0) * t / L
    for k, (a, c) in zeta.items():
        z = complex(float(a), float(c))
        if k == 0:
            u += z.real * t * (L - t) / 2
            continue
        w = 2 * math.pi * k / L
        u += ((z * cmath.exp(1j * w * t)).real - z.real) / (w * w)
    return u


# ---------------------------------------------------------------------------------------------
# The stated limits of acceptance, transcribed from Spec.lean of the network family and of
# this family.


def budget(kinds, widths, modes, L: Q, B: Q, M0: Q) -> list[Q]:
    out_ = [M0]
    for l, kind in enumerate(kinds):
        cin, K, M = widths[l], modes[l], out_[-1]
        if kind == 0:
            out_.append(2 * (cin * B * M + B) + 1)
        elif kind == 1:
            out_.append(2 ** 8 * M * M)
        else:
            omega = 31 * Q(K + 1) / L + 1
            spec_t = 300 * (omega + 1) ** 2 * (B * (2 * (2 * (M * 1) + 1) + 1) + 1)
            chan = (2 * K + 1) * (2 * spec_t + 1)
            out_.append(2 * ((2 * (cin * B * M + B) + 1) + (2 * cin * chan + cin)) + 1)
    return out_


def within_limits(net, q, L: float, g0: float, g1: float):
    """PoissonFnoLimits with B the largest parameter magnitude (at least 1) and M0 the largest
    end of the input jets (at least 1): returns the decision and log2 of the final budget."""
    B = max([Q(1)] + [abs(Q(p)) for p in net["params"]])
    M0 = max([Q(1)] + [abs(Q(x)) for a in q[1:] for x in a])
    Lq = Q(L)
    bud = budget(net["kinds"], net["widths"], net["modes"], Lq, B, M0)
    limit = {0: Q(2) ** 700, 1: Q(2) ** 200, 2: Q(2) ** 390}
    ok = (Q(1, 2 ** 20) <= Lq <= 2 ** 20 and B <= 2 ** 100
          and all(bud[l] <= limit[k] for l, k in enumerate(net["kinds"]))
          and bud[-1] <= Q(2) ** 590 and M0 <= Q(2) ** 590
          and abs(Q(g0)) <= Q(2) ** 800 and abs(Q(g1)) <= Q(2) ** 800)
    return ok, math.log2(bud[-1])


# ---------------------------------------------------------------------------------------------


SIN = {1: (Q(0), Q(-1, 2)), -1: (Q(0), Q(1, 2))}
SIN_COS = {1: (Q(0), Q(-1, 2)), -1: (Q(0), Q(1, 2)), 2: (Q(1, 4), Q(0)), -2: (Q(1, 4), Q(0))}
R1 = F.unbits(0x3F99F02F6222C720)


def exact_net(K: int):
    if K == 1:
        params = [0.0, 0.0, R1, 0.0, R1, 0.0, 0.0, 0.0]
    else:
        params = [0.0, 0.0, R1 / 4, R1, 0.0, R1, R1 / 4, 0.0, 0.0, 0.0, 0.0, 0.0]
    return {"layers": [(2, 1, 1, K)], "params": params, "kinds": [2], "widths": [1, 1],
            "modes": [K]}


def companion_net():
    raw = (HERE / "companion.json").read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != FIXTURE_SHA256:
        raise SystemExit(f"companion.json has SHA-256 {digest}, not {FIXTURE_SHA256}")
    d = json.loads(raw)
    kinds, widths, modes = d["kinds"], d["widths"], d["modes"]
    layers = [(k, widths[l], widths[l + 1], modes[l]) for l, k in enumerate(kinds)]
    net = {"layers": layers, "params": [float.fromhex(h) for h in d["params"]], "kinds": kinds,
           "widths": widths, "modes": modes}
    return net, d


ARCHIVED = (64, 225, 256, 1024)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("fno_module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    fault = args.fault
    chk = Checker(args.host, args.module, fault, args.jobs)
    jets = F.Host(args.host, args.fno_module, None, args.jobs)

    # Synthetic networks against the exact-rational reference.
    print("synthetic networks: n, status, bound, eps, delta, max |v - u|, max |r| at the points")
    synthetic = [("exact K=1, sin", exact_net(1), SIN, 1, 0.0, 0.0, 0.5),
                 ("exact K=2, sin + cos/2", exact_net(2), SIN_COS, 2, 0.0, 0.0, 0.5),
                 ("net1, sin", F.NET1, SIN, 1, 0.0, 0.0, 10.0),
                 ("net1, sin, g = (1/4, -1/2)", F.NET1, SIN, 1, 0.25, -0.5, 10.0),
                 ("net3 to one channel, sin", F.NET3, SIN, 1, 0.0, 0.0, 10.0)]
    units = [(case, n) for case in synthetic for n in (4, 16, 64)]

    def synth(unit):
        (label, net, zeta, K, g0, g1, tol), n = unit
        xs = ends_mesh(n)
        q = chk.trig(xs, 1.0, boxes_of(zeta, K))
        return xs, chk.check(xs, 1.0, q, net, g0, g1, tol)
    for ((label, net, zeta, K, g0, g1, tol), n), (xs, r) in zip(units, chk.map(synth, units)):
        if contract(f"{label}, n={n}", r, 1.0, tol, True):
            emax, rmax = reference_checks(f"{label}, n={n}", r, xs, zeta, net, g0, g1,
                                          per_cell=2 if n <= 16 else 0)
            print(f"  {label:32s} {n:4d} {r[0]} {r[1]:.4g} {r[2]:.4g} {r[3]:.3g} "
                  f"{emax:.3g} {rmax:.3g}")
        else:
            fail(f"{label}, n={n}: status {r[0]}")

    # Statuses of invalid and rejected input.
    xs = ends_mesh(8)
    q = chk.trig(xs, 1.0, boxes_of(SIN, 1))
    e1 = exact_net(1)
    cases = [
        ("two output channels", xs, 1.0, q, {**e1, "kinds": [2], "widths": [1, 2], "modes": [1],
                                              "params": e1["params"] * 2}, 0.0, 0.0, 1.0, 1),
        ("unsupported kind", xs, 1.0, q, {**F.NET1, "kinds": [0, 2, 3, 0]}, 0.0, 0.0, 1.0, 1),
        ("NaN boundary value", xs, 1.0, q, e1, 0.0, math.nan, 1.0, 1),
        ("infinite tolerance", xs, 1.0, q, e1, 0.0, 0.0, math.inf, 1),
        ("mesh not from 0", [0.125] + xs[1:], 1.0, q, e1, 0.0, 0.0, 1.0, 1),
        ("forcing one jet short", xs, 1.0, [q[0], q[1][:-1]] + q[2:], e1, 0.0, 0.0, 1.0, 1),
        ("overflowing lifting weight", xs, 1.0, q,
         {**F.NET1, "params": [1e300] + F.NET1["params"][1:]}, 0.0, 0.0, 1.0, 3),
    ]
    for (label, xs_, L, q_, net, g0, g1, tol, want), r in zip(
            cases, chk.map(lambda c: chk.check(*c[1:8]), cases)):
        if r[0] != want:
            fail(f"{label}: status {r[0]}, expected {want}")
        contract(label, r, L, tol, want != 1)
    print(f"  {len(cases)} invalid or rejected inputs with the expected statuses")

    # The published checkpoint.
    net, data = companion_net()
    zeta = SIN_COS
    model = FloatModel(net, zeta)
    print("published checkpoint: n, status, bound, eps, delta, value width, d2 width, ms per call")

    def published(n):
        xs = ends_mesh(n)
        q = chk.trig(xs, 1.0, boxes_of(zeta, 2))
        return xs, q, chk.check(xs, 1.0, q, net, 0.0, 0.0, 0.02), jets.fno(xs, q, net)
    rows = []
    for n, (xs, q, r, out_) in zip(ARCHIVED, chk.map(published, ARCHIVED)):
        contract(f"checkpoint, n={n}", r, 1.0, 0.02, True)
        if r[0] != 2:
            fail(f"checkpoint, n={n}: status {r[0]}, expected 2")
        if out_[0] != 0:
            fail(f"checkpoint, n={n}: fno status {out_[0]}")
            continue
        vw = max(h - l for l, h in zip(out_[1], out_[2]))
        dw = max(h - l for l, h in zip(out_[5], out_[6]))
        ms = chk.bench(xs, 1.0, q, net, 0.0, 0.0, 0.02)
        rows.append((n, r, xs, out_))
        print(f"  {n:5d} {r[0]} {r[1]:.4g} {r[2]:.4g} {r[3]:.3g} {vw:.3g} {dw:.3g} {ms:.1f}")
        if n == 225:
            ok, lb = within_limits(net, q, 1.0, 0.0, 0.0)
            print(f"  within PoissonFnoLimits: {ok}, final budget 2^{lb:.1f}")
            if not ok:
                fail("checkpoint: outside the stated limits")
    # The widths after each layer, from the network family's fno on the first l layers.
    xs = ends_mesh(1024)
    q = chk.trig(xs, 1.0, boxes_of(zeta, 2))
    print("  widths after each layer on 1024 cells: layer, kind, largest value width, largest "
          "second-derivative width")
    subs, count = [], 0
    for l, layer in enumerate(net["layers"]):
        count += len(F.layer_params(0, layer))
        subs.append({"kinds": net["kinds"][:l + 1], "widths": net["widths"][:l + 2],
                     "modes": net["modes"][:l + 1], "params": net["params"][:count]})
    for l, (layer, o) in enumerate(zip(net["layers"], jets.map(lambda u: jets.fno(xs, q, u),
                                                                subs))):
        vw = max(h - lo for lo, h in zip(o[1], o[2]))
        dw = max(h - lo for lo, h in zip(o[5], o[6]))
        print(f"  {l + 1} {layer[0]} {vw:.3g} {dw:.3g}")
    # Diagnostics in float64: the true residual and error, containment of the float64 values in
    # the program's cells, and the checkpoint's ordinary predictions at every grid point.
    grid = [i / 2048 for i in range(2049)]
    outs = [model.output(t) for t in grid]
    a_ = [model.input(t)[0] for t in grid]
    res = max(abs(-o[2] - a[0]) for o, a in zip(outs, a_))
    err = max(abs(o[0] - float_solution(zeta, 1.0, 0.0, 0.0, t)) for o, t in zip(outs, grid))
    print(f"  float64 continuum model on 2049 points: max |r| {res:.4g}, max |v - u| {err:.4g}, "
          f"|v(0)| {abs(outs[0][0]):.4g}, |v(1)| {abs(outs[-1][0]):.4g}")
    for n, r, xs, out_ in rows:
        bad = 0
        for t, o in zip(grid, outs):
            i = next(i for i in range(1, len(xs) - 2) if xs[i] <= t <= xs[i + 1])
            if not (out_[1][i] <= o[0] <= out_[2][i] and out_[5][i] <= o[2] <= out_[6][i]):
                bad += 1
        print(f"  n={n}: float64 values outside the program's cells: {bad} of {len(grid)}; "
              f"bound / max |v - u| = {r[1] / err:.3g}, eps / max |r| = {r[2] / res:.3g}")
        if bad:
            fail(f"checkpoint, n={n}: {bad} float64 values outside the program's cells")
    print("  ordinary predictions against the float64 continuum model at every grid point: N, "
          "max distance of the float32 and of the float64 predictions, ms per forward pass "
          "(float32)")
    points = 0
    for run in data["runs"]:
        N = run["n"]
        if len(run["y_native"]) != N or len(run["y_float64"]) != N:
            fail(f"predictions on {N} points: {len(run['y_native'])} and "
                 f"{len(run['y_float64'])} values")
            continue
        cont = [model.output(j / N)[0] for j in range(N)]
        dn = max(abs(float.fromhex(y) - c) for y, c in zip(run["y_native"], cont))
        df = max(abs(float.fromhex(y) - c) for y, c in zip(run["y_float64"], cont))
        points += N
        print(f"  {N:5d} {dn:.3g} {df:.3g} {1000 * run['seconds_native']:.3f}")
        if df > 1e-12:
            fail(f"float64 predictions on {N} points: distance {df:.3g} above 1e-12")
        if dn > 1e-6:
            fail(f"float32 predictions on {N} points: distance {dn:.3g} above 1e-6")
    print(f"  {points} prediction points compared")

    print(f"undecided comparisons: {undecided[0]}")
    if fault:
        if failures:
            print(f"fault {fault}: detected, {len(failures)} violations")
            return 0
        print(f"fault {fault}: not detected")
        return 1
    for f in failures:
        print("FAIL", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
