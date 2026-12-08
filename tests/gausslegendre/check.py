# /// script
# requires-python = ">=3.12"
# ///
"""The two-point Gauss-Legendre rule of the module libgausslegendre against exact rational
arithmetic, and its total sound widths against the panel and midpoint rules of libintegration.

Calls the exports gaussNodes, gaussLegendre2, and gaussPolynomial of
build/verified/libgausslegendre.wasm, and integratePanels and integrateMidpoint of
build/verified/libintegration.wasm, in the Wasmtime host.  It requires:

- the isolation of 1/sqrt 3 between the doubles 0x3FE279A74590331C and 0x3FE279A74590331D, by
  3 lo^2 < 1 < 3 hi^2 in exact arithmetic;
- that every node interval of gaussNodes contains the exact node c -/+ (h/2)/sqrt 3, decided with
  squares in exact arithmetic;
- status 3 exactly for invalid input, and status 0 at the acceptance thresholds of
  gaussLegendre2_master (|a|, |b|, m4 at 2^100 and node intervals at 2^400);
- the inclusion of the exact integral of random cubics, which gaussPolynomial certifies with no
  premise, of x^4 with |p''''| <= 24, and of rigorous enclosures of e - 1 and 1 - cos 1, whose
  integrands' node intervals and fourth-derivative bounds the script encloses with Taylor series
  in Python's fractions on the node intervals that gaussNodes returns;
- that every node interval is at most (|x_i| + |x_{i+1}|) 2^-48 + 2^-1066 wide, the width clause
  of gaussNodes_master;
- that every accepted result of gaussLegendre2 within the distance conditions (|a|, |b|, and m4
  at most 2^100) has its ends at or beyond gaussLow - R and gaussHigh + R and within gaussDist of
  them, all computed exactly: R = sum m4 h^5/4320, gaussLow and gaussHigh the rule on the lower
  and the upper ends of the node intervals, and gaussDist = (N + 2)((S + 2R) 2^-48 + 2^-1070) +
  Z 2^-1072 + R 2^-20 + N 2^-550.

It reports the total widths of the three rules on exp and sin over [0, 1] at equal numbers of
evaluations of the integrand against the widths that their distance theorems bound, and splits the
Gauss width into the remainder, the width of the node intervals, and the rest, which is the
arithmetic's rounding.  Usage: uv run
tests/gausslegendre/check.py [--jobs J] HOST GAUSS_MODULE INTEGRATION_MODULE.  It runs J calls at
a time with --jobs J and four without.  Fails on any violated status or inclusion."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
INF = math.inf
NAN = math.nan
IV = "list:i64,f64,f64"
VEC = "list:i64,array-u64,array-u64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


class Host:
    """Calls with file arguments, run `jobs` at a time on modules that the host compiles once."""

    def __init__(self, host: str, work: Path, modules: dict[str, str], jobs: int):
        self.host, self.work, self.jobs, self.calls, self.count = host, work, jobs, [], 0
        self.modules = {}
        for name, path in modules.items():
            out = str(Path(path).with_suffix(".cwasm"))
            subprocess.run([host, "compile", path, out], check=True)
            self.modules[name] = out

    def arg(self, x) -> str:
        if isinstance(x, list):
            self.count += 1
            p = self.work / f"a{self.count}.bin"
            p.write_bytes(struct.pack(f"<{len(x)}Q", *map(bits, x)))
            return f"file-u64:{p}"
        return f"f64:{bits(x)}"

    def add(self, module, export, kind, *args) -> int:
        self.calls.append([self.host, "call", self.modules[module], export, kind] +
                          [self.arg(a) for a in args])
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.calls = []
        return out


failures: list[str] = []


def require(ok: bool, what: str):
    if not ok:
        failures.append(what)


def iv(words):
    return words[0], unbits(words[1]), unbits(words[2])


def contains(words, lo: Fraction, hi: Fraction) -> bool:
    s, a, b = iv(words)
    return s == 0 and Fraction(a) <= lo and hi <= Fraction(b)


# Exact enclosures.

def exp_iv(t: Fraction) -> tuple[Fraction, Fraction]:
    """exp t for 0 <= t <= 2: a partial sum and the remainder bound 8 t^(n+1)/(n+1)!."""
    s, term, n = Fraction(0), Fraction(1), 0
    while True:
        s += term
        n += 1
        term = term * t / n
        if term < Fraction(1, 2 ** 80):
            return s, s + 8 * term


def sincos_iv(t: Fraction) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """sin t and cos t for 0 <= t <= 2 between consecutive partial sums of their alternating
    series."""
    s, c, term, n = Fraction(0), Fraction(0), Fraction(1), 0
    while True:
        if n % 4 == 0:
            c += term
        elif n % 4 == 1:
            s += term
        elif n % 4 == 2:
            c -= term
        else:
            s -= term
        n += 1
        term = term * t / n
        if n > 4 and term < Fraction(1, 2 ** 80):
            e = 2 * term
            return s - e, s + e, c - e, c + e


def exact_nodes(x: Fraction, y: Fraction):
    c, e2 = (x + y) / 2, (y - x) ** 2 / 12
    return c, e2


def node_contains(lo: float, hi: float, c: Fraction, e2: Fraction, second: bool) -> bool:
    """lo <= c -/+ sqrt(e2) <= hi, decided with squares."""
    L, H = Fraction(lo) - c, Fraction(hi) - c
    if second:  # node c + e, e = sqrt(e2) >= 0
        return (L <= 0 or L * L <= e2) and H >= 0 and H * H >= e2
    return L <= 0 and L * L >= e2 and (H >= 0 or H * H <= e2)


def gauss_terms(xs, flo, fhi, m4):
    """gaussLow, gaussHigh, R = gaussRemainderReal, and gaussDist of Spec.lean, exactly."""
    n = len(m4)
    F = [Fraction(v) for v in flo]
    G = [Fraction(v) for v in fhi]
    M = [max(abs(a), abs(b)) for a, b in zip(F, G)]
    lo = hi = S = Z = R = Fraction(0)
    for i in range(n):
        h = Fraction(xs[i + 1]) - Fraction(xs[i])
        lo += h * (F[2 * i] + F[2 * i + 1]) / 2
        hi += h * (G[2 * i] + G[2 * i + 1]) / 2
        mu = (M[2 * i] + M[2 * i + 1]) / 2
        S += h * mu
        Z += mu
        R += Fraction(m4[i]) * h ** 5 / 4320
    D = ((n + 2) * ((S + 2 * R) / 2 ** 48 + Fraction(1, 2 ** 1070)) + Z / 2 ** 1072
         + R / 2 ** 20 + Fraction(n, 2 ** 550))
    return lo, hi, R, D


def gauss_distance_ok(words, xs, flo, fhi, m4, what: str) -> tuple[Fraction, Fraction]:
    """Requires the bracket and the distance clause of GaussSpec for an accepted result, and returns
    the width bound gaussHigh - gaussLow + 2R + 2D and the larger ratio of an end's distance to D."""
    _, a, b = iv(words)
    lo, hi, R, D = gauss_terms(xs, flo, fhi, m4)
    A, B = Fraction(a), Fraction(b)
    require(A <= lo - R and hi + R <= B, f"{what}: bracket")
    require(abs(A - (lo - R)) <= D and abs(B - (hi + R)) <= D, f"{what}: distance")
    return hi - lo + 2 * R + 2 * D, max(abs(A - (lo - R)), abs(B - (hi + R))) / D


def panel_bound(xs, plo, phi):
    """The width that integratePanels_near and the bracket of integratePanels bound:
    panelHigh - panelLow + 2 ((N + 2)(S 2^-48 + 2^-1071) + Z 2^-1073)."""
    n = len(plo)
    lo = hi = S = Z = Fraction(0)
    for i in range(n):
        h = Fraction(xs[i + 1]) - Fraction(xs[i])
        a, b = Fraction(plo[i]), Fraction(phi[i])
        m = max(abs(a), abs(b))
        lo += h * a
        hi += h * b
        S += h * m
        Z += m
    D = (n + 2) * (S / 2 ** 48 + Fraction(1, 2 ** 1071)) + Z / 2 ** 1073
    return hi - lo + 2 * D


def midpoint_bound(xs, ts, mlo, mhi, lip):
    """The width that the distance clause of MidpointSpec bounds:
    panelHigh - panelLow + 2 Rm + 2 Dm."""
    n = len(mlo)
    lo = hi = S = Z = Rm = Fraction(0)
    for i in range(n):
        x, y, t = Fraction(xs[i]), Fraction(xs[i + 1]), Fraction(ts[i])
        a, b = Fraction(mlo[i]), Fraction(mhi[i])
        m = max(abs(a), abs(b))
        lo += (y - x) * a
        hi += (y - x) * b
        S += (y - x) * m
        Z += m
        Rm += Fraction(lip[i]) * ((t - x) ** 2 + (y - t) ** 2) / 2
    Dm = ((n + 2) * ((S + 2 * Rm) / 2 ** 48 + Fraction(1, 2 ** 1071)) + Z / 2 ** 1073 + Rm / 2 ** 20
          + Fraction(n, 2 ** 850))
    return hi - lo + 2 * Rm + 2 * Dm


def mesh(a: float, b: float, n: int) -> list[float]:
    return [a + (b - a) * i / n if i < n else b for i in range(n + 1)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("gauss")
    parser.add_argument("integration")
    args = parser.parse_args()
    host_path, gauss_mod, integ_mod = args.host, args.gauss, args.integration
    # The isolation of the node.
    lo, hi = unbits(0x3FE279A74590331C), unbits(0x3FE279A74590331D)
    require(3 * Fraction(lo) ** 2 < 1 < 3 * Fraction(hi) ** 2, "isolation of 1/sqrt 3")
    print("isolation: 3 lo^2 < 1 < 3 hi^2 for the adjacent doubles around 1/sqrt 3")
    with tempfile.TemporaryDirectory() as tmp:
        H = Host(host_path, Path(tmp), {"g": gauss_mod, "i": integ_mod}, args.jobs)
        # Node enclosures.
        meshes = [mesh(0.0, 1.0, 4), mesh(-3.0, 7.0, 10), [0.0, 0.5, 0.5, 1.0], mesh(1e-300, 1.0, 64),
                  sorted(random.Random(7).uniform(-100, 100) for _ in range(50))]
        calls = [H.add("g", "gaussNodes", VEC, xs) for xs in meshes]
        out = H.run()
        checked = 0
        node_ratio = Fraction(0)
        for xs, w in zip(meshes, out):
            require(w[0] == 0, f"gaussNodes status {w[0]}")
            n = len(xs) - 1
            vals = [unbits(v) for v in w[1:]]
            los, his = vals[:2 * n], vals[2 * n:]
            for i in range(n):
                c, e2 = exact_nodes(Fraction(xs[i]), Fraction(xs[i + 1]))
                require(node_contains(los[2 * i], his[2 * i], c, e2, False), f"node 1 of cell {i}")
                require(node_contains(los[2 * i + 1], his[2 * i + 1], c, e2, True), f"node 2 of cell {i}")
                bound = ((abs(Fraction(xs[i])) + abs(Fraction(xs[i + 1]))) / 2 ** 48
                         + Fraction(1, 2 ** 1066))
                for j in (2 * i, 2 * i + 1):
                    wd = Fraction(his[j]) - Fraction(los[j])
                    require(wd <= bound, f"node interval {j}: width {float(wd)} above the bound")
                    node_ratio = max(node_ratio, wd / bound)
                checked += 2
        print(f"node enclosures: {checked} intervals of {len(meshes)} meshes contain the exact nodes; "
              f"the largest ratio of a width to its bound (|x_i| + |x_i+1|) 2^-48 + 2^-1066 is "
              f"{float(node_ratio):.3f}")

        # Statuses and acceptance.
        T = 2.0 ** 100
        status_cases = [
            ("valid constant", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [0.0], 0.0, 1.0, 0),
            ("acceptance thresholds", [-T, 0.0, T], [-2.0 ** 400] * 4, [2.0 ** 400] * 4, [T, T], -T, T, 0),
            ("m4 < 0", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [-1.0], 0.0, 1.0, 3),
            ("m4 NaN", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [NAN], 0.0, 1.0, 3),
            ("flo > fhi", [0.0, 1.0], [2.0, 1.0], [1.0, 1.0], [0.0], 0.0, 1.0, 3),
            ("sizes", [0.0, 1.0], [1.0], [1.0], [0.0], 0.0, 1.0, 3),
            ("last point", [0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [0.0], 0.0, 2.0, 3),
            ("descending", [1.0, 0.0], [1.0, 1.0], [1.0, 1.0], [0.0], 1.0, 0.0, 3),
            ("remainder overflow", [0.0, 1e200], [1.0, 1.0], [1.0, 1.0], [MAXF], 0.0, 1e200, 1),
            ("value overflow", [0.0, 1.0], [-MAXF, -MAXF], [MAXF, MAXF], [0.0], 0.0, 1.0, 1)]
        for c in status_cases:
            H.add("g", "gaussLegendre2", IV, *c[1:7])
        out = H.run()
        dist_checks = 0
        for c, w in zip(status_cases, out):
            require(w[0] == c[7], f"{c[0]}: status {w[0]}, expected {c[7]}")
            if w[0] == 0:
                gauss_distance_ok(w, c[1], c[2], c[3], c[4], c[0])
                dist_checks += 1
        print(f"statuses: {len(status_cases)} inputs, status 0 at the acceptance thresholds; "
              f"bracket and distance of {dist_checks} accepted results")

        # Cubics with no premise, and x^4.
        rng = random.Random(11)
        cubics = []
        for _ in range(40):
            co = [rng.uniform(-10, 10) for _ in range(4)]
            a = rng.uniform(-5, 0)
            b = a + rng.uniform(0.1, 5)
            cubics.append((co, mesh(a, b, rng.choice([1, 2, 7, 32])), a, b))
        for co, xs, a, b in cubics:
            H.add("g", "gaussPolynomial", IV, co, xs, [0.0] * (len(xs) - 1), a, b)
        quart = (mesh(0.0, 1.0, 16), [24.0] * 16)
        H.add("g", "gaussPolynomial", IV, [0.0, 0.0, 0.0, 0.0, 1.0], quart[0], quart[1], 0.0, 1.0)
        out = H.run()
        widths = []
        for (co, xs, a, b), w in zip(cubics, out):
            A, B = Fraction(a), Fraction(b)
            exact = sum(Fraction(co[k]) * (B ** (k + 1) - A ** (k + 1)) / (k + 1) for k in range(4))
            require(contains(w, exact, exact), f"cubic {co} on [{a}, {b}]: {iv(w)}")
            widths.append((unbits(w[2]) - unbits(w[1])) / max(abs(float(exact)), 1e-300))
        require(contains(out[-1], Fraction(1, 5), Fraction(1, 5)), "x^4 with m4 = 24")
        print(f"cubics: 40 exact integrals contained with no premise, relative widths at most "
              f"{max(widths):.1e}; x^4 on 16 cells with |p''''| <= 24: width "
              f"{unbits(out[-1][2]) - unbits(out[-1][1]):.2e}")

        # Width comparison at equal numbers of evaluations.
        e1 = exp_iv(Fraction(1))
        _, _, c1lo, c1hi = sincos_iv(Fraction(1))
        refs = {"exp": (e1[0] - 1, e1[1] - 1), "sin": (1 - c1hi, 1 - c1lo)}
        evals = [8, 32, 128, 512, 2048]
        print("total sound widths on [0, 1] at E evaluations of the integrand, with the widths that "
              "the distance theorems bound in parentheses:")
        print("  f        E          panel              midpoint                Gauss          "
              "Gauss: 2R      nodes     rest  dist/D")
        for name in ("exp", "sin"):
            rows = []
            for E in evals:
                # Panel: E - 1 cells, the exact range from the two ends of each cell.
                np_ = E - 1
                xs = mesh(0.0, 1.0, np_)
                ends = [exp_iv(Fraction(x)) if name == "exp" else sincos_iv(Fraction(x))[:2] for x in xs]
                plo = [down(ends[i][0]) for i in range(np_)]
                phi = [up(ends[i + 1][1]) for i in range(np_)]
                kp = H.add("i", "integratePanels", IV, xs, plo, phi, 0.0, 1.0)
                # Midpoint: E cells, the value at the midpoint and the slope bound.
                xm = mesh(0.0, 1.0, E)
                ts = [(xm[i] + xm[i + 1]) / 2 for i in range(E)]
                vm = [exp_iv(Fraction(t)) if name == "exp" else sincos_iv(Fraction(t))[:2] for t in ts]
                if name == "exp":
                    lip = [up(exp_iv(Fraction(xm[i + 1]))[1]) for i in range(E)]
                else:
                    lip = [up(sincos_iv(Fraction(xm[i]))[3]) for i in range(E)]
                km = H.add("i", "integrateMidpoint", IV, xm, ts, [down(v[0]) for v in vm],
                           [up(v[1]) for v in vm], lip, 0.0, 1.0)
                rows.append((E, np_, xs, xm, kp, km, plo, phi, ts, vm, lip))
            out = H.run()
            # Gauss: E/2 cells; the node intervals from gaussNodes.
            ncalls = []
            for E, *_ in rows:
                xg = mesh(0.0, 1.0, E // 2)
                ncalls.append((xg, H.add("g", "gaussNodes", VEC, xg)))
            nout = H.run()
            gcalls = []
            for (xg, _), w in zip(ncalls, nout):
                n = len(xg) - 1
                vals = [unbits(v) for v in w[1:]]
                los, his = vals[:2 * n], vals[2 * n:]
                flo, fhi = [], []
                for lo_, hi_ in zip(los, his):
                    if name == "exp":
                        flo.append(down(exp_iv(Fraction(lo_))[0]))
                        fhi.append(up(exp_iv(Fraction(hi_))[1]))
                    else:
                        flo.append(down(sincos_iv(Fraction(lo_))[0]))
                        fhi.append(up(sincos_iv(Fraction(hi_))[1]))
                if name == "exp":
                    m4 = [up(exp_iv(Fraction(xg[i + 1]))[1]) for i in range(n)]
                else:
                    m4 = [up(sincos_iv(Fraction(xg[i + 1]))[1]) for i in range(n)]
                rem = sum(Fraction(m4[i]) * (Fraction(xg[i + 1]) - Fraction(xg[i])) ** 5 / 4320
                          for i in range(n))
                unc = sum((Fraction(xg[i + 1]) - Fraction(xg[i])) / 2 *
                          (Fraction(fhi[2 * i]) - Fraction(flo[2 * i]) +
                           Fraction(fhi[2 * i + 1]) - Fraction(flo[2 * i + 1])) for i in range(n))
                gcalls.append((H.add("g", "gaussLegendre2", IV, xg, flo, fhi, m4, 0.0, 1.0), rem, unc,
                               xg, flo, fhi, m4))
            gout = H.run()
            ref = refs[name]
            for (E, np_, xs, xm, kp, km, plo, phi, ts, vm, lip), (_, rem, unc, xg, flo, fhi, m4), gw \
                    in zip(rows, gcalls, gout):
                for label, w in (("panel", out[kp]), ("midpoint", out[km]), ("Gauss", gw)):
                    require(contains(w, *ref), f"{name}, E={E}, {label}: {iv(w)} misses the reference")
                wp = Fraction(unbits(out[kp][2])) - Fraction(unbits(out[kp][1]))
                wm = Fraction(unbits(out[km][2])) - Fraction(unbits(out[km][1]))
                wg = Fraction(unbits(gw[2])) - Fraction(unbits(gw[1]))
                bp = panel_bound(xs, plo, phi)
                bm = midpoint_bound(xm, ts, [down(v[0]) for v in vm], [up(v[1]) for v in vm], lip)
                bg, ratio = gauss_distance_ok(gw, xg, flo, fhi, m4, f"{name}, E={E}")
                for label, wv, bv in (("panel", wp, bp), ("midpoint", wm, bm), ("Gauss", wg, bg)):
                    require(wv <= bv, f"{name}, E={E}, {label}: width above its bound")
                rest = wg - 2 * rem - unc
                print(f"  {name:5s} {E:6d}  {float(wp):8.2e} ({float(bp):8.2e})"
                      f"  {float(wm):8.2e} ({float(bm):8.2e})  {float(wg):8.2e} ({float(bg):8.2e})"
                      f"  {float(2 * rem):8.2e}  {float(unc):8.1e}  {float(rest):8.1e}  "
                      f"{float(ratio):.3f}")
        print("  The columns of the Gauss width: twice the remainder sum m4 h^5/4320, the width "
              "of the node intervals times the weights, and the rest, the outward rounding; "
              "dist/D is the larger distance of an end from gaussLow - R or gaussHigh + R over "
              "gaussDist")

    if failures:
        print(f"{len(failures)} failures:")
        for f in failures[:40]:
            print("  " + f)
        sys.exit(1)
    print("no failures")


if __name__ == "__main__":
    main()
