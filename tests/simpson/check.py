# /// script
# requires-python = ">=3.12"
# ///
"""Simpson's rule of the module libsimpson against exact rational arithmetic.

Calls the exports integrateSimpson and simpsonPolynomial of build/verified/libsimpson.wasm in the
Wasmtime host on a deterministic corpus and compares each result with the exact values that
Python's fractions compute from the binary64 inputs.  For integrateSimpson these are the validity
of the input, the exact ends ruleLow = sum_i h_i (vlo[i] + 4 mlo[i] + vlo[i+1]) / 6 and ruleHigh of
the composite rule, the remainder bound ruleError = sum_i d4[i] h_i^5 / 2880, and, where the case
names an integrand whose certificate the script computes, an exact integral or a rational
enclosure of it.  For simpsonPolynomial they are the validity and the exact integral of the
polynomial.  The script requires every clause of integrateSimpson_master and
simpsonPolynomial_master that these values determine: the statuses (3 exactly for invalid input),
the bracket of [ruleLow - ruleError, ruleHigh + ruleError], the inclusion of the integral in each
accepted result, and, within SimpsonLimits, the distance of each end from the bracket, the
acceptance, and status 1 only outside the limits.

The certificates of exp are rigorous: the script encloses e^x for a dyadic x by its Taylor
polynomial and a bound of the remainder, rounds the enclosure outward to binary64, and takes the
exact midpoints (x_i + x_{i+1})/2, which binary64 need not represent, as the points of the middle
values.  The script also reports widths against the number of cells for x^4 and e^x on [0, 1],
next to the panel integrator's panel and midpoint rules from build/verified/libintegration.wasm,
and the time of one call on 10^5 cells.
Usage: uv run tests/simpson/check.py [--jobs N] HOST MODULE INTEGRATION_MODULE.  It runs N calls
at a time with --jobs N and four without.  Fails on any violated status, bracket, or inclusion."""
import argparse
import concurrent.futures
import math
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
INF = math.inf
NAN = math.nan
IV = "list:i64,f64,f64"
RATIOS: list[Fraction] = []


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def f64(x: float) -> str:
    return f"f64:{bits(x)}"


def down(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, -INF) if Fraction(x) > q else x


def up(q: Fraction) -> float:
    x = float(q)
    return math.nextafter(x, INF) if Fraction(x) < q else x


class Host:
    """Calls collected and run with the host's call mode, `jobs` at a time, on modules that the host
    compiles once to their names with the suffix .cwasm."""

    def __init__(self, host: str, modules: list[str], jobs: int):
        self.host, self.jobs = host, jobs
        self.modules = []
        self.compile_seconds = []
        for module in modules:
            out = str(Path(module).with_suffix(".cwasm"))
            start = time.perf_counter()
            subprocess.run([host, "compile", module, out], check=True)
            self.compile_seconds.append(time.perf_counter() - start)
            self.modules.append(out)
        self.calls: list[list[str]] = []

    def command(self, export, args, module=0, mode="call"):
        return [self.host, mode, self.modules[module], export, IV] + args

    def add(self, export, args, module=0) -> int:
        self.calls.append(self.command(export, args, module))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(x) for x in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


# Exact values.

def valid_nodes(xs, a, b) -> bool:
    return (len(xs) > 0 and math.isfinite(a) and math.isfinite(b)
            and all(math.isfinite(x) for x in xs) and xs[0] == a and xs[-1] == b
            and all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1)))


def valid_simpson(xs, vlo, vhi, mlo, mhi, d4, a, b) -> bool:
    n = len(mlo)
    return (len(xs) == n + 1 and len(mhi) == n and len(vlo) == n + 1 and len(vhi) == n + 1
            and len(d4) == n and valid_nodes(xs, a, b)
            and all(math.isfinite(x) for x in vlo + vhi + mlo + mhi + d4)
            and all(l <= h for l, h in zip(vlo, vhi)) and all(l <= h for l, h in zip(mlo, mhi))
            and all(d >= 0 for d in d4))


def rule_values(xs, vlo, vhi, mlo, mhi, d4):
    """ruleLow, ruleHigh, and ruleError."""
    low = high = err = Fraction(0)
    for i in range(len(mlo)):
        h = Fraction(xs[i + 1]) - Fraction(xs[i])
        low += h * (Fraction(vlo[i]) + 4 * Fraction(mlo[i]) + Fraction(vlo[i + 1])) / 6
        high += h * (Fraction(vhi[i]) + 4 * Fraction(mhi[i]) + Fraction(vhi[i + 1])) / 6
        err += Fraction(d4[i]) * h ** 5 / 2880
    return low, high, err


def emag(lo, hi) -> Fraction:
    return max(abs(Fraction(lo)), abs(Fraction(hi)))


def limits(xs, vlo, vhi, mlo, mhi, d4, a, b) -> bool:
    """SimpsonLimits: |a|, |b|, and every d4[i] at most 2^100, every interval's ends at most
    2^700 in magnitude."""
    return (abs(Fraction(a)) <= 2 ** 100 and abs(Fraction(b)) <= 2 ** 100
            and all(Fraction(d) <= 2 ** 100 for d in d4)
            and all(emag(l, h) <= 2 ** 700 for l, h in zip(vlo, vhi))
            and all(emag(l, h) <= 2 ** 700 for l, h in zip(mlo, mhi)))


def distance(xs, vlo, vhi, mlo, mhi, err) -> Fraction:
    """D = (N + 3) ((S + E) 2^-47 + 2^-960) + E 2^-20 + N 2^-568 + Z 2^-1070."""
    n = len(mlo)
    S = Z = Fraction(0)
    for i in range(n):
        k = emag(vlo[i], vhi[i]) + 4 * emag(mlo[i], mhi[i]) + emag(vlo[i + 1], vhi[i + 1])
        S += (Fraction(xs[i + 1]) - Fraction(xs[i])) * k
        Z += k
    return ((n + 3) * ((S + err) / 2 ** 47 + Fraction(1, 2 ** 960)) + err / 2 ** 20
            + Fraction(n, 2 ** 568) + Z / 2 ** 1070)


def check_rule(label, case, res, failures):
    xs, vlo, vhi, mlo, mhi, d4, a, b, integral = case
    status, lo_bits, hi_bits = res
    valid = valid_simpson(xs, vlo, vhi, mlo, mhi, d4, a, b)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        return
    within = valid and limits(xs, vlo, vhi, mlo, mhi, d4, a, b)
    if within and status != 0:
        failures.append(f"{label}: status {status} within the limits")
    if status == 1 and within:
        failures.append(f"{label}: status 1 within the limits")
    if status != 0:
        return
    lo, hi = unbits(lo_bits), unbits(hi_bits)
    if not (math.isfinite(lo) and math.isfinite(hi) and lo <= hi):
        failures.append(f"{label}: accepted with ends {lo!r}, {hi!r}")
        return
    low, high, err = rule_values(xs, vlo, vhi, mlo, mhi, d4)
    L, U = Fraction(lo), Fraction(hi)
    if not (L <= low - err and high + err <= U):
        failures.append(f"{label}: [{lo!r}, {hi!r}] misses [{float(low - err)!r}, "
                        f"{float(high + err)!r}]")
    if within:
        D = distance(xs, vlo, vhi, mlo, mhi, err)
        d = max(abs(L - (low - err)), abs(U - (high + err)))
        if d > D:
            failures.append(f"{label}: distance {float(d):.3g} over the bound {float(D):.3g}")
        RATIOS.append(d / D)
    if integral is not None and not (L <= integral[0] and integral[1] <= U):
        failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral "
                        f"[{float(integral[0])!r}, {float(integral[1])!r}]")


def poly_integral(c, a, b) -> Fraction:
    A, B = Fraction(a), Fraction(b)
    return sum(Fraction(ck) * (B ** (k + 1) - A ** (k + 1)) / (k + 1) for k, ck in enumerate(c))


def check_poly(label, case, res, failures):
    c, xs, a, b = case
    status, lo_bits, hi_bits = res
    valid = valid_nodes(xs, a, b) and all(math.isfinite(x) for x in c) and len(c) <= 4096
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
        return
    if status != 0:
        return
    lo, hi = unbits(lo_bits), unbits(hi_bits)
    if not (math.isfinite(lo) and math.isfinite(hi) and lo <= hi):
        failures.append(f"{label}: accepted with ends {lo!r}, {hi!r}")
        return
    integral = poly_integral(c, a, b)
    if not (Fraction(lo) <= integral <= Fraction(hi)):
        failures.append(f"{label}: [{lo!r}, {hi!r}] misses the integral {float(integral)!r}")


# Rigorous enclosures of exp.

def exp_enclose(x: Fraction, terms: int = 40) -> tuple[Fraction, Fraction]:
    """[l, u] with l <= e^x <= u for |x| <= 2: the Taylor polynomial of degree terms - 1 and the
    Lagrange remainder |x|^terms / terms! e^|x| <= |x|^terms / terms! 3^2."""
    s = Fraction(0)
    t = Fraction(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    r = abs(t) * 9
    return s - r, s + r


def exp_certificate(xs):
    """The caller's input of integrateSimpson for e^x on the mesh xs: outward binary64 intervals of
    e^x at the points and at the exact midpoints, and d4[i] an upper bound of e^x on the cell."""
    vlo, vhi, mlo, mhi, d4 = [], [], [], [], []
    for x in xs:
        l, u = exp_enclose(Fraction(x))
        vlo.append(down(l))
        vhi.append(up(u))
    for x, y in zip(xs, xs[1:]):
        l, u = exp_enclose((Fraction(x) + Fraction(y)) / 2)
        mlo.append(down(l))
        mhi.append(up(u))
        d4.append(up(exp_enclose(Fraction(y))[1]))
    return vlo, vhi, mlo, mhi, d4


def quartic_certificate(xs):
    """The input of integrateSimpson for x^4: outward intervals of x^4 at the points and at the
    exact midpoints, and d4 = 24."""
    vlo = [down(Fraction(x) ** 4) for x in xs]
    vhi = [up(Fraction(x) ** 4) for x in xs]
    mids = [((Fraction(x) + Fraction(y)) / 2) ** 4 for x, y in zip(xs, xs[1:])]
    return vlo, vhi, [down(m) for m in mids], [up(m) for m in mids], [24.0] * (len(xs) - 1)


def uniform(a: float, b: float, n: int) -> list[float]:
    return [b if i == n else a + (b - a) * i / n for i in range(n + 1)]


def rule_corpus():
    out = []
    e1 = 1.0 + 2.0 ** -52

    def add(label, xs, vlo, vhi, mlo, mhi, d4, a, b, integral=None):
        out.append((label, (xs, vlo, vhi, mlo, mhi, d4, a, b, integral)))

    for n in (1, 4, 16):
        u = uniform(0.0, 1.0, n)
        q = Fraction(1, 5)
        add(f"x^4 on {n} cells", u, *quartic_certificate(u), 0.0, 1.0, (q, q))
        el, eu = exp_enclose(Fraction(1))
        add(f"e^x on {n} cells", u, *exp_certificate(u), 0.0, 1.0, (el - 1, eu - 1))
    u = uniform(-2.0, 2.0, 7)
    l2, u2 = exp_enclose(Fraction(2))
    m2l, m2u = exp_enclose(Fraction(-2))
    add("e^x on 7 cells of [-2, 2]", u, *exp_certificate(u), -2.0, 2.0, (l2 - m2u, u2 - m2l))
    xs = [1.0, e1, 1.0 + 2 * 2.0 ** -52, 1.0 + 3 * 2.0 ** -52]
    q = (Fraction(xs[-1]) ** 5 - 1) / 5
    add("x^4 on cells of one ulp, midpoints not in binary64", xs, *quartic_certificate(xs),
        xs[0], xs[-1], (q, q))
    add("one point", [0.0], [0.0], [0.0], [], [], [], 0.0, 0.0, (Fraction(0), Fraction(0)))
    add("constant 3", [0.0, 2.0], [3.0, 3.0], [3.0, 3.0], [3.0], [3.0], [0.0], 0.0, 2.0,
        (Fraction(6), Fraction(6)))
    add("cell of length 0 with a wide middle interval", [0.0, 0.5, 0.5, 1.0],
        [0.0, 0.5, 0.5, 1.0], [0.0, 0.5, 0.5, 1.0], [0.25, -1e300, 0.75], [0.25, 1e300, 0.75],
        [0.0, 0.0, 0.0], 0.0, 1.0, (Fraction(1, 2), Fraction(1, 2)))
    add("subnormal values", [0.0, 1.0], [5e-324, 5e-324], [1e-323, 1e-323], [5e-324], [1e-323],
        [0.0], 0.0, 1.0)
    add("signed zeros", [-0.0, 0.0, 1.0], [-0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [-0.0, 0.0],
        [0.0, 0.0], [0.0, 0.0], -0.0, 1.0)
    add("bound at the largest float", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.0625], [0.0625],
        [MAXF], 0.0, 1.0)
    add("width 1e300", [0.0, 1e300], [0.0, 0.0], [0.0, 0.0], [0.0], [0.0], [1.0], 0.0, 1e300)
    add("values at the largest float", [0.0, 1.0], [MAXF, MAXF], [MAXF, MAXF], [MAXF], [MAXF],
        [0.0], 0.0, 1.0)
    add("empty mesh", [], [], [], [], [], [], 0.0, 0.0)
    add("mesh ends at 1, b = 2", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 2.0)
    add("vlo shorter", [0.0, 1.0], [0.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 1.0)
    add("d4 missing", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [], 0.0, 1.0)
    add("reversed point interval", [0.0, 1.0], [0.0, 2.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0,
        1.0)
    add("reversed middle interval", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.4], [0.0], 0.0,
        1.0)
    add("negative bound", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [-1.0], 0.0, 1.0)
    add("NaN bound", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [NAN], 0.0, 1.0)
    add("infinite bound", [0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [INF], 0.0, 1.0)
    add("NaN value", [0.0, 1.0], [NAN, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 1.0)
    add("points out of order", [1.0, 0.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 1.0, 0.0)
    return out


def poly_corpus():
    e1 = 1.0 + 2.0 ** -52
    return [
        ("constant", ([1.0], [0.0, 1.0], 0.0, 1.0)),
        ("x^4 on 4 cells", ([0.0, 0.0, 0.0, 0.0, 1.0], uniform(0.0, 1.0, 4), 0.0, 1.0)),
        ("degree 5 on 6 cells", ([1.0, -2.0, 3.0, 0.5, -1.0, 0.25], uniform(-1.0, 2.0, 6), -1.0,
                                 2.0)),
        ("degree 8 on 32 cells", ([0.5, -1.0, 0.25, 2.0, -0.75, 1.5, -0.125, 0.0625, -1.0],
                                  uniform(-1.5, 1.0, 32), -1.5, 1.0)),
        ("zero polynomial", ([], [0.0, 1.0], 0.0, 1.0)),
        ("cell of length 0", ([2.0, 1.0, 0.0, 0.0, 1.0], [0.0, 0.25, 0.25, 1.0], 0.0, 1.0)),
        ("cells of one ulp", ([0.0, 0.0, 0.0, 0.0, 1.0], [1.0, e1, 1.0 + 2 * 2.0 ** -52], 1.0,
                              1.0 + 2 * 2.0 ** -52)),
        ("x^4 times the largest float", ([0.0, 0.0, 0.0, 0.0, MAXF], [0.0, 2.0], 0.0, 2.0)),
        ("4096 coefficients", ([0.0] * 4095 + [1.0], [0.0, 0.5], 0.0, 0.5)),
        ("4097 coefficients", ([0.0] * 4097, [0.0, 1.0], 0.0, 1.0)),
        ("NaN coefficient", ([1.0, NAN], [0.0, 1.0], 0.0, 1.0)),
        ("points out of order", ([1.0], [1.0, 0.0], 1.0, 0.0)),
        ("empty mesh", ([1.0], [], 0.0, 0.0)),
    ]


def square_mid(xs, power):
    """The panel integrator's midpoint input for x^power: computed midpoints, point intervals of
    their powers rounded outward, and Lipschitz constants power max(|x_i|, |x_{i+1}|)^(power - 1)
    rounded up."""
    ts = [(x + y) / 2 for x, y in zip(xs, xs[1:])]
    lo = [down(Fraction(t) ** power) for t in ts]
    hi = [up(Fraction(t) ** power) for t in ts]
    lip = [up(power * max(abs(Fraction(x)), abs(Fraction(y))) ** (power - 1))
           for x, y in zip(xs, xs[1:])]
    return ts, lo, hi, lip


def timing(host: Host) -> list[str]:
    """Seconds of one call of simpsonPolynomial and of integrateSimpson on 10^5 cells read from
    files, the median of three runs, process start and module load included."""
    lines = []
    n = 100_000
    xs = uniform(0.0, 1.0, n)
    with tempfile.TemporaryDirectory() as d:
        def path(name, values):
            p = Path(d) / f"{name}.bin"
            p.write_bytes(struct.pack(f"<{len(values)}Q", *map(bits, values)))
            return f"file-u64:{p}"
        cert = quartic_certificate(xs)
        commands = [
            ("simpsonPolynomial, x^4", host.command("simpsonPolynomial", [
                arr([0.0, 0.0, 0.0, 0.0, 1.0]), path("xs", xs), f64(0.0), f64(1.0)])),
            ("integrateSimpson, x^4 with the script's intervals", host.command("integrateSimpson", [
                path("xs", xs)] + [path(f"c{k}", v) for k, v in enumerate(cert)] +
                [f64(0.0), f64(1.0)])),
        ]
        for label, command in commands:
            seconds = []
            for _ in range(3):
                start = time.perf_counter()
                out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
                seconds.append(time.perf_counter() - start)
            lines.append(f"  {label}, n = {n}: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("integration")
    args = parser.parse_args()
    host = Host(args.host, [args.module, args.integration], args.jobs)
    failures = []
    rules = rule_corpus()
    rkeys = [host.add("integrateSimpson", [arr(xs), arr(vlo), arr(vhi), arr(mlo), arr(mhi),
                                           arr(d4), f64(a), f64(b)])
             for _, (xs, vlo, vhi, mlo, mhi, d4, a, b, _) in rules]
    polys = poly_corpus()
    pkeys = [host.add("simpsonPolynomial", [arr(c), arr(xs), f64(a), f64(b)])
             for _, (c, xs, a, b) in polys]
    refine = [1, 2, 4, 8, 16, 32, 64, 128]
    quart = [0.0, 0.0, 0.0, 0.0, 1.0]
    fkeys = []
    for n in refine:
        u = uniform(0.0, 1.0, n)
        cert = exp_certificate(u)
        ts, lo, hi, lip = square_mid(u, 4)
        cells_lo = [down(exp_enclose(Fraction(x))[0]) for x in u[:-1]]
        cells_hi = [up(exp_enclose(Fraction(y))[1]) for y in u[1:]]
        fkeys.append((
            host.add("simpsonPolynomial", [arr(quart), arr(u), f64(0.0), f64(1.0)]),
            host.add("integratePolynomial", [arr(quart), arr(u), f64(0.0), f64(1.0)], 1),
            host.add("integrateMidpoint", [arr(u), arr(ts), arr(lo), arr(hi), arr(lip), f64(0.0),
                                           f64(1.0)], 1),
            host.add("integrateSimpson", [arr(u)] + [arr(v) for v in cert] + [f64(0.0), f64(1.0)]),
            host.add("integratePanels", [arr(u), arr(cells_lo), arr(cells_hi), f64(0.0), f64(1.0)],
                     1),
            (u, cert)))
    results = host.run()

    for name, corpus, keys, check in (("integrateSimpson", rules, rkeys, check_rule),
                                      ("simpsonPolynomial", polys, pkeys, check_poly)):
        counts = {0: 0, 1: 0, 3: 0}
        for (label, case), key in zip(corpus, keys):
            counts[results[key][0]] = counts.get(results[key][0], 0) + 1
            check(f"{name} {label}", case, results[key], failures)
        print(f"{name}: {len(corpus)} cases, status 0 in {counts[0]}, 1 in {counts[1]}, "
              f"3 in {counts[3]}")
    print("compiling the modules: " + ", ".join(f"{s:.3f} s" for s in host.compile_seconds))

    print("widths of the enclosures on uniform meshes of [0, 1] of n cells")
    print("  x^4, integral 1/5: simpsonPolynomial; integratePolynomial; "
          "integrateMidpoint at computed midpoints")
    print("  e^x, integral e - 1: integrateSimpson with the script's certificates; "
          "integratePanels with [e^x_i, e^x_{i+1}]")
    el, eu = exp_enclose(Fraction(1))
    for n, (k1, k2, k3, k4, k5, (u, cert)) in zip(refine, fkeys):
        check_poly(f"refinement n={n}", (quart, u, 0.0, 1.0), results[k1], failures)
        check_rule(f"refinement e^x n={n}", (u, *cert, 0.0, 1.0, (el - 1, eu - 1)), results[k4],
                   failures)
        for k in (k1, k2, k3, k4, k5):
            if results[k][0] != 0:
                failures.append(f"refinement n={n}: status {results[k][0]}")
        w = [Fraction(unbits(results[k][2])) - Fraction(unbits(results[k][1]))
             for k in (k1, k2, k3, k4, k5)]
        print(f"  n = {n:4d}: x^4 {float(w[0]):.3e} {float(w[1]):.3e} {float(w[2]):.3e}; "
              f"e^x {float(w[3]):.3e} {float(w[4]):.3e}")

    if RATIOS:
        print(f"largest distance of an accepted end of integrateSimpson within the limits over the "
              f"bound D: {float(max(RATIOS)):.3g}")
    print("time of one call in the host:")
    for line in timing(host):
        print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
