# /// script
# requires-python = ">=3.12"
# ///
"""The spectral sum of build/verified/spectral.wasm against exact enclosures of its specification.

Calls the export spectralJet in the Wasmtime host on a corpus of inputs: a period L, a cell [a, b],
multipliers R_k = rre_k + i rim_k, and coefficient boxes [zrl_k, zrh_k] + i [zil_k, zih_k] for the
modes k = -K..K.  For every accepted interval of the result, at sample points x of the cell and for
sample coefficients zeta_k in the boxes, the check computes with Python's integers and fractions an
enclosure of the real or imaginary part of S_m(x) = sum_k R_k zeta_k (2 pi i k / L)^m e^(2 pi i k x / L),
m = 0, 1, 2: pi lies between partial sums of Machin's formula, and cos and sin of 2 pi r for the
exact rational turn r = k x / L mod 1 lie between partial sums of Taylor's series after reduction to
an angle in [0, pi/4].  It fails when an accepted interval does not contain that enclosure, when the
statuses break the rules of SpectralJetSpec (status 3 in every interval exactly for invalid input,
0 or 1 otherwise), or when an input of moderate magnitude is rejected.  It prints the widths of the
value and second-derivative intervals for cos(2 pi x) as the cell shrinks, the widths as the number
of modes grows, and the time per call.  With --fault, it corrupts the host's output in one of three
ways and fails unless it detects the corruption.
Usage: uv run tests/spectral/check.py HOST SPECTRAL [--fault narrow|status|sign]."""
import math
import random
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


def pi_bounds() -> tuple[Q, Q]:
    a = arctan_bounds(Q(1, 5), 60)
    b = arctan_bounds(Q(1, 239), 25)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


PI = pi_bounds()
assert PI[1] - PI[0] < Q(1, 2**120)


def down(x: Q) -> Q:
    return Q((x.numerator << 160) // x.denominator, 2**160)


def up(x: Q) -> Q:
    return Q(-((-x.numerator << 160) // x.denominator), 2**160)


def sin_bounds(x: Q) -> tuple[Q, Q]:
    return alternating(x, lambda k: x * x / ((2 * k + 2) * (2 * k + 3)), 20)


def cos_bounds(x: Q) -> tuple[Q, Q]:
    return alternating(Q(1), lambda k: x * x / ((2 * k + 1) * (2 * k + 2)), 20)


def octant(c: Q):
    """Bounds of cos(c pi) and sin(c pi) for 0 <= c <= 1/4."""
    lo, hi = down(c * PI[0]), up(c * PI[1])
    return (cos_bounds(hi)[0], cos_bounds(lo)[1]), (sin_bounds(lo)[0], sin_bounds(hi)[1])


def turn(r: Q):
    """Bounds of cos(2 pi r) and sin(2 pi r) for a rational r."""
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


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def ineg(a):
    return (-a[1], -a[0])


def imul(a, b):
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(p), max(p))


def scale(s: Q, a):
    return (s * a[0], s * a[1]) if s >= 0 else (s * a[1], s * a[0])


def reference(L: Q, R: list[tuple[Q, Q]], zeta: list[tuple[Q, Q]], x: Q):
    """Enclosures of Re S_0, Re S_1, Re S_2, Im S_0, Im S_1, Im S_2 at x."""
    K = len(R) // 2
    out = [(Q(0), Q(0))] * 6
    for j, ((rr, ri), (zr, zi)) in enumerate(zip(R, zeta)):
        k = j - K
        cr, ci = rr * zr - ri * zi, rr * zi + ri * zr
        (C, S) = turn(k * x / L)
        u = iadd(scale(cr, C), ineg(scale(ci, S)))
        v = iadd(scale(cr, S), scale(ci, C))
        w = scale(Q(2 * k) / L, PI)
        w2 = imul(w, w)
        w2 = (max(Q(0), w2[0]), w2[1])
        terms = [u, ineg(imul(w, v)), ineg(imul(w2, u)), v, imul(w, u), ineg(imul(w2, v))]
        out = [iadd(o, t) for o, t in zip(out, terms)]
    return out


def finite(x: float) -> bool:
    return math.isfinite(x)


def valid(inp) -> bool:
    L, a, b, rre, rim, zrl, zrh, zil, zih = inp
    n = len(rre)
    return (finite(L) and L > 0 and finite(a) and finite(b) and a <= b and n % 2 == 1 and
            all(len(xs) == n for xs in (rim, zrl, zrh, zil, zih)) and
            all(finite(rre[j]) and finite(rim[j]) and finite(zrl[j]) and finite(zrh[j]) and
                zrl[j] <= zrh[j] and finite(zil[j]) and finite(zih[j]) and zil[j] <= zih[j]
                for j in range(n)))


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


KIND = "list:" + ",".join(["i64,f64,f64"] * 6)


class Host:
    def __init__(self, host: str, module: str, fault: str | None):
        self.host, self.fault = host, fault
        self.module = str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)

    def args(self, inp) -> list[str]:
        L, a, b, *arrays = inp
        return [f"f64:{bits(L)}", f"f64:{bits(a)}", f"f64:{bits(b)}"] + [arr(xs) for xs in arrays]

    def call(self, inp) -> list[tuple[int, float, float]]:
        out = subprocess.run([self.host, "call", self.module, "spectralJet", KIND] + self.args(inp),
                             capture_output=True, text=True, check=True).stdout.split()
        w = [int(t) for t in out]
        r = [(w[3 * i], unbits(w[3 * i + 1]), unbits(w[3 * i + 2])) for i in range(6)]
        return corrupt(self.fault, r)

    def bench(self, inp, seconds: int) -> float:
        out = subprocess.run([self.host, "bench", self.module, str(seconds), "100000", "spectralJet",
                              KIND] + self.args(inp), capture_output=True, text=True,
                             check=True).stdout
        line = next(x for x in out.splitlines() if x.startswith("bench "))
        count, total = map(int, line.split()[1:])
        return total / count / 1000


def corrupt(fault, r):
    if fault == "narrow" and r[0][0] == 0:
        lo, hi = r[0][1], r[0][2]
        r[0] = (0, lo + (hi - lo) / 4, hi)
    elif fault == "status" and r[0][0] == 3:
        r[0] = (0, r[0][1], r[0][2])
    elif fault == "sign" and r[1][0] == 0:
        r[1] = (0, -r[1][2], -r[1][1])
    return r


def dyadic(rng: random.Random, scale_: int) -> float:
    return rng.randrange(-2**20, 2**20) * 2.0 ** (scale_ - 20)


def counterexample(perturbed: bool):
    """The example of the introduction (Hsiang, George, and Anandkumar, arXiv:2611.09038v1,
    Section 1): multipliers R_0 = 1 and R_(+-1) = 1/2 among the modes |k| <= 8, the input
    a(x) = sin(2 pi x) with coefficients -+i/2 at k = +-1, and, when perturbed, the perturbation
    (eps/2)(1 - cos(2 pi N x)) with eps = 0.2 and N = 8, which vanishes at the grid nodes j/8 and
    adds the coefficients eps/2 at k = 0 and -eps/4 at k = +-8."""
    n = 17
    rre = [0.0] * n
    rre[8], rre[7], rre[9] = 1.0, 0.5, 0.5
    zrl, zrh, zil, zih = [0.0] * n, [0.0] * n, [0.0] * n, [0.0] * n
    zil[7] = zih[7] = 0.5
    zil[9] = zih[9] = -0.5
    if perturbed:
        zrl[8], zrh[8] = math.nextafter(0.1, 0.0), 0.1
        for j in (0, 16):
            zrl[j], zrh[j] = -0.05, math.nextafter(-0.05, 0.0)
    return (1.0, 0.0, 1.0 / 64, rre, [0.0] * n, zrl, zrh, zil, zih)


def corpus(rng: random.Random):
    one, zero3, cos_c = [1.0, 1.0, 1.0], [0.0, 0.0, 0.0], [0.5, 0.0, 0.5]
    out = [
        ("counterexample, a = sin(2 pi x)", counterexample(False)),
        ("counterexample, a + r", counterexample(True)),
        ("cos(2 pi x) on [0, 1/8]", (1.0, 0.0, 0.125, one, zero3, cos_c, cos_c, zero3, zero3)),
        ("cos(2 pi x) across 0", (1.0, -0.25, 0.25, one, zero3, cos_c, cos_c, zero3, zero3)),
        ("zero-width cell", (1.0, 0.3, 0.3, one, zero3, cos_c, cos_c, zero3, zero3)),
        ("constant, K = 0", (2.0, 0.0, 1.0, [2.0], [0.0], [1.5], [1.5], [0.0], [0.0])),
        ("signed zeros and subnormals",
         (1.0, -0.0, 0.0, [-0.0, 1.0, 5e-324], [0.0, -0.0, 0.0], [5e-324, -0.0, 0.0],
          [1e-323, 0.0, 5e-324], [-0.0, 0.0, -5e-324], [0.0, 0.0, 0.0])),
        ("period 2 pi", (6.283185307179586, 1.0, 1.5, [0.5, 1.0, 2.0, 1.0, 0.5],
                         [0.0, -1.0, 0.0, 1.0, 0.0], [0.1, 0.2, 0.3, 0.2, 0.1],
                         [0.11, 0.21, 0.31, 0.21, 0.11], [0.0, -0.3, 0.0, 0.3, 0.0],
                         [0.01, -0.29, 0.0, 0.31, 0.01])),
    ]
    for t in range(60):
        K = rng.choice([0, 1, 1, 2, 3, 4, 8])
        n = 2 * K + 1
        L = rng.choice([1.0, 2.0, 0.75, 3.5, 6.0])
        a = dyadic(rng, 2)
        b = a + abs(dyadic(rng, -2))
        rre = [dyadic(rng, 1) for _ in range(n)]
        rim = [dyadic(rng, 1) if rng.random() < 0.5 else 0.0 for _ in range(n)]
        zrl = [dyadic(rng, 0) for _ in range(n)]
        zrh = [x + abs(dyadic(rng, -8)) for x in zrl]
        zil = [dyadic(rng, 0) for _ in range(n)]
        zih = [x + abs(dyadic(rng, -8)) for x in zil]
        out.append((f"random {t}, K = {K}", (L, a, b, rre, rim, zrl, zrh, zil, zih)))
    return out


INVALID = [
    ("L = 0", (0.0, 0.0, 0.125, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("L < 0", (-1.0, 0.0, 0.125, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("L NaN", (math.nan, 0.0, 0.125, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("L infinite", (math.inf, 0.0, 0.125, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("reversed cell", (1.0, 0.5, 0.125, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("infinite cell end", (1.0, 0.0, math.inf, [1.0], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("even length", (1.0, 0.0, 0.125, [1.0, 1.0], [0.0, 0.0], [1.0, 1.0], [1.0, 1.0],
                     [0.0, 0.0], [0.0, 0.0])),
    ("no modes", (1.0, 0.0, 0.125, [], [], [], [], [], [])),
    ("unequal lengths", (1.0, 0.0, 0.125, [1.0, 1.0, 1.0], [0.0], [1.0] * 3, [1.0] * 3,
                         [0.0] * 3, [0.0] * 3)),
    ("NaN multiplier", (1.0, 0.0, 0.125, [math.nan], [0.0], [1.0], [1.0], [0.0], [0.0])),
    ("infinite coefficient end", (1.0, 0.0, 0.125, [1.0], [0.0], [-math.inf], [1.0], [0.0],
                                  [0.0])),
    ("reversed coefficient box", (1.0, 0.0, 0.125, [1.0], [0.0], [1.0], [0.5], [0.0], [0.0])),
]

OVERFLOW = [
    ("huge coefficients", (1.0, 0.0, 1.0, [1.0, 1.0, 1.0], [0.0] * 3, [1e300, 0.0, 1e300],
                           [1e300, 0.0, 1e300], [0.0] * 3, [0.0] * 3)),
    ("tiny period", (1e-300, 0.0, 1.0, [1.0, 1.0, 1.0], [0.0] * 3, [0.5, 0.0, 0.5],
                     [0.5, 0.0, 0.5], [0.0] * 3, [0.0] * 3)),
]


def samples(rng: random.Random, inp):
    """Sample points of the cell and sample coefficients in the boxes."""
    L, a, b, rre, rim, zrl, zrh, zil, zih = inp
    A, B = Q(a), Q(b)
    xs = sorted({A, B, (A + B) / 2} | {A + (B - A) * Q(rng.randrange(1, 64), 64) for _ in range(3)})
    zetas = [[(Q(zrl[j]), Q(zil[j])) for j in range(len(rre))],
             [(Q(zrh[j]), Q(zih[j])) for j in range(len(rre))],
             [((Q(zrl[j]) + Q(zrh[j])) / 2, (Q(zil[j]) + Q(zih[j])) / 2) for j in range(len(rre))]]
    zetas.append([(Q(zrl[j]) + (Q(zrh[j]) - Q(zrl[j])) * Q(rng.randrange(0, 17), 16),
                   Q(zil[j]) + (Q(zih[j]) - Q(zil[j])) * Q(rng.randrange(0, 17), 16))
                  for j in range(len(rre))])
    return xs, zetas


def main() -> None:
    args = sys.argv[1:]
    fault = None
    if "--fault" in args:
        i = args.index("--fault")
        fault = args[i + 1]
        args = args[:i] + args[i + 2:]
    host = Host(args[0], args[1], fault)
    rng = random.Random(20261205)
    failures: list[str] = []
    checks = undecided = 0
    overflow = {label for label, _ in OVERFLOW}
    for label, inp in corpus(rng) + INVALID + OVERFLOW:
        r = host.call(inp)
        statuses = [s for s, _, _ in r]
        if not valid(inp):
            if statuses != [3] * 6:
                failures.append(f"{label}: invalid input without status 3 in every interval")
            continue
        if any(s not in (0, 1) for s in statuses):
            failures.append(f"{label}: status other than 0 or 1 for valid input")
            continue
        if label not in overflow and statuses != [0] * 6:
            failures.append(f"{label}: moderate input rejected, statuses {statuses}")
        L = Q(inp[0])
        R = [(Q(p), Q(q)) for p, q in zip(inp[3], inp[4])]
        xs, zetas = samples(rng, inp)
        for zeta in zetas:
            for x in xs:
                ref = reference(L, R, zeta, x)
                for (s, lo, hi), (rl, rh) in zip(r, ref):
                    if s != 0:
                        continue
                    checks += 1
                    if not (finite(lo) and finite(hi)):
                        failures.append(f"{label}: accepted interval with a nonfinite end")
                    elif Q(lo) <= rl and rh <= Q(hi):
                        pass
                    elif Q(hi) < rl or rh < Q(lo):
                        failures.append(f"{label}: interval [{lo}, {hi}] misses the exact value "
                                        f"in [{float(rl)}, {float(rh)}] at x = {float(x)}")
                    else:
                        undecided += 1
    n_inputs = len(corpus(random.Random(20261205)))
    print(f"{checks} containments of exact enclosures at sample points and coefficients of "
          f"{n_inputs} accepted inputs, {undecided} undecided; {len(INVALID)} invalid inputs and "
          f"{len(OVERFLOW)} overflowing inputs checked for their statuses")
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
    base, pert = host.call(counterexample(False)), host.call(counterexample(True))
    print("the counterexample on the cell [0, 1/64] at the grid node 0, where the inputs agree: "
          f"value of G(a) in [{base[0][1]:.4f}, {base[0][2]:.4f}], exact [0, "
          f"{0.5 * math.sin(2 * math.pi / 64):.4f}]; value of G(a + r) in "
          f"[{pert[0][1]:.4f}, {pert[0][2]:.4f}], exact [0.1, "
          f"{0.1 + 0.5 * math.sin(2 * math.pi / 64):.4f}]")
    if not base[0][2] < pert[0][1]:
        print("FAIL: the cell enclosures of the counterexample overlap")
        sys.exit(1)
    print("cos(2 pi x) on [0, h]: widths of the value and second-derivative intervals, against the "
          "exact ranges")
    print("h          value width   exact range   d2 width     exact d2 range")
    for e in (3, 6, 9, 12):
        h = 2.0 ** -e
        r = host.call((1.0, 0.0, h, [1.0, 1.0, 1.0], [0.0] * 3, [0.5, 0.0, 0.5], [0.5, 0.0, 0.5],
                       [0.0] * 3, [0.0] * 3))
        exact = 1 - math.cos(2 * math.pi * h)
        print(f"2^-{e:<7} {r[0][2] - r[0][1]:<13.3e} {exact:<13.3e} {r[2][2] - r[2][1]:<12.3e} "
              f"{4 * math.pi ** 2 * exact:.3e}")
    print("K modes with coefficients 2^-|k| on [0, 1/64]: widths of the real jet's intervals")
    print("K     value width   d1 width      d2 width")
    for K in (1, 2, 4, 8, 16, 32):
        n = 2 * K + 1
        z = [2.0 ** -abs(j - K) for j in range(n)]
        r = host.call((1.0, 0.0, 1.0 / 64, [1.0] * n, [0.0] * n, z, z, [0.0] * n, [0.0] * n))
        print(f"{K:<5} {r[0][2] - r[0][1]:<13.3e} {r[1][2] - r[1][1]:<13.3e} "
              f"{r[2][2] - r[2][1]:.3e}")
    print("K     time per call (us)")
    for K in (1, 4, 16, 64, 256):
        n = 2 * K + 1
        inp = (1.0, 0.0, 1.0 / 64, [1.0] * n, [0.0] * n, [0.25] * n, [0.25] * n, [0.0] * n,
               [0.0] * n)
        print(f"{K:<5} {host.bench(inp, 1):.2f}")


main()
