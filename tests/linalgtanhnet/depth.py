# /// script
# requires-python = ">=3.12"
# ///
"""The widths of the networks' output boxes through depth.

Calls netOutward, netInflated, and netMidRad of MODULE in the Wasmtime host HOST on point inputs,
for networks of width n and depth L = 1 to DEPTH, where the network of depth L is the first L
layers of one network of DEPTH layers, for each family of weights of FAMILIES.  Each accepted box
must hold finite ordered ends that contain an enclosure of the exact network output, which the
script computes in integer arithmetic at the scale 2^-640: products and sums rounded outward, and
tanh bounded through a Taylor series of exp with its remainder and repeated squaring.  The widths
are exact rationals; the growth factors are floating-point summaries of them.  The script prints,
for each family and n, the widest output interval at selected depths; the growth of its width per
layer, 2^s for the least-squares slope s of log2 of the width against the depth over the second half
of the depths before the width first exceeds 2^-4; the depth at which the widest interval first
exceeds 1; and the statuses, and then the
ratios of the widths between the methods; beside them it prints the mean row sum of |W| and the
growth per layer of a perturbation of the input through the network's Jacobian, a binary64
estimate.  It exits with status 1 on any violation.
Families: random=g, Gaussian weights of standard deviation g / sqrt(n), Gaussian biases of
standard deviation 0.1, and an input uniform on [-1, 1]; gain=g, the same with a large g;
cancel-sparse, rows e_i - e_(i+1) and cancel-dense, rows of n/2 entries 1/sqrt(n) and n/2 entries
-1/sqrt(n) in random places, each weight times 1 + d with |d| <= 2^-20, with zero biases and the
constant input 0.25, on which the rows cancel up to the perturbations.
Options: sizes=N,N (default 4,16,64,128), depth=D (default 32), seed=S (default 1), and
families=F,F (default all six).
Usage: uv run tests/linalgtanhnet/depth.py HOST MODULE [options]"""
import math
import random
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

METHODS = ("netOutward", "netInflated", "netMidRad")
SHORT = {"netOutward": "outward", "netInflated": "inflated", "netMidRad": "midrad"}
KIND = "list:i64,array-u64,array-u64"
P = 640
ONE = 1 << P
Q = P + 64
ONEQ = 1 << Q
S = 16
EPS = 2.0 ** -20


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def word(b: str) -> float:
    return struct.unpack("<d", struct.pack("<Q", int(b)))[0]


def family(name: str, n: int, depth: int, seed: int):
    """Weights, biases, and the point input of a network of `depth` layers of width n."""
    rng = random.Random(f"{name}/{n}/{seed}")
    Ws, bs = [], []
    if name.startswith("random") or name.startswith("gain"):
        g = float(name.split("=")[1])
        for _ in range(depth):
            Ws += [rng.gauss(0.0, g / math.sqrt(n)) for _ in range(n * n)]
            bs += [rng.gauss(0.0, 0.1) for _ in range(n)]
        x = [rng.uniform(-1.0, 1.0) for _ in range(n)]
    elif name == "cancel-sparse":
        for _ in range(depth):
            for i in range(n):
                Ws += [(1.0 if j == i else -1.0 if j == (i + 1) % n else 0.0) * (1.0 + EPS * rng.uniform(-1, 1))
                       for j in range(n)]
            bs += [0.0] * n
        x = [0.25] * n
    elif name == "cancel-dense":
        for _ in range(depth):
            for i in range(n):
                s = [1.0] * (n // 2) + [-1.0] * (n // 2)
                rng.shuffle(s)
                Ws += [v / math.sqrt(n) * (1.0 + EPS * rng.uniform(-1, 1)) for v in s]
            bs += [0.0] * n
        x = [0.25] * n
    else:
        raise SystemExit(f"unknown family {name}")
    return Ws, bs, x


def exp_small(R: int) -> tuple[int, int]:
    """Bounds at the scale 2^-Q of e^r for 0 <= r = R 2^-Q <= 2^-9: the terms r^j / j! rounded
    down and up, until the upper term is at most 2^-Q, which bounds the remaining terms' sum."""
    lo = hi = tl = th = ONEQ
    j = 1
    while th > 1:
        tl = tl * R // (j << Q)
        th = -(-th * R // (j << Q))
        lo += tl
        hi += th
        j += 1
    return lo, hi + 1


def tanh_bounds(k: int) -> tuple[int, int]:
    """Bounds at the scale 2^-P of tanh(k 2^-P)."""
    if k < 0:
        lo, hi = tanh_bounds(-k)
        return -hi, -lo
    if k >= 64 * ONE:
        return ONE - (ONE >> 183), ONE
    el, eh = exp_small((2 * k) << (Q - P - S))
    for _ in range(S):
        el = el * el >> Q
        eh = -(-eh * eh >> Q)
    return ONE - -(-2 * ONE * ONEQ // (el + ONEQ)), ONE - 2 * ONE * ONEQ // (eh + ONEQ)


def reference(Ws, bs, x, n: int, depth: int):
    """Enclosures at the scale 2^-P of the exact outputs of the networks of depth 1 to `depth`."""
    ratios = [Fraction(w).as_integer_ratio() for w in Ws]
    lo = [Fraction(v).numerator * ONE // Fraction(v).denominator for v in x]
    hi = [-(-Fraction(v).numerator * ONE // Fraction(v).denominator) for v in x]
    out = []
    for l in range(depth):
        nlo, nhi = [], []
        for i in range(n):
            a = b = 0
            base = l * n * n + i * n
            for j in range(n):
                p, d = ratios[base + j]
                if p >= 0:
                    a += p * lo[j] // d
                    b += -(-p * hi[j] // d)
                else:
                    a += p * hi[j] // d
                    b += -(-p * lo[j] // d)
            c = Fraction(bs[l * n + i])
            a += c.numerator * ONE // c.denominator
            b += -(-c.numerator * ONE // c.denominator)
            nlo.append(tanh_bounds(a)[0])
            nhi.append(tanh_bounds(b)[1])
        lo, hi = nlo, nhi
        out.append((lo, hi))
    return out


def unsaturated(ws: list[Fraction | None]) -> int:
    """The last depth before the width first exceeds 2^-4 or the method rejects."""
    return next((k for k, w in enumerate(ws) if w is None or w > Fraction(1, 16)), len(ws))


def span(last: int) -> range:
    """The depths of the fit: the second half of the depths 1 to `last`."""
    return range(max(1, (last + 1) // 2), last + 1)


def growth(ws: list[Fraction | None]) -> tuple[str, str]:
    """2^s for the least-squares slope s of log2 of the width against the depth over `span` of
    `unsaturated`, and the first depth whose width exceeds 1."""
    d1 = next((k + 1 for k, w in enumerate(ws) if w is not None and w > 1), None)
    ds = [d for d in span(unsaturated(ws)) if ws[d - 1] is not None and ws[d - 1] > 0]
    if len(ds) < 3:
        return "-", "-" if d1 is None else str(d1)
    ys = [math.log2(ws[d - 1]) for d in ds]
    md, my = sum(ds) / len(ds), sum(ys) / len(ys)
    slope = sum((d - md) * (y - my) for d, y in zip(ds, ys)) / sum((d - md) ** 2 for d in ds)
    return f"{2 ** slope:.3g}", "-" if d1 is None else str(d1)


def perturbation(Ws, bs, x, n: int, depth: int, seed: int) -> list[float]:
    """The growth factor in layer l of a perturbation of the input through the network's Jacobian,
    in binary64 arithmetic from a random direction: |D_l W_l v| / |v| with D_l the derivative of
    tanh at layer l's preactivation."""
    rng = random.Random(seed)
    v = [rng.gauss(0.0, 1.0) for _ in range(n)]
    h = list(x)
    out = []
    for l in range(depth):
        rows = [Ws[l * n * n + i * n: l * n * n + (i + 1) * n] for i in range(n)]
        a = [sum(w * y for w, y in zip(r, h)) + bs[l * n + i] for i, r in enumerate(rows)]
        u = [(1.0 - math.tanh(ai) ** 2) * sum(w * y for w, y in zip(r, v)) for ai, r in zip(a, rows)]
        nv, nu = math.hypot(*v), math.hypot(*u)
        out.append(nu / nv)
        v = [y / nu for y in u]
        h = [math.tanh(ai) for ai in a]
    return out


def main():
    host, module = sys.argv[1:3]
    opts = dict(a.split("=", 1) for a in sys.argv[3:])
    sizes = [int(v) for v in opts.get("sizes", "4,16,64,128").split(",")]
    depth = int(opts.get("depth", "32"))
    seed = int(opts.get("seed", "1"))
    families = opts.get("families", "random=0.5,random=1,random=2,gain=8,cancel-sparse,cancel-dense").split(",")
    shown = [L for L in (1, 2, 4, 8, 16, 24, 32, 48, 64) if L <= depth]
    violations = 0
    calls = 0
    statuses = {}
    pairs = {}
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        cw = str(work / "net.cwasm")
        subprocess.run([host, "compile", module, cw], check=True)

        def file(name, xs):
            p = work / f"{name}.bin"
            p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
            return f"file-u64:{p}"

        for fam in families:
            for n in sizes:
                Ws, bs, x = family(fam, n, depth, seed)
                ref = reference(Ws, bs, x, n, depth)
                rowsum = sum(abs(w) for w in Ws) / (depth * n)
                pert = perturbation(Ws, bs, x, n, depth, seed)
                widths = {m: [] for m in METHODS}
                fx = file("x", x)
                for L in range(1, depth + 1):
                    fw = file("W", Ws[: L * n * n])
                    fb = file("b", bs[: L * n])
                    rlo, rhi = ref[L - 1]
                    for m in METHODS:
                        r = subprocess.run([host, "call", cw, m, KIND, fw, fb, fx, fx, f"i64:{n}", f"i64:{L}"],
                                           check=True, capture_output=True, text=True).stdout.split("\n")
                        calls += 1
                        st = int(r[0])
                        statuses[(fam, n, m, st)] = statuses.get((fam, n, m, st), 0) + 1
                        if st != 0:
                            if st != 1 or r[1] != "[]" or r[2] != "[]":
                                violations += 1
                                print(f"violation: {fam} n={n} L={L} {m}: status {st}")
                            widths[m].append(None)
                            continue
                        lo = [word(v) for v in r[1].strip("[]").split(",")]
                        hi = [word(v) for v in r[2].strip("[]").split(",")]
                        ok = len(lo) == n and len(hi) == n and all(map(math.isfinite, lo + hi))
                        lo, hi = ([Fraction(v) for v in lo], [Fraction(v) for v in hi]) if ok else ([], [])
                        if not ok or not all(a <= b and a * ONE <= rlo[i] and rhi[i] <= b * ONE
                                             for i, (a, b) in enumerate(zip(lo, hi))):
                            violations += 1
                            print(f"violation: {fam} n={n} L={L} {m}: the box does not contain "
                                  "the exact output")
                            widths[m].append(None)
                            continue
                        widths[m].append(max(b - a for a, b in zip(lo, hi)))
                    ws = [widths[m][-1] for m in METHODS]
                    if all(w is not None and 0 < w <= Fraction(1, 16) for w in ws):
                        pairs.setdefault((fam, n), []).append((L, ws))
                refw = max(Fraction(h - l, ONE) for l, h in zip(*ref[-1]))
                ds = span(unsaturated(widths["netOutward"]))
                pg = math.exp(sum(math.log(pert[d - 1]) for d in ds) / len(ds)) if ds else math.nan
                print(f"{fam}, n = {n}: mean row sum of |W| {rowsum:.3g}, perturbation growth {pg:.3g} per layer "
                      f"over depths {ds[0]} to {ds[-1]}, reference width at depth {depth} below "
                      f"2^{math.ceil(math.log2(refw)) if refw > 0 else '-inf'}")
                print("  method    " + "".join(f"{'L=' + str(L):>10s}" for L in shown) +
                      "    growth  depth>1")
                for m in METHODS:
                    ws = widths[m]
                    g, d1 = growth(ws)
                    cells = "".join(f"{'rej' if ws[L - 1] is None else f'{float(ws[L - 1]):.2e}':>10s}" for L in shown)
                    print(f"  {SHORT[m]:9s} {cells}  {g:>8s}  {d1:>7s}")
        print(f"Accepted calls of {depth} depths, outward/inflated/midrad:")
        for fam in families:
            print("  " + fam + ": " + "; ".join(
                f"n = {n} " + "/".join(str(statuses.get((fam, n, m, 0), 0)) for m in METHODS) for n in sizes))
        print("Ratios of widths to outward rounding at the depths where all three widths lie in (0, 2^-4]:")
        for fam in families:
            for n in sizes:
                ps = pairs.get((fam, n), [])
                if not ps:
                    continue
                ri = [w[1] / w[0] for _, w in ps]
                rm = [w[2] / w[0] for _, w in ps]
                narrow = [min(range(3), key=lambda k: w[k]) for _, w in ps]
                print(f"  {fam}, n = {n}: inflated/outward {float(min(ri)):.3g} to {float(max(ri)):.3g}, "
                      f"midrad/outward {float(min(rm)):.3g} to {float(max(rm)):.3g}; narrowest "
                      + ", ".join(f"{SHORT[METHODS[k]]} {narrow.count(k)}" for k in range(3)) +
                      f" of {len(ps)} depths")
    print(f"{calls} calls, {violations} violations")
    sys.exit(1 if violations else 0)


main()
