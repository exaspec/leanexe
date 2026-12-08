# /// script
# requires-python = ">=3.12"
# ///
"""The interval matrix product by error inflation of liblinalginflatedmatmul against exact rational
arithmetic and against the other products of the library.

Calls the export intervalMatMul of MATMUL in the Wasmtime host on a deterministic corpus of
products of a point matrix A (m x k) with a box of matrices [L, U] (k x p), all stored by rows and
passed as files, and compares each result with the exact values that Python's fractions compute
from the binary64 inputs: the validity of the input, the exact ends (M+ L + M- U)_ij and
(M+ U + M- L)_ij of each entry, and S_ij = sum_t |A_it| max(|L_tj|, |U_tj|).  It requires every
clause of intervalMatMul_master: status 0, 1, or 3; status 3 exactly for invalid input; empty
arrays unless the status is 0; for status 0, four arrays of m p finite words, ends that bracket the
exact ends and lie within 2 g S (1 + 2^-18) + S 2^-50 + (k + 1) 2^-1071 of them with g = k / (2^53 - k),
S <= mag <= S + k (S 2^-49 + 2^-1071), g S + k 2^-1074 <= err <= (g mag + k 2^-1074)(1 + 2^-49) +
mag 2^-1072 + 2^-1071, and ends within 2 err + (|exact end| + 2 err) 2^-51 + 2^-1074 of the exact ends;
the sums of the selected products rounded to nearest left to right within err of the exact ends,
g mag + k 2^-1074 <= err, and for k >= 1 the lower end the word after the lower sum minus err
rounded to nearest, toward minus infinity, and the upper end the word after the upper sum plus err,
toward plus infinity; status 1 only for valid input with an entry of
S > 2^1021 (1 - 2^-20); acceptance when every entry is at most that; status 1 for valid input with
an entry of S > 2^1021; and the value 0 in every word for k = 0.

It compares the product with intervalAffineBatch of AFFINE (the columns of the box as a batch, with
a zero bias), with intervalAffineInflated of INFLATED (one call per column, with a zero bias), and
with matMul of LINALG64 (the binary64 product of A and L rounded to nearest, without
certification): the widths of the entries accepted by all, the statuses, the times of a call on a
sweep of square sizes, process start and module load included, and the allocation bounds of the
master theorems.
Usage: uv run tests/linalginflatedmatmul/check.py [--jobs N] HOST MATMUL AFFINE INFLATED LINALG64.
It runs N calls at a time with --jobs N and four without.  Fails on any violated clause of
intervalMatMul_master."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

MAXF = struct.unpack("<d", struct.pack("<Q", 0x7FEFFFFFFFFFFFFF))[0]
NAN = math.nan
INF = math.inf
ACCEPT = Fraction(2**1021) * (1 - Fraction(1, 2**20))
REJECT = Fraction(2**1021)
RESULT = {"intervalMatMul": "list:i64,array-u64,array-u64,array-u64,array-u64",
          "intervalAffineBatch": "list:i64,array-u64,array-u64",
          "intervalAffineInflated": "list:i64,array-u64,array-u64",
          "matMul": "array-u64"}


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls with file arguments, run `jobs` at a time on modules that the host compiles once."""

    def __init__(self, host: str, work: Path, jobs: int):
        self.host, self.work, self.jobs = host, work, jobs
        self.compile_seconds: dict[str, float] = {}
        self.calls: list[list[str]] = []
        self.files = 0

    def load(self, module: str) -> str:
        out = str(Path(module).with_suffix(".cwasm"))
        start = time.perf_counter()
        subprocess.run([self.host, "compile", module, out], check=True)
        self.compile_seconds[Path(module).name] = time.perf_counter() - start
        return out

    def file(self, xs) -> str:
        self.files += 1
        p = self.work / f"a{self.files}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, module, export, arrays, *dims, mode="call"):
        return ([self.host, mode, module, export, RESULT[export]] +
                [self.file(xs) for xs in arrays] + [f"i64:{d}" for d in dims])

    def add(self, module, export, arrays, *dims) -> int:
        self.calls.append(self.command(module, export, arrays, *dims))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def split(words: list[int], parts: int):
    """The status and the arrays of the host's output, whose arrays hold equally many words."""
    status, rest = words[0], words[1:]
    k = len(rest) // parts
    return status, [[unbits(w) for w in rest[q * k:(q + 1) * k]] for q in range(parts)]


def exact(A, lo, hi, m, k, p):
    """Validity, and for valid input each entry's exact ends and S, row by row."""
    valid = (m < 2**32 and k < 2**32 and p < 2**32 and len(A) == m * k and len(lo) == k * p and
             len(hi) == k * p and all(math.isfinite(x) for x in A) and
             all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(lo, hi)))
    if not valid:
        return False, None
    fa = [Fraction(x) for x in A]
    fl, fu = [Fraction(x) for x in lo], [Fraction(x) for x in hi]
    out = []
    for i in range(m):
        for j in range(p):
            low = high = mag = Fraction(0)
            for t in range(k):
                w = fa[i * k + t]
                a, c = fl[t * p + j], fu[t * p + j]
                if w >= 0:
                    low += w * a
                    high += w * c
                else:
                    low += w * c
                    high += w * a
                mag += abs(w) * max(abs(a), abs(c))
            out.append((low, high, mag))
    return True, out


def sums(A, lo, hi, k, p, i, j):
    """rowColSum of the specification: the selected products, rounded to nearest in binary64, added
    left to right over t from 0."""
    sl = sh = 0.0
    for t in range(k):
        w = A[i * k + t]
        a, c = lo[t * p + j], hi[t * p + j]
        sl += w * (a if w >= 0 else c)
        sh += w * (c if w >= 0 else a)
    return sl, sh


def gamma(k: int) -> Fraction:
    return Fraction(k, 2**53 - k)


def rnd(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    mant = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(mant, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def product(rng, m, k, p, aexp=(-8, 8), zexp=(-8, 8), width="narrow", sparse=0.0):
    A = [0.0 if rng.random() < sparse else rnd(rng, *aexp) for _ in range(m * k)]
    c = [0.0 if rng.random() < sparse else rnd(rng, *zexp) for _ in range(k * p)]
    if width == "point":
        r = [0.0] * (k * p)
    elif width == "wide":
        r = [abs(x) * rng.uniform(0.1, 3.0) + 2.0 ** zexp[0] for x in c]
    else:
        r = [abs(rnd(rng, -40, 0)) * abs(x) for x in c]
    return A, [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)], m, k, p


def corpus(rng: random.Random):
    """A sweep of square sizes, rectangular shapes, mixed signs, sparse matrices, cancellation,
    extreme dynamic range, wide and point boxes, thresholds, and invalid shapes."""
    cases = []
    for n in (1, 2, 4, 8, 16, 32):
        cases.append((f"square {n}", *product(rng, n, n, n)))
    for m, k, p in ((1, 64, 1), (64, 1, 64), (3, 50, 7), (40, 5, 20)):
        cases.append((f"{m} x {k} x {p}", *product(rng, m, k, p)))
    for s in (0.5, 0.9):
        cases.append((f"sparse {s}", *product(rng, 24, 24, 24, sparse=s)))
    cases.append(("point box", *product(rng, 24, 24, 24, width="point")))
    cases.append(("wide box", *product(rng, 24, 24, 24, width="wide")))
    for k in (9, 33):
        A, rows = [], 8
        for i in range(rows):
            big = [rnd(rng, 40, 60) for _ in range((k - 1) // 2)]
            row = big + [-x for x in big] + [1.0]
            rng.shuffle(row)
            A += row
        Z = [1.0 if rng.random() < 0.9 else rnd(rng, -5, 5) for _ in range(k * 4)]
        cases.append((f"cancellation k={k}", A, Z, Z, rows, k, 4))
    cases.append(("dynamic range", *product(rng, 16, 16, 16, aexp=(-500, 500), zexp=(-500, 400))))
    cases.append(("subnormal products", *product(rng, 8, 8, 8, aexp=(-1074, -1000), zexp=(-30, 0))))
    cases.append(("half-unit ties", [1.0] * 512, [1.0] + [2.0**-53] * 511,
                  [1.0] + [2.0**-53] * 511, 1, 512, 1))
    acc = float(ACCEPT)
    cases += [
        ("entry at the acceptance threshold", [acc], [-1.0], [1.0], 1, 1, 1),
        ("entry at 2^1021", [2.0**1021, 1.0], [1.0], [1.0], 2, 1, 1),
        ("near the overflow", *product(rng, 3, 3, 3, aexp=(505, 511), zexp=(505, 511))),
        ("no rows", [], [1.0, 2.0], [1.0, 2.0], 0, 1, 2),
        ("no inner terms", [], [], [], 3, 0, 2),
        ("no columns", [1.0, 2.0], [], [], 1, 2, 0),
        ("NaN entry of A", [NAN], [1.0], [1.0], 1, 1, 1),
        ("infinite end", [1.0], [-INF], [1.0], 1, 1, 1),
        ("reversed ends", [1.0], [2.0], [1.0], 1, 1, 1),
        ("A too long", [1.0, 2.0, 3.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
        ("lo too short", [1.0, 2.0], [1.0], [1.0, 2.0], 1, 2, 1),
        ("wrapping dimensions", [], [], [], 2**63, 0, 2),
        ("dimension 2^32", [], [], [], 2**32, 0, 0),
    ]
    return cases


def check(label, words, A, lo, hi, m, k, p, failures, stats):
    status, (rlo, rhi, rmag, rerr) = split(words, 4)
    valid, ents = exact(A, lo, hi, m, k, p)
    if status not in (0, 1, 3):
        failures.append(f"{label}: status {status}")
        return None
    stats["status"][status] += 1
    if (status == 3) != (not valid):
        failures.append(f"{label}: status {status} for {'valid' if valid else 'invalid'} input")
    if status != 0 and (rlo or rhi or rmag or rerr):
        failures.append(f"{label}: arrays with status {status}")
    if valid:
        over = [e for e in ents if e[2] > ACCEPT]
        if status == 1 and not over:
            failures.append(f"{label}: status 1 with every entry at most 2^1021 (1 - 2^-20)")
        if not over and status != 0:
            failures.append(f"{label}: status {status} with every entry at most the threshold")
        if any(e[2] > REJECT for e in ents) and status != 1:
            failures.append(f"{label}: status {status} with an entry of S > 2^1021")
    if status != 0:
        return None
    if not all(len(a) == m * p for a in (rlo, rhi, rmag, rerr)):
        failures.append(f"{label}: arrays of {[len(a) for a in (rlo, rhi, rmag, rerr)]} for {m * p}")
        return None
    g = gamma(k)
    worst = stats.setdefault("worst", {})
    for e, (low, high, mag) in enumerate(ents):
        a, c, mg, er = rlo[e], rhi[e], rmag[e], rerr[e]
        if not all(math.isfinite(x) for x in (a, c, mg, er)) or a > c:
            failures.append(f"{label} entry {e}: words {a!r} {c!r} {mg!r} {er!r}")
            continue
        fa, fc, fm, fe = Fraction(a), Fraction(c), Fraction(mg), Fraction(er)
        if not (fa <= low and high <= fc):
            failures.append(f"{label} entry {e}: [{a!r}, {c!r}] misses [{float(low)}, {float(high)}]")
        d = max(low - fa, fc - high)
        bd = 2 * g * mag * (1 + Fraction(1, 2**18)) + mag / 2**50 + Fraction(k + 1, 2**1071)
        magb = mag + k * (mag / 2**49 + Fraction(1, 2**1071))
        errl = g * mag + Fraction(k, 2**1074)
        erru = (g * fm + Fraction(k, 2**1074)) * (1 + Fraction(1, 2**49)) + fm / 2**1072 + Fraction(1, 2**1071)
        wl = 2 * fe + (abs(low) + 2 * fe) / 2**51 + Fraction(1, 2**1074)
        wh = 2 * fe + (abs(high) + 2 * fe) / 2**51 + Fraction(1, 2**1074)
        checks = [("distance", d, bd), ("lower end within 2 E", low - fa, wl),
                  ("upper end within 2 E", fc - high, wh)]
        for name, x, y in checks:
            if x > y:
                failures.append(f"{label} entry {e}: {name}: {float(x):.4g} > {float(y):.4g}")
            elif y > 0:
                worst[name] = max(worst.get(name, 0.0), float(x / y))
        i, j = divmod(e, p)
        sl, sh = sums(A, lo, hi, k, p, i, j)
        fsl, fsh = Fraction(sl), Fraction(sh)
        if not (math.isfinite(sl) and math.isfinite(sh)):
            failures.append(f"{label} entry {e}: sums {sl!r}, {sh!r}")
            continue
        if g * fm + Fraction(k, 2**1074) > fe:
            failures.append(f"{label} entry {e}: error below g mag + k 2^-1074")
        if abs(fsl - low) > fe or abs(fsh - high) > fe:
            failures.append(f"{label} entry {e}: a sum lies farther than E from its exact end")
        else:
            worst["sum within E"] = max(worst.get("sum within E", 0.0),
                                        float(max(abs(fsl - low), abs(fsh - high)) / fe) if fe > 0 else 0.0)
        if not (fa <= fsl - fe and fsh + fe <= fc):
            failures.append(f"{label} entry {e}: an end lies inside the sum moved by E")
        if (fsl - fe) - fa > abs(fsl - fe) / 2**51 + Fraction(1, 2**1074) or \
                fc - (fsh + fe) > abs(fsh + fe) / 2**51 + Fraction(1, 2**1074):
            failures.append(f"{label} entry {e}: an end lies more than one rounding outside the sum moved by E")
        if k > 0 and (bits(a) != bits(math.nextafter(sl - er, -INF)) or
                      bits(c) != bits(math.nextafter(sh + er, INF))):
            failures.append(f"{label} entry {e}: ends are not outSub and outAdd of the sums and E")
        if k == 0 and (a, c, mg, er) != (0.0, 0.0, 0.0, 0.0):
            failures.append(f"{label} entry {e}: nonzero words for k = 0")
        for name, lo_b, x, hi_b in (("magnitude", mag, fm, magb), ("error", errl, fe, erru)):
            if not (lo_b <= x <= hi_b):
                failures.append(f"{label} entry {e}: {name} {float(x):.6g} outside "
                                f"[{float(lo_b):.6g}, {float(hi_b):.6g}]")
            elif hi_b > lo_b:
                key = f"{name}: share of the interval between its two bounds"
                worst[key] = max(worst.get(key, 0.0), float((x - lo_b) / (hi_b - lo_b)))
    return status, rlo, rhi, ents


def median(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2]


def transpose(xs, k, p):
    """The k x p matrix xs stored by columns: p inputs of k elements."""
    return [xs[t * p + j] for j in range(p) for t in range(k)]


def timed(command, runs=3):
    seconds = []
    out = ""
    for _ in range(runs):
        start = time.perf_counter()
        out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
        seconds.append(time.perf_counter() - start)
    return sorted(seconds)[len(seconds) // 2], out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("matmul")
    parser.add_argument("affine")
    parser.add_argument("inflated")
    parser.add_argument("linalg64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        host = Host(args.host, Path(d), args.jobs)
        mm = host.load(args.matmul)
        aff = host.load(args.affine)
        inf = host.load(args.inflated)
        l64 = host.load(args.linalg64)
        rng = random.Random(20261207)
        cases = corpus(rng)
        keys = []
        for label, A, lo, hi, m, k, p in cases:
            km = host.add(mm, "intervalMatMul", (A, lo, hi), m, k, p)
            small = (max(m, k, p) < 2**16 and m * k * p <= 2**20 and len(A) == m * k and
                     len(lo) == k * p and len(hi) == k * p)
            ka = host.add(aff, "intervalAffineBatch",
                          (A, [0.0] * m, transpose(lo, k, p), transpose(hi, k, p)), m, k, p) if small else None
            kc = [host.add(inf, "intervalAffineInflated",
                           (A, [0.0] * m, [lo[t * p + j] for t in range(k)],
                            [hi[t * p + j] for t in range(k)]), m, k)
                  for j in range(p)] if small and p <= 64 else None
            keys.append((km, ka, kc))
        results = host.run()
        failures: list[str] = []
        stats: dict = {"status": {0: 0, 1: 0, 3: 0}}
        ref = {"interval affine map": {0: 0, 1: 0, 3: 0},
               "error-inflated affine map": {0: 0, 1: 0, 3: 0}}
        rows: dict[str, list[tuple]] = {}
        entries = 0
        for (label, A, lo, hi, m, k, p), (km, ka, kc) in zip(cases, keys):
            res = check(label, results[km], A, lo, hi, m, k, p, failures, stats)
            sa = split(results[ka], 2) if ka is not None else None
            sc = [split(results[x], 2) for x in kc] if kc is not None else None
            if sa is not None:
                ref["interval affine map"][sa[0]] = ref["interval affine map"].get(sa[0], 0) + 1
            if sc is not None:
                sc_status = 0 if all(x[0] == 0 for x in sc) else \
                    (3 if any(x[0] == 3 for x in sc) else 1)
                ref["error-inflated affine map"][sc_status] += 1
            if res is None:
                continue
            _, rlo, rhi, ents = res
            entries += len(ents)
            if sa is None or sa[0] != 0 or sc is None or any(x[0] != 0 for x in sc):
                continue
            alo, ahi = sa[1]
            for i in range(m):
                for j in range(p):
                    e = i * p + j
                    low, high, mag = ents[e]
                    ex = (Fraction(rhi[e]) - Fraction(rlo[e])) - (high - low)
                    exa = (Fraction(ahi[j * m + i]) - Fraction(alo[j * m + i])) - (high - low)
                    exc = (Fraction(sc[j][1][1][i]) - Fraction(sc[j][1][0][i])) - (high - low)
                    rows.setdefault(label.split(" k=")[0], []).append(
                        (float(ex / exa) if exa > 0 else None, float(ex / exc) if exc > 0 else None,
                         float(ex / mag) if mag > 0 else None))
        print(f"intervalMatMul: {len(cases)} products, status 0 in {stats['status'][0]}, 1 in "
              f"{stats['status'][1]}, 3 in {stats['status'][3]}; {entries} accepted entries")
        for name, cnt in ref.items():
            print(f"  {name} on the products it was called on: status 0 in {cnt.get(0, 0)}, "
                  f"1 in {cnt.get(1, 0)}, 3 in {cnt.get(3, 0)}")
        print("largest ratio of each distance to its bound in intervalMatMul_master, and the largest "
              "position of the magnitude and error words between their lower and upper bounds:")
        for name, v in stats.get("worst", {}).items():
            print(f"  {name}: {v:.6g}")
        print("entries accepted by all three, by kind: median and largest ratio of the excess width "
              "of intervalMatMul over intervalAffineBatch's and over intervalAffineInflated's; median "
              "excess width over S")
        for kind in rows:
            g = rows[kind]
            wa = [x[0] for x in g if x[0] is not None]
            wc = [x[1] for x in g if x[1] is not None]
            ws = [x[2] for x in g if x[2] is not None]
            print(f"  {kind} ({len(g)}): interval affine map {median(wa):.3g}, {max(wa):.3g}; "
                  f"error-inflated affine map {median(wc):.3g}, {max(wc):.3g}; "
                  f"excess/S {median(ws):.3g}" if wa and wc and ws
                  else f"  {kind} ({len(g)}): -")
        print("compiling the modules: " + ", ".join(f"{k} {v:.3f} s" for k, v in host.compile_seconds.items()))
        print("time of one call, process start and module load included, median of three; "
              "intervalAffineInflated as the sum of one call per column; matMul on A and L:")
        _, empty_out = timed(host.command(inf, "intervalAffineInflated", ([], [], [], []), 0, 0))
        empty, _ = timed(host.command(inf, "intervalAffineInflated", ([], [], [], []), 0, 0))
        print(f"  an empty call: {empty:.4f} s")
        for n in (16, 32, 64, 128, 256):
            A, lo, hi, m, k, p = product(rng, n, n, n)
            t_mm, out = timed(host.command(mm, "intervalMatMul", (A, lo, hi), m, k, p))
            t_aff, _ = timed(host.command(aff, "intervalAffineBatch",
                                          (A, [0.0] * m, transpose(lo, k, p), transpose(hi, k, p)), m, k, p))
            t_64, _ = timed(host.command(l64, "matMul", (A, lo), m, k, p))
            cols = [host.command(inf, "intervalAffineInflated",
                                 (A, [0.0] * m, [lo[t * p + j] for t in range(k)],
                                  [hi[t * p + j] for t in range(k)]), m, k) for j in range(p)]
            start = time.perf_counter()
            for c in cols:
                subprocess.run(c, capture_output=True, text=True, check=True)
            t_inf = time.perf_counter() - start
            print(f"  {n} x {n} x {n}: intervalMatMul {t_mm:.4f} s (status {out.split()[0]}), "
                  f"intervalAffineBatch {t_aff:.4f} s, intervalAffineInflated {t_inf:.4f} s over {p} calls, "
                  f"matMul {t_64:.4f} s; allocation bounds {72 * n * n + 280} and {40 * n * n + 168} bytes")
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
