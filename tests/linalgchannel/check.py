# /// script
# requires-python = ">=3.12"
# ///
"""The channel contractions of the module liblinalgchannel against exact rational arithmetic.

Calls the exports channelAffine and channelMatVec of build/verified/liblinalgchannel.wasm in the
Wasmtime host on a deterministic corpus, with the arrays passed as files, and compares each result
with the exact values that Python's fractions compute from the binary64 inputs.  The input holds
s boxes of n intervals stored channel first, interval j of box k at j s + k, and output (i, k) is
at i s + k.  It requires the clauses of channelAffine_master and channelMatVec_master: status 0,
1, or 3; status 3 exactly for invalid input; empty arrays unless the status is 0; for status 0,
m s finite ordered ends that bracket the exact ranges W+ l + W- u + b and W+ u + W- l + b of every
box and lie within (n + 1) ((S_ki + |b_i|) 2^-49 + 2^-1071) of them, n (S_ki 2^-49 + 2^-1071) for
the map without bias, with S_ki = sum_j |W_ij| max(|l_j|, |u_j|) on box k; status 1 only for valid
input with some S_ki (+ |b_i|) above 2^898; and acceptance when every one is at most 2^898.  It
reports the statuses, the distances of the ends in units of (S_ki + |b_i|) 2^-53, and the time of
a call.
Usage: uv run tests/linalgchannel/check.py [--jobs N] HOST MODULE.  It runs N calls at a time with
--jobs N and four without.  Fails on any violated clause."""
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


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls of the exports with file arguments, run `jobs` at a time on the module that the host
    compiles once."""

    def __init__(self, host: str, module: str, work: Path, jobs: int):
        self.host, self.work, self.jobs = host, work, jobs
        self.module = str(work / "module.cwasm")
        start = time.perf_counter()
        subprocess.run([host, "compile", module, self.module], check=True)
        self.compile_seconds = time.perf_counter() - start
        self.calls: list[list[str]] = []
        self.count = 0

    def file(self, xs) -> str:
        self.count += 1
        p = self.work / f"a{self.count}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, export, arrays, *dims, mode="call"):
        return ([self.host, mode, self.module, export, "list:i64,array-u64,array-u64"] +
                [self.file(xs) for xs in arrays] + [f"i64:{d}" for d in dims])

    def add(self, export, arrays, *dims) -> int:
        self.calls.append(self.command(export, arrays, *dims))
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, self.calls))


def valid(W, b, lo, hi, m, n, s, bias: bool) -> bool:
    return (m < 2**32 and n < 2**32 and s < 2**32 and len(W) == m * n and len(lo) == s * n and
            len(hi) == s * n and all(math.isfinite(x) for x in W) and
            all(math.isfinite(a) and math.isfinite(c) and a <= c for a, c in zip(lo, hi)) and
            (not bias or (len(b) == m and all(math.isfinite(x) for x in b))))


def exact(W, b, lo, hi, m, n, s, bias: bool):
    """For each output (i, k) at i s + k: the exact ends, S_ki, and |b_i|."""
    fl, fu = [Fraction(x) for x in lo], [Fraction(x) for x in hi]
    out = {}
    for i in range(m):
        c = Fraction(b[i]) if bias else Fraction(0)
        for k in range(s):
            low = high = mag = Fraction(0)
            for j in range(n):
                w = Fraction(W[i * n + j])
                l, u = fl[j * s + k], fu[j * s + k]
                low += w * (l if w >= 0 else u)
                high += w * (u if w >= 0 else l)
                mag += abs(w) * max(abs(l), abs(u))
            out[i * s + k] = (low + c, high + c, mag, abs(c))
    return out


def rnd(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(53) | (1 << 52)
    return math.ldexp(m, rng.randint(lo_exp, hi_exp) - 52) * rng.choice((1, -1))


def layer(rng, m, n, s, wexp=(-8, 8), zexp=(-8, 8), width=True, zero_frac=0.0):
    W = [0.0 if rng.random() < zero_frac else rnd(rng, *wexp) for _ in range(m * n)]
    b = [rnd(rng, *wexp) for _ in range(m)]
    c = [rnd(rng, *zexp) for _ in range(n * s)]
    r = [abs(rnd(rng, -40, 0)) * abs(x) if width else 0.0 for x in c]
    return W, b, [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)], m, n, s


def corpus(rng: random.Random):
    cases = []
    for size, s in ((1, 1), (4, 16), (32, 4), (128, 2)):
        for k in range(3):
            cases.append((f"{size} channels", *layer(rng, size, size, s, width=k > 0,
                                                     zero_frac=0.2 * k)))
    for m, n, s in ((1, 64, 8), (64, 1, 8), (7, 33, 5), (2, 1, 64), (2, 2, 128)):
        cases.append((f"{m} x {n}, {s} boxes", *layer(rng, m, n, s)))
    for k in range(4):
        n = rng.randint(2, 20)
        big = [rnd(rng, 30, 40) for _ in range(n)]
        W = big + [-x for x in big] + [1.0]
        s = 3
        z = [x for x in [1.0] * (2 * n) for _ in range(s)] + [rnd(rng, -5, 5) for _ in range(s)]
        cases.append(("cancelling row", W, [0.0], z, z, 1, 2 * n + 1, s))
    for k in range(4):
        cases.append(("near the overflow", *layer(rng, 3, 3, 2, wexp=(500, 511), zexp=(500, 511))))
    for k in range(3):
        cases.append(("tiny products", *layer(rng, 4, 6, 3, wexp=(-1074, -1000), zexp=(-30, 0))))
    cases += [
        ("no boxes", [1.0, 2.0], [0.5], [], [], 1, 2, 0),
        ("no rows", [], [], [1.0, 2.0], [1.5, 2.5], 0, 1, 2),
        ("no columns", [], [1.0, -2.0], [], [], 2, 0, 3),
        ("empty", [], [], [], [], 0, 0, 0),
        ("bias overflow on one box", [1.0], [MAXF], [1.0, MAXF / 2], [1.0, MAXF / 2], 1, 1, 2),
        ("product overflow", [2.0], [0.0], [MAXF], [MAXF], 1, 1, 1),
        ("sum overflow", [1.0, 1.0], [0.0], [MAXF, MAXF], [MAXF, MAXF], 1, 2, 1),
        ("NaN weight", [NAN], [0.0], [1.0], [1.0], 1, 1, 1),
        ("infinite bias", [1.0], [INF], [1.0], [1.0], 1, 1, 1),
        ("infinite end", [1.0], [0.0], [1.0, -INF], [1.0, 1.0], 1, 1, 2),
        ("reversed ends in the second box", [1.0], [0.0], [1.0, 2.0], [1.0, 1.0], 1, 1, 2),
        ("W too long", [1.0, 2.0, 3.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
        ("W too short", [1.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
        ("b too short", [1.0, 2.0], [], [1.0], [1.0], 2, 1, 1),
        ("lo too short for s n", [1.0, 2.0], [0.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0, 4.0], 1, 2, 2),
        ("lo and hi of n for s = 2", [1.0, 2.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 2),
        ("wrapping dimensions", [], [], [1.0, 2.0], [1.0, 2.0], 2**63, 2, 1),
        ("s = 2^32", [], [], [], [], 0, 0, 2**32),
        ("wrapping s n", [], [], [], [], 0, 2**33, 2**31),
    ]
    return cases


def check_result(label, export, words, W, b, lo, hi, m, n, s, failures, stats):
    bias = export == "channelAffine"
    status, rest = words[0], words[1:]
    k2 = len(rest) // 2
    rlo, rhi = [unbits(w) for w in rest[:k2]], [unbits(w) for w in rest[k2:]]
    ok = valid(W, b, lo, hi, m, n, s, bias)
    if status not in (0, 1, 3):
        failures.append(f"{label} {export}: status {status}")
        return
    stats.setdefault(export, {0: 0, 1: 0, 3: 0})[status] += 1
    if (status == 3) != (not ok):
        failures.append(f"{label} {export}: status {status} for {'valid' if ok else 'invalid'} input")
    if status != 0 and (rlo or rhi):
        failures.append(f"{label} {export}: arrays with status {status}")
    if not ok:
        return
    ex = exact(W, b, lo, hi, m, n, s, bias)
    big = [v for v in ex.values() if v[2] + v[3] > 2**898]
    if status == 1 and not big:
        failures.append(f"{label} {export}: status 1 with every coordinate at most 2^898")
    if not big and status != 0:
        failures.append(f"{label} {export}: status {status} with every coordinate at most 2^898")
    if status != 0:
        return
    if len(rlo) != m * s or len(rhi) != m * s:
        failures.append(f"{label} {export}: {len(rlo)} and {len(rhi)} ends for {m * s} outputs")
        return
    for e, (low, high, mag, cb) in ex.items():
        a, c = rlo[e], rhi[e]
        if not (math.isfinite(a) and math.isfinite(c) and a <= c):
            failures.append(f"{label} {export} output {e}: ends {a!r}, {c!r}")
            continue
        if not (Fraction(a) <= low and high <= Fraction(c)):
            failures.append(f"{label} {export} output {e}: [{a!r}, {c!r}] misses "
                            f"[{float(low)}, {float(high)}]")
        steps = n + 1 if bias else n
        bound = steps * ((mag + cb) / 2**49 + Fraction(1, 2**1071))
        d = max(low - Fraction(a), Fraction(c) - high)
        if d > bound:
            failures.append(f"{label} {export} output {e}: distance {float(d):.3g} over bound "
                            f"{float(bound):.3g}")
        if bound > 0:
            unit = max((mag + cb) / 2**53, Fraction(1, 2**1074))
            stats.setdefault("ratio", []).append(float(d / bound))
            stats.setdefault(("units", label), []).append(float(d / unit))


def timing(host: Host, rng: random.Random) -> list[str]:
    lines = []
    for m, n, s in ((32, 32, 64), (128, 128, 64), (512, 512, 8)):
        W, b, lo, hi, _, _, _ = layer(rng, m, n, s)
        command = host.command("channelAffine", (W, b, lo, hi), m, n, s)
        seconds = []
        for _ in range(3):
            start = time.perf_counter()
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            seconds.append(time.perf_counter() - start)
        lines.append(f"  {m} x {n}, {s} boxes: {sorted(seconds)[1]:.3f} s, status {out.split()[0]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        host = Host(args.host, args.module, Path(d), args.jobs)
        rng = random.Random(20261206)
        cases = corpus(rng)
        keys = [(host.add("channelAffine", (W, b, lo, hi), m, n, s),
                 host.add("channelMatVec", (W, lo, hi), m, n, s))
                for _, W, b, lo, hi, m, n, s in cases]
        results = host.run()
        failures: list[str] = []
        stats: dict = {}
        for (label, W, b, lo, hi, m, n, s), (ka, km) in zip(cases, keys):
            check_result(label, "channelAffine", results[ka], W, b, lo, hi, m, n, s, failures, stats)
            check_result(label, "channelMatVec", results[km], W, b, lo, hi, m, n, s, failures, stats)
        allocs = subprocess.run(host.command("channelAffine", ([1.0, -2.0], [0.5], [0.0, 1.0, 2.0, 3.0],
                                                               [1.0, 3.0, 2.0, 4.0]), 1, 2, 2,
                                             mode="call-stats"),
                                capture_output=True, text=True, check=True).stdout.split("\n")
        print(f"{len(cases)} inputs, each through channelAffine and channelMatVec")
        for export in ("channelAffine", "channelMatVec"):
            s = stats[export]
            print(f"  {export}: status 0 in {s[0]}, 1 in {s[1]}, 3 in {s[3]}")
        print(f"compiling the module: {host.compile_seconds:.3f} s; call-stats of channelAffine on "
              f"one row, two columns, and two boxes: "
              f"{' '.join(x for x in allocs if x.startswith('stats'))}")
        print("distance of the accepted ends from the exact ends in units of the larger of "
              "(S_ki + |b_i|) 2^-53 and 2^-1074, median and largest by kind")
        for key in sorted(k for k in stats if isinstance(k, tuple) and k[0] == "units"):
            v = sorted(stats[key])
            print(f"  {key[1]}: {v[len(v) // 2]:.3g}, {v[-1]:.3g} ({len(v)} ends)")
        if stats.get("ratio"):
            print(f"largest distance over the bound of the master theorems: {max(stats['ratio']):.3g}")
        print("time of one call of channelAffine, process start, module load, and files included:")
        for line in timing(host, rng):
            print(line)
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
