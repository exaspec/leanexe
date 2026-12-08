# /// script
# requires-python = ">=3.12"
# ///
"""The binary32 channel contraction on the GPU against native Lean, the WebAssembly module, exact
rational arithmetic, and the binary64 channel contraction.

Runs the PTX kernel of chanAffine32 through build/tools/leanexe-cuda-host, from the cubin that
ptxas wrote with -O3 --fmad=false and from the PTX text, which the driver compiles.  First it runs
the case lines of tests/linalgchannel32/PtxCases.lean and requires native Lean's words bit for bit.
Then it runs a deterministic corpus of binary32 inputs on the GPU and through the export
chanAffine32 of liblinalgchannel32 in Wasmtime, requires the same words from both, and checks
every clause of Meets with Python's fractions: the word 0x7FC000007FC00000 exactly for the outputs
whose input is invalid (a nonfinite element, lo > hi, n, m, or s not below 2^32, t other than
m s), the word 0xFFC00000FFC00000 exactly for valid outputs beyond the limits (a magnitude above
2^50 or n >= 2^16), and for each accepted output finite ends at or beyond the exact ends of its
coordinate, within (n + 4) (S + |b| + 2^-125) 2^-22 of them.  It runs the same values, exact in binary64,
through the binary64 channelAffine of liblinalgchannel and compares the widths, and it times the
kernel apart from the transfers in one session of the CUDA host: after untimed launches, the
launches between two reads that synchronize the stream, and the loads of the buffers before the
first read.
Usage: uv run tests/linalgchannel32/check.py CUDAHOST CUBIN PTX WASMHOST MODULE32 MODULE64 CASES.
Fails on any violated clause or any differing word."""
import math
import random
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

REJECTED = 0x7FC000007FC00000
BEYOND = 0xFFC00000FFC00000
BOUND = Fraction(2**50)


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def bits32(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def unbits32(w: int) -> float:
    return struct.unpack("<f", struct.pack("<I", w))[0]


def bits64(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits64(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def write_words(path: Path, words) -> None:
    path.write_bytes(struct.pack(f"<{len(words)}Q", *words))


class Gpu:
    def __init__(self, host: str, image: str, work: Path):
        self.host, self.image, self.work, self.count = host, image, work, 0

    def file(self, words) -> str:
        self.count += 1
        p = self.work / f"g{self.count}.bin"
        write_words(p, words)
        return f"file:{p}"

    def run(self, W, b, lo, hi, m, n, s, t, image=None):
        arrays = [W, b, lo, hi]
        inputs = [self.file([len(a)] + [bits32(x) for x in a]) for a in arrays]
        inputs += [self.file([d]) for d in (m, n, s, t)]
        output = self.file([t] + [0x7FC000017FC00001] * t)
        blocks = max(1, (t + 63) // 64)
        out = subprocess.run([self.host, "run", image or self.image, "main", str(blocks), output,
                              *inputs], capture_output=True, text=True, check=True).stdout
        halves = [int(x) for x in out.strip().split(",")]
        words = [halves[2 * i] | (halves[2 * i + 1] << 32) for i in range(len(halves) // 2)]
        if words[0] != t:
            raise SystemExit(f"output count {words[0]} for {t}")
        return words[1:]


class Wasm:
    def __init__(self, host: str, work: Path):
        self.host, self.work, self.count = host, work, 0

    def file(self, words) -> str:
        self.count += 1
        p = self.work / f"w{self.count}.bin"
        write_words(p, words)
        return f"file-u64:{p}"

    def command(self, module, export, kind, arrays, dims, mode="call", extra=()):
        return ([self.host, mode, module, *extra, export, kind] + [self.file(a) for a in arrays] +
                [f"i64:{d}" for d in dims])

    def call(self, module, export, kind, arrays, dims):
        out = subprocess.run(self.command(module, export, kind, arrays, dims), capture_output=True,
                             text=True, check=True).stdout
        return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]


def small(x: float) -> bool:
    return math.isfinite(x) and abs(Fraction(x)) <= BOUND


def get(xs, j):
    return xs[j] if j < len(xs) else 0.0


def valid(W, b, lo, hi, m, n, s, t, i, k) -> bool:
    """The input checks of output (i, k): dimensions, finite elements, lo <= hi."""
    if not (n < 2**32 and m < 2**32 and s < 2**32 and t == m * s):
        return False
    if not math.isfinite(get(b, i)):
        return False
    for j in range(n):
        w, l, u = get(W, i * n + j), get(lo, j * s + k), get(hi, j * s + k)
        if not (math.isfinite(w) and math.isfinite(l) and math.isfinite(u) and l <= u):
            return False
    return True


def within(W, b, lo, hi, n, s, i, k) -> bool:
    """The limits of output (i, k): n < 2^16 and magnitudes at most 2^50."""
    if not (n < 2**16 and small(get(b, i))):
        return False
    return all(small(get(W, i * n + j)) and small(get(lo, j * s + k)) and small(get(hi, j * s + k))
               for j in range(n))


def exact(W, b, lo, hi, n, s, i, k):
    """The exact ends of coordinate i on box k, the magnitude S, and |b_i|."""
    get = lambda xs, j: Fraction(xs[j]) if j < len(xs) else Fraction(0)
    low = high = mag = Fraction(0)
    for j in range(n):
        w, l, u = get(W, i * n + j), get(lo, j * s + k), get(hi, j * s + k)
        low += w * (l if w >= 0 else u)
        high += w * (u if w >= 0 else l)
        mag += abs(w) * max(abs(l), abs(u))
    c = get(b, i)
    return low + c, high + c, mag, abs(c)


def rnd32(rng: random.Random, lo_exp: int, hi_exp: int) -> float:
    m = rng.getrandbits(24) | (1 << 23)
    return f32(math.ldexp(m, rng.randint(lo_exp, hi_exp) - 23) * rng.choice((1, -1)))


def layer(rng, m, n, s, wexp=(-8, 8), zexp=(-8, 8), zero_frac=0.0):
    W = [0.0 if rng.random() < zero_frac else rnd32(rng, *wexp) for _ in range(m * n)]
    b = [rnd32(rng, *wexp) for _ in range(m)]
    c = [rnd32(rng, *zexp) for _ in range(n * s)]
    r = [0.0 if e % 5 == 4 else f32(abs(rnd32(rng, -24, -4)) * abs(x)) for e, x in enumerate(c)]
    lo = [f32(x - y) for x, y in zip(c, r)]
    hi = [f32(x + y) for x, y in zip(c, r)]
    lo, hi = [min(a, z) for a, z in zip(lo, hi)], [max(a, z) for a, z in zip(lo, hi)]
    return W, b, lo, hi, m, n, s, m * s


def corpus(rng: random.Random):
    cases = []
    for m, n, s in ((1, 1, 1), (2, 2, 8), (4, 4, 16), (8, 8, 32), (16, 16, 64), (32, 32, 32),
                    (2, 1, 64), (1, 2, 64)):
        cases.append((f"{m} x {n}, {s} boxes", *layer(rng, m, n, s)))
    cases.append(("zero weights, 16 x 16, 16 boxes", *layer(rng, 16, 16, 16, zero_frac=0.3)))
    cases.append(("near 2^50, 4 x 4, 4 boxes", *layer(rng, 4, 4, 4, wexp=(45, 49), zexp=(45, 49))))
    cases.append(("subnormal products, 4 x 6, 4 boxes",
                  *layer(rng, 4, 6, 4, wexp=(-149, -120), zexp=(-20, -1))))
    p = lambda e: f32(2.0 ** e)
    cases += [
        ("1 + 2^-25", [1.0, 1.0], [0.0], [1.0, p(-25)], [1.0, p(-25)], 1, 2, 1, 1),
        ("2^24 + 1 - 2^24", [1.0, 1.0, 1.0], [0.0], [p(24), 1.0, -p(24)], [p(24), 1.0, -p(24)],
         1, 3, 1, 1),
        ("2^50 accepted", [p(50), -p(50)], [p(50)], [p(50), -p(50)], [p(50), p(50)], 1, 2, 1, 1),
        ("weight 2^51", [p(51), 1.0], [0.0], [1.0, 1.0], [1.0, 1.0], 1, 2, 1, 1),
        ("bias 2^51", [1.0], [p(51)], [1.0], [1.0], 1, 1, 1, 1),
        ("NaN weight", [math.nan, 1.0], [0.0], [1.0, 1.0], [1.0, 1.0], 1, 2, 1, 1),
        ("infinite end", [1.0], [0.0], [1.0, -math.inf], [1.0, 1.0], 1, 1, 2, 2),
        ("reversed second box", [1.0], [0.0], [1.0, 2.0], [1.0, 1.0], 1, 1, 2, 2),
        ("count 2 for m s = 1", [1.0, 2.0], [0.5], [1.0, 2.0], [1.0, 2.0], 1, 2, 1, 2),
        ("n = 0", [], [1.0, -2.0], [], [], 2, 0, 3, 6),
        ("s = 0", [1.0], [1.0], [], [], 1, 1, 0, 0),
        ("signed zeros", [-0.0, 0.0], [-0.0], [-0.0, 0.0], [0.0, 0.0], 1, 2, 1, 1),
        ("lo shorter than s n", [1.0, 1.0], [0.0], [1.0], [1.0, 2.0], 1, 2, 1, 1),
        ("n = 2^16", [1.0] * 2**16, [0.0], [1.0] * 2**16, [1.0] * 2**16, 1, 2**16, 1, 1),
        ("n = 2^16 - 1", [1.0] * (2**16 - 1), [0.0], [1.0] * (2**16 - 1), [1.0] * (2**16 - 1),
         1, 2**16 - 1, 1, 1),
    ]
    return cases


def check_case(label, words, W, b, lo, hi, m, n, s, t, failures, stats):
    if len(words) != t:
        failures.append(f"{label}: {len(words)} words for {t}")
        return
    shaped = (len(W) == m * n and len(b) == m and len(lo) == s * n and len(hi) == s * n)
    for e in range(t):
        i, k = (e // s, e % s) if s else (0, e)
        v = valid(W, b, lo, hi, m, n, s, t, i, k)
        ok = v and within(W, b, lo, hi, n, s, i, k)
        w = words[e]
        kind = "rejected" if w == REJECTED else "beyond" if w == BEYOND else "accepted"
        want = "accepted" if ok else "beyond" if v else "rejected"
        if kind != want:
            failures.append(f"{label} output {e}: {kind} where chanAffine32_status requires {want}")
            continue
        stats[kind] = stats.get(kind, 0) + 1
        if not shaped:
            stats[("unshaped", kind)] = stats.get(("unshaped", kind), 0) + 1
        if not ok:
            continue
        a, z = unbits32(w & 0xFFFFFFFF), unbits32(w >> 32)
        if not (math.isfinite(a) and math.isfinite(z)):
            failures.append(f"{label} output {e}: nonfinite ends {a!r}, {z!r}")
            continue
        low, high, mag, cb = exact(W, b, lo, hi, n, s, i, k)
        if not (Fraction(a) <= low and high <= Fraction(z)):
            failures.append(f"{label} output {e}: [{a!r}, {z!r}] misses [{float(low)}, {float(high)}]")
        dist = (n + 4) * (mag + cb + Fraction(1, 2**125)) / 2**22
        d = max(low - Fraction(a), Fraction(z) - high)
        if d > dist:
            failures.append(f"{label} output {e}: distance {float(d):.3g} over {float(dist):.3g}")
        stats.setdefault("ratio", []).append(float(d / dist))
        scale = mag + cb + Fraction(1, 2**125)
        stats.setdefault(("excess32", label), []).append(
            float((Fraction(z) - Fraction(a) - (high - low)) / scale))


def timing(host: str, image: str, work: Path, rng: random.Random):
    """Seconds of the loads with the first synchronizing read, and of one launch, for each shape."""
    lines = []
    for m, n, s in ((32, 32, 1024), (128, 128, 1024), (256, 256, 4096)):
        W, b, lo, hi, _, _, _, t = layer(rng, m, n, s)
        files = []
        for name, words in (("W", [len(W)] + [bits32(x) for x in W]),
                            ("b", [len(b)] + [bits32(x) for x in b]),
                            ("lo", [len(lo)] + [bits32(x) for x in lo]),
                            ("hi", [len(hi)] + [bits32(x) for x in hi]),
                            ("m", [m]), ("n", [n]), ("s", [s]), ("t", [t])):
            p = work / f"t_{name}.bin"
            write_words(p, words)
            files.append((name, p))
        proc = subprocess.Popen([host, "session"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                text=True)

        def send(line):
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
            reply = proc.stdout.readline().strip()
            if reply != "ok":
                raise SystemExit(f"session: {line}: {reply}")

        send(f"kernel K {image}")
        send(f"output O {t}")
        send(f"read O {work / 'o0.bin'}")
        start = time.perf_counter()
        for name, p in files:
            send(f"load {name} {p}")
        send(f"read O {work / 'o1.bin'}")
        loaded = time.perf_counter() - start
        blocks = (t + 63) // 64
        args = "W b lo hi m n s t"
        start = time.perf_counter()
        send(f"run K {blocks} O {args}")
        send(f"read O {work / 'o2.bin'}")
        one = time.perf_counter() - start
        reps = 100
        for _ in range(reps):
            send(f"run K {blocks} O {args}")
        send(f"read O {work / 'o3.bin'}")
        start = time.perf_counter()
        for _ in range(reps):
            send(f"run K {blocks} O {args}")
        send(f"read O {work / 'o3.bin'}")
        many = time.perf_counter() - start
        start = time.perf_counter()
        send(f"read O {work / 'o4.bin'}")
        read = time.perf_counter() - start
        proc.stdin.write("quit\n")
        proc.stdin.close()
        if proc.wait() != 0:
            raise SystemExit("session: the host failed")
        data = (work / "o4.bin").read_bytes()
        out = struct.unpack(f"<{len(data) // 8}Q", data)
        accepted = sum(1 for w in out[1:] if w not in (REJECTED, BEYOND))
        lines.append(f"  {m} x {n}, {s} boxes ({t} outputs, {accepted} accepted): loads of "
                     f"{8 * (len(W) + len(b) + len(lo) + len(hi) + 8)} bytes {loaded * 1e3:.2f} ms; "
                     f"one launch with its read {one * 1e3:.2f} ms; per launch of {reps} "
                     f"{(many - read) / reps * 1e3:.3f} ms; read of {8 * (t + 1)} bytes "
                     f"{read * 1e3:.2f} ms")
    return lines


def main():
    cuda, cubin, ptx, wasmhost, mod32, mod64, cases = sys.argv[1:8]
    failures: list[str] = []
    # The case lines of native Lean, from the cubin and from the text.
    lines = Path(cases).read_text().splitlines()
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        for image in (cubin, ptx):
            for n_line, line in enumerate(lines):
                kernel, blocks, output, inputs, expected = line.split("|")
                specs = []
                for j, spec in enumerate([output] + inputs.split()):
                    words = [int(w) for w in spec[4:].split(",")] if spec[4:] else []
                    path = work / f"case{n_line}_{j}.bin"
                    write_words(path, words)
                    specs.append(f"file:{path}")
                got = subprocess.run([cuda, "run", image, "main", blocks, *specs],
                                     capture_output=True, text=True, check=True).stdout.strip()
                if got != expected:
                    failures.append(f"case line from {Path(image).suffix}: {kernel} {blocks} differs")
        print(f"{len(lines)} case lines of native Lean, bit for bit from the cubin and the PTX text")
        gpu, wasm = Gpu(cuda, cubin, work), Wasm(wasmhost, work)
        rng = random.Random(20261207)
        stats: dict = {}
        same = 0
        widths64: dict = {}
        for label, W, b, lo, hi, m, n, s, t in corpus(rng):
            words = gpu.run(W, b, lo, hi, m, n, s, t)
            wtext = gpu.run(W, b, lo, hi, m, n, s, t, image=ptx)
            out = wasm.call(mod32, "chanAffine32", "array-u64",
                            [[bits32(x) for x in a] for a in (W, b, lo, hi)], (m, n, s, t))
            if words != out or wtext != words:
                failures.append(f"{label}: GPU and WebAssembly words differ")
            else:
                same += len(words)
            check_case(label, words, W, b, lo, hi, m, n, s, t, failures, stats)
            # The binary64 channel contraction on the same values, where its inputs are valid.
            if all(math.isfinite(x) for x in W + b + lo + hi) and all(
                    x <= y for x, y in zip(lo, hi)) and m * s == t and t > 0:
                r = wasm.call(mod64, "channelAffine", "list:i64,array-u64,array-u64",
                              [[bits64(x) for x in a] for a in (W, b, lo, hi)], (m, n, s))
                if r[0] == 0:
                    k2 = (len(r) - 1) // 2
                    rl, rh = r[1:1 + k2], r[1 + k2:]
                    for e in range(t):
                        i, k = e // s, e % s
                        low, high, mag, cb = exact(W, b, lo, hi, n, s, i, k)
                        a, z = unbits64(rl[e]), unbits64(rh[e])
                        if not (Fraction(a) <= low and high <= Fraction(z)):
                            failures.append(f"{label}: channelAffine misses output {e}")
                        widths64.setdefault(label, []).append(
                            float((Fraction(z) - Fraction(a) - (high - low)) /
                                  (mag + cb + Fraction(1, 2**125))))
        print(f"{len(corpus(random.Random(20261207)))} corpus inputs: {same} words equal on the GPU "
              f"(cubin and PTX text) and in WebAssembly; outputs accepted "
              f"{stats.get('accepted', 0)}, beyond the limits {stats.get('beyond', 0)}, invalid "
              f"{stats.get('rejected', 0)}")
        print(f"outputs of arrays shorter than their shape, which Meets does not cover: "
              f"{stats.get(('unshaped', 'accepted'), 0)} accepted with the missing elements read as "
              f"0, {stats.get(('unshaped', 'rejected'), 0)} invalid, "
              f"{stats.get(('unshaped', 'beyond'), 0)} beyond the limits")
        if stats.get("ratio"):
            print(f"largest distance of an accepted end over the bound (n + 4)(S + |b| + 2^-125) "
                  f"2^-22: {max(stats['ratio']):.3g}")
        print("excess width over the exact width in units of S + |b| + 2^-125, median: binary32 "
              "kernel; binary64 channelAffine")
        for key in sorted(k for k in stats if isinstance(k, tuple) and k[0] == "excess32"):
            v = sorted(stats[key])
            w = sorted(widths64.get(key[1], []))
            other = f"{w[len(w) // 2]:.3g}" if w else "-"
            print(f"  {key[1]}: {v[len(v) // 2]:.3g}; {other}")
        print("GPU time in one session of the CUDA host (process start excluded):")
        for line in timing(cuda, cubin, work, random.Random(20261208)):
            print(line)
        W, b, lo, hi, m, n, s, t = layer(random.Random(20261209), 32, 32, 1024)
        bench = wasm.command(mod32, "chanAffine32", "array-u64",
                             [[bits32(x) for x in a] for a in (W, b, lo, hi)], (m, n, s, t),
                             mode="bench", extra=("2", "50"))
        res = subprocess.run(bench, capture_output=True, text=True, check=True)
        line = [x for x in (res.stdout + res.stderr).splitlines() if x.startswith("bench ")][0]
        count, total = (int(x) for x in line.split()[1:])
        print(f"WebAssembly chanAffine32 on 32 x 32, 1024 boxes: {total / count / 1e6:.2f} ms per "
              f"call (bench, {count} calls)")
        bench = wasm.command(mod64, "channelAffine", "list:i64,array-u64,array-u64",
                             [[bits64(x) for x in a] for a in (W, b, lo, hi)], (m, n, s),
                             mode="bench", extra=("2", "50"))
        res = subprocess.run(bench, capture_output=True, text=True, check=True)
        line = [x for x in (res.stdout + res.stderr).splitlines() if x.startswith("bench ")][0]
        count, total = (int(x) for x in line.split()[1:])
        print(f"WebAssembly channelAffine (binary64) on the same input: {total / count / 1e6:.2f} ms "
              f"per call (bench, {count} calls)")
    for f in failures[:20]:
        print(f)
    if len(failures) > 20:
        print(f"{len(failures) - 20} more failures")
    sys.exit(1 if failures else 0)


main()
