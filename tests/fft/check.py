# /// script
# requires-python = ">=3.12"
# ///
"""The radix-2 transforms against enclosures of the exact transforms.

Calls the exports fft, ifft, fftBatch, and ifftBatch of build/verified/fft.wasm, and the direct
transform dft of build/verified/fourier.wasm, in the Wasmtime host on signals of n = 2^m complex
values whose parts are binary64 values, and compares each part of each result with an enclosure of
the exact transform X_k = sum_j x_j e^(-2 pi i j k / n), or of the exact inverse
(1/n) sum_j x_j e^(2 pi i j k / n).  The
enclosures are computed with Python's integers and fractions: pi lies between partial sums of
Machin's formula, each factor cos(2 pi t / n) and sin(2 pi t / n) for t < n is reduced by the
symmetries of the quarter and the eighth period to an angle c pi with c in [0, 1/4], and lies
between partial sums of the Taylor series at the ends of that angle's enclosure, rounded outward to
a multiple of 2^-200; the sums are interval sums of exact products of the inputs, which binary64
values are, with these factors.  For a part y of a result and the enclosure [L, H] of the exact
part, max(y - L, H - y) bounds the error from above.

The complex error test compares the sum of the squared coordinate errors with the squared
radius from fft_radius, inverseRadius_le, or roundtrip_complete.  Integer square roots give a
lower bound on each input modulus for the radius and an upper bound for the round-trip premise.

Fails when a coordinate error exceeds the bound of fft_master, m (5 / 2^49) M + 2^m / 2^1072 with
M = sum_j (|a_j| + |b_j|), or of ifft_master, (m (5 / 2^49) + 2^-52) M / 2^m + 2^-1071; when the
round trip ifft (fft xs) differs from xs by more than the bound of ifft_fft_error,
(m (5 / 2^47) + 2^-50) M + 2^m / 2^1069, for a signal with M <= 2^970; when a signal of finite
parts with M <= 2^1000 - 2^981 gives a result with a nonfinite part or of the wrong length; when an
array whose length is not 2 * 2^m, that has a nonfinite part, or whose mass exceeds 2^1000 does not
give the empty array; or when fftBatch or ifftBatch differs, bit for bit, from fft or ifft of each
signal, or breaks the rules of its master theorem on lengths, finiteness, and the mass of each
signal.  Prints the largest ratio of each error to its bound with its signal; for each m, the
largest errors of fft and dft in units of u M, u = 2^-53, of ifft in units of u M / n, and of the
round trip in units of u M, on the signals of normal magnitude; the largest error of the factors
that the export twiddle of the module fourier returns, which the table of fft holds; the time per
call of fft, ifft, and dft in the host for powers of two, with the time of the module's
instantiation apart; and the time per signal of fftBatch and ifftBatch against that of fft and
ifft.
Usage: uv run tests/fft/check.py HOST FFT FOURIER."""
import math
import random
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

SCALE = 200
U = Fraction(1, 2**53)


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def scaled(x: float) -> int:
    """x * 2^1074 as an integer, exact for every finite binary64 value."""
    f = Fraction(x) * 2**1074
    assert f.denominator == 1
    return f.numerator


def modulus_sum(parts: list[float]) -> tuple[Fraction, Fraction]:
    lower = upper = 0
    for i in range(0, len(parts), 2):
        square = scaled(parts[i])**2 + scaled(parts[i + 1])**2
        root = math.isqrt(square)
        lower += root
        upper += root + (root**2 < square)
    return Fraction(lower, 2**1074), Fraction(upper, 2**1074)


def alternating(first: Fraction, ratio, terms: int) -> tuple[Fraction, Fraction]:
    """Bounds of sum_k (-1)^k t_k for terms t_k decreasing to 0, t_0 = first and
    t_(k+1) = t_k * ratio(k): the partial sums of `terms` and `terms + 1` terms."""
    s, t = Fraction(0), first
    for k in range(terms):
        s += t if k % 2 == 0 else -t
        t = t * ratio(k)
    return (s, s + t) if terms % 2 == 0 else (s - t, s)


def arctan_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    return alternating(x, lambda k: x * x * (2 * k + 1) / (2 * k + 3), terms)


def pi_bounds() -> tuple[Fraction, Fraction]:
    """pi = 16 arctan(1/5) - 4 arctan(1/239), Machin's formula."""
    a = arctan_bounds(Fraction(1, 5), 120)
    b = arctan_bounds(Fraction(1, 239), 50)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


PI = pi_bounds()
assert PI[1] - PI[0] < Fraction(1, 2**250)


def down(x: Fraction) -> Fraction:
    return Fraction((x.numerator << 300) // x.denominator, 2**300)


def up(x: Fraction) -> Fraction:
    return Fraction(-((-x.numerator << 300) // x.denominator), 2**300)


def sin_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """For 0 <= x <= 1, where the terms of Taylor's series decrease."""
    return alternating(x, lambda k: x * x / ((2 * k + 2) * (2 * k + 3)), 34)


def cos_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    return alternating(Fraction(1), lambda k: x * x / ((2 * k + 1) * (2 * k + 2)), 34)


def octant(c: Fraction) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    """Bounds of cos(c pi) and sin(c pi) for 0 <= c <= 1/4, where sin increases and cos
    decreases."""
    lo, hi = down(c * PI[0]), up(c * PI[1])
    return (cos_bounds(hi)[0], cos_bounds(lo)[1]), (sin_bounds(lo)[0], sin_bounds(hi)[1])


@lru_cache(maxsize=2048)
def factor(t: int, n: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Integer bounds over 2^SCALE of cos(2 pi t / n) and sin(2 pi t / n)."""
    r = Fraction(t % n, n)
    quadrant = int(4 * r)
    c = 2 * (r - Fraction(quadrant, 4))
    if c > Fraction(1, 4):
        (sl, sh), (cl, ch) = octant(Fraction(1, 2) - c)
    else:
        (cl, ch), (sl, sh) = octant(c)
    if quadrant == 1:
        (cl, ch), (sl, sh) = (-sh, -sl), (cl, ch)
    elif quadrant == 2:
        (cl, ch), (sl, sh) = (-ch, -cl), (-sh, -sl)
    elif quadrant == 3:
        (cl, ch), (sl, sh) = (sl, sh), (-ch, -cl)

    def scale(lo: Fraction, hi: Fraction) -> tuple[int, int]:
        return ((lo.numerator << SCALE) // lo.denominator,
                -((-hi.numerator << SCALE) // hi.denominator))
    return scale(cl, ch), scale(sl, sh)


def lo_mul(a: int, b: tuple[int, int]) -> int:
    return a * b[0] if a >= 0 else a * b[1]


def hi_mul(a: int, b: tuple[int, int]) -> int:
    return a * b[1] if a >= 0 else a * b[0]


def enclosure(parts: list[float], width: int | None = None) -> list[tuple[int, ...]]:
    """For each k, integer bounds over 2^(1074 + SCALE) of the real and imaginary parts of X_k and
    of the unnormalized inverse sum sum_j x_j e^(2 pi i j k / n).  A width specifies a row-major
    matrix.  The exponent then uses the sum of the row and column fractions."""
    n = len(parts) // 2
    if width is not None:
        if width <= 0 or n % width:
            raise ValueError("incomplete matrix")
        height = n // width
    a = [scaled(parts[2 * j]) for j in range(n)]
    b = [scaled(parts[2 * j + 1]) for j in range(n)]
    tables = [factor(t, n) for t in range(n)]
    result = []
    for k in range(n):
        rl = rh = il = ih = 0
        pl = ph = ql = qh = 0
        if width is not None:
            row, col = divmod(k, width)
        for j in range(n):
            if width is None:
                t = j * k
            else:
                y, x = divmod(j, width)
                t = y * row * width + x * col * height
            c, s = tables[t % n]
            alc, ahc, bls, bhs = lo_mul(a[j], c), hi_mul(a[j], c), lo_mul(b[j], s), hi_mul(b[j], s)
            blc, bhc, als, ahs = lo_mul(b[j], c), hi_mul(b[j], c), lo_mul(a[j], s), hi_mul(a[j], s)
            rl += alc + bls
            rh += ahc + bhs
            il += blc - ahs
            ih += bhc - als
            pl += alc - bhs
            ph += ahc - bls
            ql += als + blc
            qh += ahs + bhc
        result.append((rl, rh, il, ih, pl, ph, ql, qh))
    return result


def error_div(y: float, lo: int, hi: int, n: int) -> Fraction:
    """The upper bound on the distance from y to a point of [L / n, H / n]."""
    v = scaled(y) << SCALE
    return Fraction(max(n * v - lo, hi - n * v), n * 2 ** (1074 + SCALE))


def error(y: float, lo: int, hi: int) -> Fraction:
    """The upper bound max(y - L, H - y) on the distance from y to a point of [L, H]."""
    v = scaled(y) << SCALE
    return Fraction(max(v - lo, hi - v), 2 ** (1074 + SCALE))


class Host:
    """Calls of the exports, with each array passed and returned through a file of little-endian
    words, on the modules that the host compiles once to files with the suffix .cwasm."""

    def __init__(self, directory: str, host: str, fft: str, fourier: str):
        self.host = host
        self.fft = str(Path(fft).with_suffix(".cwasm"))
        self.fourier = str(Path(fourier).with_suffix(".cwasm"))
        subprocess.run([host, "compile", fft, self.fft], check=True)
        subprocess.run([host, "compile", fourier, self.fourier], check=True)
        self.dir = directory

    def arg(self, parts: list[float]) -> str:
        path = f"{self.dir}/in"
        Path(path).write_bytes(b"".join(struct.pack("<d", x) for x in parts))
        return f"file-u64:{path}"

    def call(self, module: str, name: str, parts: list[float]) -> list[float]:
        out = f"{self.dir}/out"
        subprocess.run([self.host, "call", module, name, f"file-u64:{out}", self.arg(parts)],
                       capture_output=True, check=True)
        data = Path(out).read_bytes()
        return [struct.unpack("<d", data[i:i + 8])[0] for i in range(0, len(data), 8)]

    def batch(self, name: str, n: int, parts: list[float]) -> list[float]:
        out = f"{self.dir}/out"
        subprocess.run([self.host, "call", self.fft, name, f"file-u64:{out}", f"i64:{n}",
                        self.arg(parts)], capture_output=True, check=True)
        data = Path(out).read_bytes()
        return [struct.unpack("<d", data[i:i + 8])[0] for i in range(0, len(data), 8)]

    def roundtrip(self, parts: list[float], width: int | None = None) -> list[float]:
        source, result = Path(self.dir, "in"), Path(self.dir, "pair")
        source.write_bytes(struct.pack(f"<{len(parts)}d", *parts))
        forward, inverse = ("fft", "ifft") if width is None else ("fftBatch", "ifftBatch")
        size = [] if width is None else [f"arg-u64 {width}"]
        script = [f"file-u64 0 {source}", *size, "arg-ptr 0", f"call {forward} 1",
                  "keep 1 result:0", *size, "arg-ptr 1", f"call {inverse} 1",
                  f"save-u64 result:0 {result}", "stats", "done"]
        log = subprocess.run([self.host, "session", self.fft], input="\n".join(script) + "\n",
                             capture_output=True, check=True, text=True).stdout.splitlines()
        expected = "stats 8 5" if width is None else "stats 9 6"
        if len(log) != 4 or log[2:] != [f"saved {len(parts)}", expected]:
            raise ValueError(f"{forward} followed by {inverse} returned {log}")
        return list(struct.unpack(f"<{len(parts)}d", result.read_bytes()))

    def bench_batch(self, name: str, n: int, parts: list[float], seconds: int) -> float:
        out = subprocess.run([self.host, "bench", self.fft, str(seconds), "100000", name,
                              "array-u64", f"i64:{n}", self.arg(parts)], capture_output=True,
                             text=True, check=True).stdout
        line = next(x for x in out.splitlines() if x.startswith("bench "))
        count, total = map(int, line.split()[1:])
        return total / count / 1000

    def twiddle(self, n: int, t: int) -> tuple[float, float]:
        out = subprocess.run([self.host, "call", self.fourier, "twiddle", "list:f64,f64", f"i64:{n}",
                              f"i64:{t}"], capture_output=True, text=True, check=True).stdout
        c, s = out.split()
        return unbits(int(c)), unbits(int(s))

    def bench(self, module: str, name: str, parts: list[float], seconds: int) -> tuple[float, float]:
        out = subprocess.run([self.host, "bench", module, str(seconds), "100000", name, "array-u64",
                              self.arg(parts)], capture_output=True, text=True, check=True).stdout
        lines = dict(line.split(" ", 1) for line in out.splitlines()
                     if line.startswith(("bench ", "init ")))
        count, total = map(int, lines["bench"].split())
        return total / count / 1000, int(lines["init"]) / 1000


def dyadic(rng: random.Random, scale: int) -> float:
    """A binary64 value with a 53-bit significand in [-2^scale, 2^scale)."""
    return rng.randrange(-2**53, 2**53) * 2.0 ** (scale - 53)


def signals(rng: random.Random) -> list[tuple[str, list[float]]]:
    out = []
    for m in range(0, 11):
        n = 2**m
        out.append((f"random, m = {m}", [dyadic(rng, 0) for _ in range(2 * n)]))
    for m in (3, 6, 9):
        n = 2**m
        out.append((f"impulse, m = {m}", [1.0 if i == 2 * (n // 3) else 0.0 for i in range(2 * n)]))
        out.append((f"constant, m = {m}", [0.75 if i % 2 == 0 else -1.25 for i in range(2 * n)]))
        out.append((f"alternating, m = {m}", [(-1.0) ** (i // 2) if i % 2 == 0 else 0.0
                                              for i in range(2 * n)]))
        out.append((f"cancellation, m = {m}", [(2.0**40 if (i // 2) % 2 == 0 else -2.0**40)
                                               + dyadic(rng, -20) for i in range(2 * n)]))
        out.append((f"mixed magnitudes, m = {m}", [dyadic(rng, rng.randrange(-60, 60))
                                                   for _ in range(2 * n)]))
        out.append((f"subnormal, m = {m}", [rng.randrange(-2**20, 2**20) * 2.0**-1074
                                            for _ in range(2 * n)]))
        big = 1000 - m - 1
        out.append((f"near the magnitude bound, m = {m}",
                    [dyadic(rng, big - 1) for _ in range(2 * n)]))
    for m in (2, 10):
        edge = 2.0 ** (999 - m) - 2.0 ** (980 - m)
        out.append((f"mass 2^1000 - 2^981, m = {m}",
                    [edge if i % 3 else -edge for i in range(2 * 2**m)]))
    out.append(("S below and M above 2^970", [5 * 2.0**966] * 4))
    return out


def check(host: Host) -> None:
    rng = random.Random(20261204)
    corpus = signals(rng)
    failures = 0
    normal: dict[int, tuple[Fraction, Fraction]] = {}
    ratio, worst = Fraction(0), ""
    tiny = (Fraction(0), Fraction(0))
    count = 0
    inverse: dict[int, Fraction] = {}
    iratio, iworst = Fraction(0), ""
    trip: dict[int, Fraction] = {}
    tratio, tworst, tcount = Fraction(0), "", 0
    largest_square = {}
    for label, parts in corpus:
        n = len(parts) // 2
        m = n.bit_length() - 1
        mass = sum(abs(Fraction(x)) for x in parts)
        assert mass <= 2**1000 - 2**981, label
        bound = m * Fraction(5, 2**49) * mass + Fraction(2**m, 2**1072)
        ibound = (m * Fraction(5, 2**49) + Fraction(1, 2**52)) * mass / 2**m + Fraction(1, 2**1071)
        y = host.call(host.fft, "fft", parts)
        z = host.call(host.fourier, "dft", parts)
        yi = host.call(host.fft, "ifft", parts)
        if any(len(r) != 2 * n or any(x != x or x in (float("inf"), float("-inf")) for x in r)
               for r in (y, yi)):
            print(f"FAIL {label}: a result has the wrong length or a nonfinite part")
            failures += 1
            continue
        lower, upper = modulus_sum(parts)
        radii = {
            "fft": 36 * m * U * lower + Fraction(n, 2**1072),
            "ifft": (36 * m + 3) * U * lower / n + Fraction(1, 2**1071),
            "round trip": (72 * m + 4) * U * lower + Fraction(n, 2**1070),
        }

        def check_radius(name: str, k: int, re: Fraction, im: Fraction) -> None:
            square = (re**2 + im**2) / radii[name]**2
            if square > 1:
                raise ValueError(f"{label}, {name}, bin {k} exceeds the complex error bound")
            largest_square[name] = max(largest_square.get(name, 0), square)

        ef = ed = ei = Fraction(0)
        for k, (rl, rh, il, ih, pl, ph, ql, qh) in enumerate(enclosure(parts)):
            forward = error(y[2 * k], rl, rh), error(y[2 * k + 1], il, ih)
            backward = error_div(yi[2 * k], pl, ph, n), error_div(yi[2 * k + 1], ql, qh, n)
            check_radius("fft", k, *forward)
            check_radius("ifft", k, *backward)
            for e, w, lo, hi in ((forward[0], z[2 * k], rl, rh), (forward[1], z[2 * k + 1], il, ih)):
                if e > bound:
                    print(f"FAIL {label}: part of X_{k} off by {float(e)}, bound {float(bound)}")
                    failures += 1
                ef, ed = max(ef, e), max(ed, error(w, lo, hi))
                count += 1
            for e in backward:
                if e > ibound:
                    print(f"FAIL {label}: part of the inverse at {k} off by {float(e)}, "
                          f"bound {float(ibound)}")
                    failures += 1
                ei = max(ei, e)
        if ei / ibound > iratio:
            iratio, iworst = ei / ibound, label
        if min(mass, upper) <= 2**970:
            back = host.call(host.fft, "ifft", y)
            direct = host.roundtrip(parts)
            if [bits(x) for x in direct] != [bits(x) for x in back]:
                raise ValueError(f"{label}, direct and reloaded round trips differ")
            if len(back) != len(parts):
                raise ValueError(f"{label}, wrong round-trip length {len(back)}")
            for k in range(n):
                check_radius("round trip", k, Fraction(back[2 * k]) - Fraction(parts[2 * k]),
                             Fraction(back[2 * k + 1]) - Fraction(parts[2 * k + 1]))
            if mass <= 2**970:
                tbound = (m * Fraction(5, 2**47) + Fraction(1, 2**50)) * mass + Fraction(2**m, 2**1069)
                et = max(abs(Fraction(u) - Fraction(v)) for u, v in zip(back, parts))
                if et > tbound:
                    print(f"FAIL {label}: the round trip is off by {float(et)}, bound {float(tbound)}")
                    failures += 1
                tcount += 1
                if et / tbound > tratio:
                    tratio, tworst = et / tbound, label
                if mass and not label.startswith("subnormal"):
                    trip[m] = max(trip.get(m, Fraction(0)), et / (U * mass))
        if mass and not label.startswith("subnormal"):
            inverse[m] = max(inverse.get(m, Fraction(0)), ei / (U * mass / n))
        if bound and ef / bound > ratio:
            ratio, worst = ef / bound, label
        if label.startswith("subnormal"):
            tiny = (max(tiny[0], ef * 2**1074), max(tiny[1], ed * 2**1074))
        elif mass:
            old = normal.get(m, (Fraction(0), Fraction(0)))
            normal[m] = (max(old[0], ef / (U * mass)), max(old[1], ed / (U * mass)))
    print(f"{count} parts of {len(corpus)} signals, every error within the bound of fft_master; "
          f"the largest error is {float(ratio):.2e} of the bound, on the signal {worst}"
          if failures == 0
          else f"{failures} failures")
    for name, square in largest_square.items():
        print(f"{name} maximum complex error / radius {math.sqrt(square):.6f}")
    print("m   largest fft error / (u M)   largest dft error / (u M)")
    for m in sorted(normal):
        f, d = normal[m]
        print(f"{m:<3} {float(f):>25.3f}   {float(d):>25.3f}")
    print(f"subnormal signals: largest fft error {float(tiny[0]):.0f} and largest dft error "
          f"{float(tiny[1]):.0f} in units of 2^-1074")
    print(f"ifft: every part within the bound of ifft_master; the largest error is "
          f"{float(iratio):.2e} of the bound, on the signal {iworst}")
    print(f"ifft (fft xs): {tcount} signals with M <= 2^970 within the bound of ifft_fft_error; the "
          f"largest error is {float(tratio):.2e} of the bound, on the signal {tworst}")
    print("m   largest ifft error / (u M / n)   largest round-trip error / (u M)")
    for m in sorted(inverse):
        print(f"{m:<3} {float(inverse[m]):>30.3f}   {float(trip.get(m, Fraction(0))):>32.3f}")
    for n in (8, 1024):
        largest = Fraction(0)
        for t in range(n // 2):
            c, s = host.twiddle(n, t)
            (cl, ch), (sl, sh) = factor(t, n)
            for v, lo, hi in ((c, cl, ch), (s, sl, sh)):
                w = Fraction(v) * 2**SCALE
                largest = max(largest, max(w - lo, hi - w) / 2**SCALE)
        print(f"the table's factors for n = {n}: largest error {float(largest * 2**53):.2f} u, "
              f"against 15 u of twiddle_half")
        if largest > 15 * U:
            raise ValueError(f"twiddle error exceeds 15 u at n = {n}")
    rejected = [[], [1.0], [1.0, 2.0, 3.0], [0.5] * 6, [0.5] * 10, [0.5] * 24, [0.25] * 9]
    for parts in rejected:
        for name in ("fft", "ifft"):
            if host.call(host.fft, name, parts) != []:
                print(f"FAIL: {name} of an array of {len(parts)} floats gave a nonempty result")
                failures += 1
    print(f"{len(rejected)} arrays of lengths other than 2 * 2^m give the empty array from fft and "
          f"ifft")
    nan, inf = float("nan"), float("inf")
    nonfinite = []
    for m in (0, 2, 5):
        n = 2**m
        for v in (nan, inf, -inf):
            for pos in sorted({0, n, 2 * n - 1}):
                parts = [0.5] * (2 * n)
                parts[pos] = v
                nonfinite.append(parts)
    above = [[2.0**997] * 7 + [2.0**997 + 2.0**945],
             [1.7976931348623157e308, 0.0, 1.7976931348623157e308, 0.0],
             [2.0**1000, 0.0, 0.0, 2.0**-1074],
             [-(2.0**990)] * 2**11]
    for parts in above:
        assert sum(abs(Fraction(x)) for x in parts) > 2**1000
    for parts in nonfinite + above:
        for name in ("fft", "ifft"):
            if host.call(host.fft, name, parts) != []:
                print(f"FAIL: {name} of an array of {len(parts)} floats with a nonfinite part or "
                      f"mass above 2^1000 gave a nonempty result")
                failures += 1
    print(f"{len(nonfinite)} arrays with a NaN or an infinity and {len(above)} arrays of mass above "
          f"2^1000 give the empty array from fft and ifft")
    pairs = (("fftBatch", "fft"), ("ifftBatch", "ifft"))
    batches = 0
    for m, b in ((0, 3), (1, 5), (3, 4), (6, 3), (10, 2)):
        n = 2**m
        signal_list = [[dyadic(rng, 0) for _ in range(2 * n)] for _ in range(b)]
        for name, single in pairs:
            expected = [x for sig in signal_list for x in host.call(host.fft, single, sig)]
            got = host.batch(name, n, [x for sig in signal_list for x in sig])
            if [bits(x) for x in got] != [bits(x) for x in expected]:
                print(f"FAIL: {name} with n = {n} and {b} signals differs from {single} of each "
                      f"signal")
                failures += 1
        joined = [x for sig in signal_list for x in sig]
        direct = host.roundtrip(joined, n)
        separate = host.batch("ifftBatch", n, host.batch("fftBatch", n, joined))
        if [bits(x) for x in direct] != [bits(x) for x in separate]:
            raise ValueError(f"direct and reloaded round trips differ at width {n}, rows {b}")
        batches += 1
    for n, length in ((8, 0), (8, 20), (6, 24), (0, 4), (3, 6), (16, 33)):
        accepted = n > 0 and n & (n - 1) == 0 and length % (2 * n) == 0 and length > 0
        for name, _ in pairs:
            got = host.batch(name, n, [0.5] * length)
            if (got != []) if not accepted else len(got) != length:
                print(f"FAIL: {name} with n = {n} and {length} floats")
                failures += 1
    edge = 2.0**997 - 2.0**978
    edge_signal = [edge if i % 3 else -edge for i in range(8)]

    def small() -> list[float]:
        return [dyadic(rng, 0) for _ in range(8)]
    with_nan, with_inf = small(), small()
    with_nan[3], with_inf[7] = nan, -inf
    heavy = [2.0**997] * 7 + [2.0**997 + 2.0**945]
    cases = [("a NaN in signal 1", [small(), with_nan, small()], False),
             ("an infinity in the last signal", [small(), small(), with_inf], False),
             ("signal 2 above the mass bound", [small(), small(), heavy], False),
             ("three signals of mass 2^1000 - 2^981", [edge_signal, edge_signal[::-1],
                                                       edge_signal], True)]
    for label, signal_list, accept in cases:
        for name, single in pairs:
            got = host.batch(name, 4, [x for sig in signal_list for x in sig])
            if accept:
                expected = [x for sig in signal_list for x in host.call(host.fft, single, sig)]
                if not got or [bits(x) for x in got] != [bits(x) for x in expected]:
                    print(f"FAIL: {name} with {label} differs from {single} of each signal")
                    failures += 1
            elif got != []:
                print(f"FAIL: {name} with {label} gave a nonempty result")
                failures += 1
    print(f"for fftBatch and ifftBatch alike: {batches + 1} batches equal fft or ifft of each signal "
          f"bit for bit, the last with a total mass above 2^1000; 6 inputs follow the rule of the "
          f"master theorems on their length, and 3 batches with a nonfinite part or a signal above "
          f"the mass bound give the empty array")
    print("m    fft per call (us)   ifft per call (us)   dft per call (us)   instantiation (us)")
    for m in (4, 6, 8, 10, 12, 14, 16, 18):
        parts = [dyadic(rng, 0) for _ in range(2 * 2**m)]
        tf, init = host.bench(host.fft, "fft", parts, 1)
        ti = host.bench(host.fft, "ifft", parts, 1)[0]
        td = f"{host.bench(host.fourier, 'dft', parts, 1)[0]:>17.1f}" if m <= 12 else f"{'-':>17}"
        print(f"{m:<4} {tf:>17.1f}   {ti:>18.1f}   {td}   {init:>17.1f}")
    print("m    signals   fftBatch per signal (us)   fft per call (us)   ifftBatch per signal (us)"
          "   ifft per call (us)")
    for m, b in ((4, 256), (6, 64), (8, 16), (10, 4)):
        signal_list = [[dyadic(rng, 0) for _ in range(2 * 2**m)] for _ in range(b)]
        flat = [x for sig in signal_list for x in sig]
        tb = host.bench_batch("fftBatch", 2**m, flat, 1) / b
        tf = host.bench(host.fft, "fft", signal_list[0], 1)[0]
        tib = host.bench_batch("ifftBatch", 2**m, flat, 1) / b
        ti = host.bench(host.fft, "ifft", signal_list[0], 1)[0]
        print(f"{m:<4} {b:>7}   {tb:>24.1f}   {tf:>17.1f}   {tib:>25.1f}   {ti:>18.1f}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Host(directory, *sys.argv[1:4]))
