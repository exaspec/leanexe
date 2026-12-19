# /// script
# requires-python = ">=3.12"
# ///
"""The lifted forcing's coefficients and jets, module fourierlift, on a stored parameter vector.

Usage: check.py [--jobs J] [--fault NAME] HOST MODULE COMPANION

COMPANION is a JSON file whose list `params` holds the parameter vector as hexadecimal binary64
strings; the first 52 words are the lifting map's 8 weights, 8 biases, 4x8 row-major weights, and 4
biases.  The default input to make fourierlift is tests/poissonfno/companion.json.

The script calls the exports liftCoeffs, liftJet, and forcingJet of MODULE in the Wasmtime host HOST
and requires:

- liftCoeffs on the whole vector with N = 32, 512, 1024, and 2048 returns status 0 and four arrays
  of 132 finite ordered ends, entry 33c + k + 16 for mode k of channel c;
- each interval, widened by the reference's error estimate, contains the real or imaginary part of
  a reference coefficient: the trapezoid sum of the channel on 2^15 nodes in binary64, which for
  this analytic periodic field differs from the coefficient far below the intervals' widths; the
  sums on 2^14 and 2^15 nodes, whose difference estimates that error, must agree within 1e-12;
- every half-width of channel c lies between M2_c/(3N^2) and M2_c/(3N^2) + 1e-9, where M2_c is
  the lifting estimate sum_j |W_cj| (120 |w_j| + 320 w_j^2) in exact rationals, and its ceilings are
  printed;
- the intervals of the modes k and -k overlap after conjugation, as for a real field;
- liftJet on point cells and on cells of [0, 1] returns status 0 and intervals that contain the
  channels and their first two derivatives at the cell's ends and midpoint, and forcingJet those of
  the forcing;
- invalid input gets status 3: 51 words, a NaN or an infinity among the first 52, and N of 0, 16,
  48, and 2^17; a vector whose estimate M2 overflows and a vector whose affine sums overflow get
  status 1, and for the second the module's liftJet at the node 0 has status 1, the failed step that
  liftCoeffs_failed names.

With --fault NAME the script corrupts the coefficients that it reads, as a wrong program would:
shrink narrows every interval to a quarter of its width, swap exchanges channels 0 and 1, shift
moves every mode by one entry, conj negates the imaginary intervals, and alias removes the term
M2/(3N^2) from both ends.  It succeeds when the checks detect the fault.
"""

import argparse
import concurrent.futures
import json
import math
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

NS = (32, 512, 1024, 2048)
K = 16
M = 2 * K + 1
COEFFS = "list:i64,array-u64,array-u64,array-u64,array-u64"
VEC = "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"
JET = "list:i64,f64,f64,i64,f64,f64,i64,f64,f64"
T = 2 * math.pi


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w % 2 ** 64))[0]


class Host:
    def __init__(self, host: str, module: str, work: Path, jobs: int):
        self.host, self.work, self.jobs = host, work, jobs
        self.module = str(work / "fourierlift.cwasm")
        subprocess.run([host, "compile", module, self.module], check=True)
        self.count = 0

    def file(self, xs) -> str:
        self.count += 1
        p = self.work / f"a{self.count}.bin"
        p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
        return f"file-u64:{p}"

    def command(self, name, kind, args) -> list[str]:
        return [self.host, "call", self.module, name, kind, *args]

    def run(self, commands) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, commands))


# The field in binary64, for the reference coefficients and the jets' tests.

def forcing(x):
    return math.sin(T * x) + math.cos(2 * T * x) / 2, T * (math.cos(T * x) - math.sin(2 * T * x)), \
        -T * T * (math.sin(T * x) + 2 * math.cos(2 * T * x))


def channels(p, x):
    a, a1, a2 = forcing(x)
    out = []
    for c in range(4):
        v, d1, d2 = p[48 + c], 0.0, 0.0
        for j in range(8):
            w, W = p[j], p[16 + 8 * c + j]
            t = math.tanh(w * a + p[8 + j])
            s = 1 - t * t
            v += W * t
            d1 += W * s * w * a1
            d2 += W * (-2 * t * s * (w * a1) ** 2 + s * w * a2)
        out.append((v, d1, d2))
    return out


def reference(p, n):
    vals = [channels(p, j / n) for j in range(n)]
    ref = []
    for c in range(4):
        modes = []
        for k in range(-K, K + 1):
            re = im = 0.0
            for j in range(n):
                th = -2 * math.pi * ((j * k) % n) / n
                re += vals[j][c][0] * math.cos(th)
                im += vals[j][c][0] * math.sin(th)
            modes.append((re / n, im / n))
        ref.append(modes)
    return ref


def estimate(p):
    out = []
    for c in range(4):
        s = Fraction(0)
        for j in range(8):
            w, W = Fraction(p[j]), Fraction(p[16 + 8 * c + j])
            s += abs(W) * (120 * abs(w) + 320 * w * w)
        out.append(s)
    return out


def parse_coeffs(words):
    status, rest = words[0], words[1:]
    if status != 0 or len(rest) != 4 * 4 * M:
        return status, None
    v = [unbits(w) for w in rest]
    n = 4 * M
    return 0, [(v[i], v[n + i], v[2 * n + i], v[3 * n + i]) for i in range(n)]


def corrupt(fault, boxes, n, m2):
    if fault == "shrink":
        return [tuple(x for lo, hi in ((b[0], b[1]), (b[2], b[3]))
                      for x in ((lo + hi) / 2 - (hi - lo) / 8, (lo + hi) / 2 + (hi - lo) / 8))
                for b in boxes]
    if fault == "swap":
        return boxes[M:2 * M] + boxes[:M] + boxes[2 * M:]
    if fault == "shift":
        return [boxes[(i + 1) % len(boxes)] for i in range(len(boxes))]
    if fault == "conj":
        return [(b[0], b[1], -b[3], -b[2]) for b in boxes]
    if fault == "alias":
        out = []
        for i, b in enumerate(boxes):
            a = float(m2[i // M] / (3 * n * n))
            out.append(tuple(x for lo, hi in ((b[0], b[1]), (b[2], b[3]))
                             for x in ((lo + a, hi - a) if lo + a <= hi - a else ((lo + hi) / 2,) * 2)))
        return out
    return boxes


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--fault")
    ap.add_argument("host")
    ap.add_argument("module")
    ap.add_argument("companion")
    args = ap.parse_args()
    p = [float.fromhex(s) for s in json.loads(Path(args.companion).read_text())["params"]]
    bad: list[str] = []

    def fail(msg):
        bad.append(msg)

    m2 = estimate(p)
    print("M2 ceilings:", [math.ceil(x) for x in m2], " values:", [f"{float(x):.4f}" for x in m2])
    ref = reference(p, 2 ** 15)
    ref14 = reference(p, 2 ** 14)
    drift = max(abs(a - b) for c in range(4) for k in range(M) for a, b in zip(ref[c][k], ref14[c][k]))
    print(f"reference drift between 2^14 and 2^15 nodes: {drift:.3e}")
    if drift > 1e-12:
        fail(f"reference drift {drift}")
    delta = 10 * drift + 1e-14

    with tempfile.TemporaryDirectory() as tmp:
        host = Host(args.host, args.module, Path(tmp), args.jobs)
        pf = host.file(p)
        cmds = [host.command("liftCoeffs", COEFFS, [pf, f"i64:{n}"]) for n in NS]
        start = time.perf_counter()
        outs = host.run(cmds)
        print(f"liftCoeffs calls: {time.perf_counter() - start:.2f} s for N = {NS}")
        for n, words in zip(NS, outs):
            status, boxes = parse_coeffs(words)
            if status != 0 or boxes is None:
                fail(f"N={n}: status {status}")
                continue
            if args.fault:
                boxes = corrupt(args.fault, boxes, n, m2)
            widths = []
            for c in range(4):
                r = float(m2[c] / (3 * n * n))
                for k in range(M):
                    rl, rh, il, ih = boxes[M * c + k]
                    if not all(math.isfinite(x) for x in (rl, rh, il, ih)) or rl > rh or il > ih:
                        fail(f"N={n} c={c} k={k - K}: ends {rl} {rh} {il} {ih}")
                        continue
                    zr, zi = ref[c][k]
                    if not (rl - delta <= zr <= rh + delta and il - delta <= zi <= ih + delta):
                        fail(f"N={n} c={c} k={k - K}: reference ({zr}, {zi}) outside "
                             f"[{rl}, {rh}] x [{il}, {ih}]")
                    for lo, hi in ((rl, rh), (il, ih)):
                        h = (hi - lo) / 2
                        widths.append(h)
                        if not (r * (1 - 1e-12) <= h <= r + 1e-9):
                            fail(f"N={n} c={c} k={k - K}: half-width {h} against M2/(3N^2) = {r}")
                for k in range(1, K + 1):
                    a, b = boxes[M * c + K + k], boxes[M * c + K - k]
                    if a[1] < b[0] or b[1] < a[0] or a[3] < -b[3] or -b[2] < a[2]:
                        fail(f"N={n} c={c} k={k}: the intervals of k and -k do not overlap "
                             "after conjugation")
            if widths:
                print(f"N={n}: status 0, half-widths {min(widths):.3e} to {max(widths):.3e}")

        # The jets on cells.
        cells = [(0.0, 0.0), (0.25, 0.25), (0.3, 0.3), (0.0, 0.125), (0.4, 0.45), (0.0, 1.0)]
        cmds = [host.command("liftJet", VEC, [pf, f"f64:{bits(a)}", f"f64:{bits(b)}"])
                for a, b in cells]
        cmds += [host.command("forcingJet", JET, [f"f64:{bits(a)}", f"f64:{bits(b)}"])
                 for a, b in cells]
        outs = host.run(cmds)
        for (a, b), words in zip(cells, outs[:len(cells)]):
            if words[0] != 0 or len(words) != 1 + 24:
                fail(f"liftJet [{a}, {b}]: status {words[0]}")
                continue
            v = [unbits(w) for w in words[1:]]
            for x in (a, (a + b) / 2, b):
                for c, (z, z1, z2) in enumerate(channels(p, x)):
                    for idx, val in enumerate((z, z1, z2)):
                        lo, hi = v[8 * idx + c], v[8 * idx + 4 + c]
                        tol = 1e-12 * (1 + abs(val))
                        if not (lo - tol <= val <= hi + tol):
                            fail(f"liftJet [{a}, {b}] c={c} order {idx}: {val} outside [{lo}, {hi}]")
        for (a, b), words in zip(cells, outs[len(cells):]):
            if words[0] != 0 or words[3] != 0 or words[6] != 0:
                fail(f"forcingJet [{a}, {b}]: statuses {words[0]} {words[3]} {words[6]}")
                continue
            for x in (a, (a + b) / 2, b):
                for idx, val in enumerate(forcing(x)):
                    lo, hi = unbits(words[3 * idx + 1]), unbits(words[3 * idx + 2])
                    tol = 1e-12 * (1 + abs(val))
                    if not (lo - tol <= val <= hi + tol):
                        fail(f"forcingJet [{a}, {b}] order {idx}: {val} outside [{lo}, {hi}]")
        print(f"jets: {len(cells)} cells of liftJet and forcingJet")

        # Invalid input and failed calculations.
        nan, inf = float("nan"), float("inf")
        invalid = [(p[:51], 32), (p[:10] + [nan] + p[11:], 32), (p[:51] + [inf] + p[52:], 32),
                   (p, 0), (p, 16), (p, 48), (p, 2 ** 17)]
        failing = [([1e300] * 8 + p[8:16] + [1e300] * 32 + p[48:], 32),
                   (p[:16] + [1e308] * 32 + p[48:], 32)]
        cmds = [host.command("liftCoeffs", COEFFS, [host.file(q), f"i64:{n}"])
                for q, n in invalid + failing]
        cmds.append(host.command("liftJet", VEC, [host.file(failing[1][0]), f"f64:{bits(0.0)}",
                                                   f"f64:{bits(0.0)}"]))
        outs = host.run(cmds)
        for (q, n), words in zip(invalid, outs[:len(invalid)]):
            if words[0] != 3 or len(words) != 1:
                fail(f"invalid input ({len(q)} words, N={n}): {words[:1]} and {len(words) - 1} words")
        for (q, n), words in zip(failing, outs[len(invalid):len(invalid) + len(failing)]):
            if words[0] != 1 or len(words) != 1:
                fail(f"failing input N={n}: status {words[0]}")
        if outs[-1][0] != 1:
            fail(f"liftJet at the node 0 of the overflowing vector: status {outs[-1][0]}")
        m2big = estimate(failing[0][0])
        if not any(x > Fraction(sys.float_info.max) for x in m2big):
            fail("the first failing vector's estimate M2 does not overflow")
        print(f"statuses: {len(invalid)} invalid inputs, {len(failing)} failed calculations")

    for msg in bad[:40]:
        print("FAIL", msg)
    kinds = {"containment": "outside", "width": "half-width", "symmetry": "overlap",
             "status": "status"}
    counts = {k: sum(1 for m in bad if w in m) for k, w in kinds.items()}
    if args.fault:
        print(f"fault {args.fault}: {len(bad)} violations, " +
              ", ".join(f"{k} {v}" for k, v in counts.items()))
        return 0 if bad else 1
    print(f"{len(bad)} violations")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
