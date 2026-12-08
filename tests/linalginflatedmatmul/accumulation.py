# /// script
# requires-python = ">=3.12"
# ///
"""Whether the sequential accumulation limits the speed of the inflated matrix products.

Times, in the Wasmtime host, the exports of PASSES that tests/linalginflatedmatmul/Accumulation.lean
writes: the magnitude pass and the lower sum rounded to nearest of the entries of intervalMatMul,
and the radius pass of midRadMul, each over all entries of a square product of size n,
in the programs' left-to-right order, unrolled four times in that order, and with four independent
accumulators, and the magnitude pass with every operation rounded to nearest in place of the checked
outward steps; and the full products intervalMatMul of MATMUL, midRadMul of MIDRAD, and the
uncertified matMul of LINALG64 on the same matrices.  Each time is the median of the given number of
calls, process start and module load included, and the time per term is that median minus the
time of the export touch, which reads the same arrays and writes the same output without the loop
over t, divided by n^3.  The options are reps=N (default 5), sizes=N,N (default 256), and cores=C,C
(default: no pinning), which pins the calls with taskset to each listed core in turn.
Usage: uv run tests/linalginflatedmatmul/accumulation.py HOST PASSES MATMUL MIDRAD LINALG64 [options]"""
import random
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

KIND = {"intervalMatMul": "list:i64,array-u64,array-u64,array-u64,array-u64",
        "midRadMul": "list:i64,array-u64,array-u64,array-u64,array-u64"}


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def main():
    host, passes, matmul, midrad, linalg64 = sys.argv[1:6]
    opts = dict(a.split("=", 1) for a in sys.argv[6:])
    reps = int(opts.get("reps", "5"))
    sizes = [int(x) for x in opts.get("sizes", "256").split(",")]
    cores = [int(x) for x in opts["cores"].split(",")] if "cores" in opts else [None]
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        cw = {}
        for name, path in (("passes", passes), ("mm", matmul), ("mr", midrad), ("l64", linalg64)):
            out = str(work / f"{name}.cwasm")
            subprocess.run([host, "compile", path, out], check=True)
            cw[name] = out

        def file(name, xs):
            p = work / f"{name}.bin"
            p.write_bytes(struct.pack(f"<{len(xs)}Q", *map(bits, xs)))
            return f"file-u64:{p}"

        rng = random.Random(7)
        for n in sizes:
            A = [rng.uniform(-10, 10) for _ in range(n * n)]
            c = [rng.uniform(-10, 10) for _ in range(n * n)]
            r = [abs(x) * 2.0**-20 for x in c]
            rA = [abs(x) * 2.0**-20 for x in A]
            fa, fc, fr, fra = file("A", A), file("c", c), file("r", r), file("rA", rA)
            fl = file("lo", [x - y for x, y in zip(c, r)])
            fh = file("hi", [x + y for x, y in zip(c, r)])
            falo = file("Alo", [x - y for x, y in zip(A, rA)])
            fahi = file("Ahi", [x + y for x, y in zip(A, rA)])
            calls = [
                ("touch, no loop", "passes", "touch", [fa, fl, fh]),
                ("intervalMatMul magnitude pass, left to right", "passes", "magSeq", [fa, fl, fh]),
                ("intervalMatMul magnitude pass, unrolled in order",
                 "passes", "magUnroll", [fa, fl, fh]),
                ("intervalMatMul magnitude pass, 4 accumulators",
                 "passes", "magQuad", [fa, fl, fh]),
                ("intervalMatMul magnitude pass, rounded to nearest",
                 "passes", "magNear", [fa, fl, fh]),
                ("intervalMatMul lower sum, left to right", "passes", "sumSeq", [fa, fl, fh]),
                ("intervalMatMul lower sum, unrolled in order",
                 "passes", "sumUnroll", [fa, fl, fh]),
                ("intervalMatMul lower sum, 4 accumulators", "passes", "sumQuad", [fa, fl, fh]),
                ("midRadMul radius pass, left to right", "passes", "radSeq", [fa, fra, fc, fr]),
                ("midRadMul radius pass, 4 accumulators", "passes", "radQuad", [fa, fra, fc, fr]),
                ("intervalMatMul", "mm", "intervalMatMul", [fa, fl, fh]),
                ("midRadMul", "mr", "midRadMul", [falo, fahi, fl, fh]),
                ("matMul, uncertified", "l64", "matMul", [fa, fl]),
            ]
            for core in cores:
                print(f"n = {n}" + (f", core {core}" if core is not None else "") +
                      f": median of {reps} calls, and nanoseconds per term over touch")
                base = None
                for label, mod, ex, args in calls:
                    cmd = ([] if core is None else ["taskset", "-c", str(core)]) + \
                        [host, "call", cw[mod], ex, KIND.get(ex, "array-u64")] + args + [f"i64:{n}"] * 3
                    ts = []
                    for _ in range(reps):
                        t0 = time.perf_counter()
                        subprocess.run(cmd, check=True, capture_output=True)
                        ts.append(time.perf_counter() - t0)
                    med = statistics.median(ts)
                    base = med if base is None else base
                    print(f"  {label:49s} {med:8.4f} s {(med - base) / n**3 * 1e9:7.2f} ns")


main()
