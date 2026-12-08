# /// script
# requires-python = ">=3.12"
# ///
"""The positivity check against the exact rational values of its fields.

Calls the export check of build/verified/positivity.wasm in the Wasmtime host and evaluates each
field exactly, in rationals, from the binary64 values of its coefficients.  For status 3 the
script fails unless the witness is a point of a patch at which the field lies below the threshold.
For status 0 it fails unless L lies at or above the threshold and at or below the field's least
value over every patch: the exact least value for the separable quadratics, which take it at the
vertex of each variable clipped to the side, and the least value at the points of a grid of each
patch for the other fields, a test that can refute a bound but not prove it.  The examples are
the quadratic (x - 0.3)^2 + (y - 0.6)^2 + m on the unit square for several margins m, as one
patch and as four; the same field with m = -0.002, positive at every node of the grid of side 1/8
and negative between them; the trajectory checker's Taylor candidates for the logistic equation
and for exponential decay, one of whose lines falls below zero; fields with random coefficients;
and malformed inputs, which must return status 1 and zeros.  The script prints L and its distance
from the least value as the number of cells grows.
Usage: uv run tests/positivity/check.py HOST MODULE.  Fails on an unsound result, a status other
than the one stated for its example, or a violated status condition."""
import importlib.util
import math
import random
import struct
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
KIND = "list:i64,f64,i64,f64,f64"
failures = []


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


traj = load("trajectory_check", "tests/trajectory/check.py")


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


class Host:
    """Calls of check in the host's call mode on the module compiled once to MODULE.cwasm."""

    def __init__(self, host: str, module: str):
        self.host, self.module = host, str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)
        self.seconds = 0.0

    def check(self, c, nx, ny, hx, hy, K, delta):
        args = ["array-u64:" + ",".join(str(bits(x)) for x in c), f"i64:{nx}", f"i64:{ny}",
                f"f64:{bits(hx)}", f"f64:{bits(hy)}", f"i64:{K}", f"f64:{bits(delta)}"]
        start = time.perf_counter()
        out = subprocess.run([self.host, "call", self.module, "check", KIND] + args,
                             capture_output=True, text=True, check=True).stdout.split()
        self.seconds = max(self.seconds, time.perf_counter() - start)
        w = [int(x) for x in out]
        return w[0], unbits(w[1]), w[2], unbits(w[3]), unbits(w[4])


# Fields.

def quad(m, x0, y0):
    """The coefficients of s^i r^j, row i after row, of (x - 0.3)^2 + (y - 0.6)^2 + m with
    x = x0 + s and y = y0 + r, computed in binary64 as the Lean cases compute them."""
    a, b = x0 - 0.3, y0 - 0.6
    return [a * a + b * b + m, 2.0 * b, 1.0, 2.0 * a, 0.0, 0.0, 1.0, 0.0, 0.0]


def quad4(m):
    """The four patches of side 1/2 of the unit square."""
    return quad(m, 0.0, 0.0) + quad(m, 0.0, 0.5) + quad(m, 0.5, 0.0) + quad(m, 0.5, 0.5)


def value(c, nx, ny, k, s, r):
    """The field of patch k at (s, r), exactly."""
    total = Fraction(0)
    for i in reversed(range(nx)):
        row = Fraction(0)
        for j in reversed(range(ny)):
            row = row * r + Fraction(c[k * nx * ny + i * ny + j])
        total = total * s + row
    return total


def separable_least(c, nx, ny, k, hx, hy):
    """The least value over [0, hx] x [0, hy] of a patch a + b r + c r^2 + d s + e s^2 with c and
    e positive, at the clipped vertices; None for any other patch."""
    if nx != 3 or ny != 3:
        return None
    q = [Fraction(x) for x in c[9 * k:9 * k + 9]]
    if any(q[t] != 0 for t in (4, 5, 7, 8)) or q[2] <= 0 or q[6] <= 0:
        return None
    vs = min(max(-q[3] / (2 * q[6]), Fraction(0)), Fraction(hx))
    vr = min(max(-q[1] / (2 * q[2]), Fraction(0)), Fraction(hy))
    return value(c, nx, ny, k, vs, vr)


def least(c, nx, ny, hx, hy, samples=16):
    """The field's least value over every patch and whether it is exact: exact for separable
    quadratics, and otherwise the least value at the points of a grid of each patch."""
    patches = len(c) // (nx * ny)
    exact = [separable_least(c, nx, ny, k, hx, hy) for k in range(patches)]
    if all(e is not None for e in exact):
        return min(exact), True
    ss = [Fraction(hx) * i / samples for i in range(samples + 1)]
    rs = [Fraction(hy) * j / samples for j in range(samples + 1)] if ny > 1 else [Fraction(0)]
    return min(value(c, nx, ny, k, s, r) for k in range(patches) for s in ss for r in rs), False


def verify(label, c, nx, ny, hx, hy, K, delta, result, expect=None):
    """The claim of check_master for a valid input, and the stated status of an example."""
    status, L, k, s, r = result
    problems = []
    if status not in (0, 2, 3):
        problems.append(f"status {status} for a valid input")
    if expect is not None and status != expect:
        problems.append(f"status {status}, expected {expect}")
    patches = len(c) // (nx * ny)
    lo = None
    if status == 0:
        lo = least(c, nx, ny, hx, hy)
        if not math.isfinite(L) or Fraction(L) < Fraction(delta):
            problems.append(f"L = {L!r} below delta = {delta!r}")
        elif Fraction(L) > lo[0]:
            problems.append(f"L = {L!r} above the field's value {float(lo[0])!r}")
    if status == 3:
        if not (0 <= k < patches and math.isfinite(s) and math.isfinite(r) and 0 <= s <= hx
                and 0 <= r <= hy):
            problems.append(f"witness ({k}, {s!r}, {r!r}) outside the patches")
        elif value(c, nx, ny, k, Fraction(s), Fraction(r)) >= Fraction(delta):
            problems.append(f"field at the witness ({k}, {s!r}, {r!r}) not below delta")
    failures.extend(f"{label}: {p}" for p in problems)
    return lo


def example(host, label, c, nx, ny, hx, hy, K, delta, expect):
    result = host.check(c, nx, ny, hx, hy, K, delta)
    lo = verify(label, c, nx, ny, hx, hy, K, delta, result, expect)
    status, L, k, s, r = result
    if status == 3:
        w = value(c, nx, ny, k, Fraction(s), Fraction(r))
        detail = f"witness patch {k} at ({s:.6g}, {r:.6g}), field {float(w):.6g}"
    elif status == 0:
        detail = f"L = {L:.6g}, least value {float(lo[0]):.6g}{'' if lo[1] else ' at the samples'}"
    else:
        detail = ""
    print(f"  {label:<44} K {K:>4}  delta {delta:>6g}  status {status}  {detail}")
    return result


def main():
    host = Host(sys.argv[1], sys.argv[2])

    print("Quadratic fields (x - 0.3)^2 + (y - 0.6)^2 + m on the unit square")
    example(host, "m = 0.1", quad(0.1, 0.0, 0.0), 3, 3, 1.0, 1.0, 16, 0.0, 0)
    example(host, "m = 0.1, delta = 0.05", quad(0.1, 0.0, 0.0), 3, 3, 1.0, 1.0, 64, 0.05, 0)
    example(host, "m = 0.01, too few cells", quad(0.01, 0.0, 0.0), 3, 3, 1.0, 1.0, 64, 0.0, 2)
    example(host, "m = 0.01", quad(0.01, 0.0, 0.0), 3, 3, 1.0, 1.0, 128, 0.0, 0)
    example(host, "m = 0: no margin", quad(0.0, 0.0, 0.0), 3, 3, 1.0, 1.0, 64, 0.0, 2)
    example(host, "m = -0.01", quad(-0.01, 0.0, 0.0), 3, 3, 1.0, 1.0, 8, 0.0, 3)
    example(host, "m = -0.01, delta = -1", quad(-0.01, 0.0, 0.0), 3, 3, 1.0, 1.0, 16, -1.0, 0)
    example(host, "four patches, m = 0.1", quad4(0.1), 3, 3, 0.5, 0.5, 8, 0.0, 0)
    example(host, "four patches, m = -0.01", quad4(-0.01), 3, 3, 0.5, 0.5, 8, 0.0, 3)

    print("\nA field positive at the nodes of a grid and negative between them, m = -0.002")
    c = quad(-0.002, 0.0, 0.0)
    nodes = min(value(c, 3, 3, 0, Fraction(i, 8), Fraction(j, 8))
                for i in range(9) for j in range(9))
    exact, _ = least(c, 3, 3, 1.0, 1.0)
    print(f"  least value at the nodes of side 1/8 {float(nodes):.6g}, least value {float(exact):.6g}")
    if not (nodes > 0 > exact):
        failures.append("grid example: the field is not positive at the nodes and negative between")
    example(host, "cells of side 1/8: corners are the nodes", c, 3, 3, 1.0, 1.0, 8, 0.0, 2)
    example(host, "cells of side 1/16", c, 3, 3, 1.0, 1.0, 16, 0.0, 3)

    print("\nThe certified bound as the cells shrink, m = 0.01, delta = 0")
    c = quad(0.01, 0.0, 0.0)
    exact, _ = least(c, 3, 3, 1.0, 1.0)
    print(f"  {'K':>5} {'status':>6} {'L':>12} {'least - L':>12} {'K (least - L)':>14}")
    for K in (32, 64, 96, 128, 256, 512):
        result = host.check(c, 3, 3, 1.0, 1.0, K, 0.0)
        verify(f"m = 0.01, K = {K}", c, 3, 3, 1.0, 1.0, K, 0.0, result, 2 if K <= 64 else 0)
        status, L = result[0], result[1]
        if status == 0:
            gap = float(exact - Fraction(L))
            print(f"  {K:>5} {status:>6} {L:>12.6g} {gap:>12.6g} {K * gap:>14.6g}")
        else:
            print(f"  {K:>5} {status:>6}")

    print("\nTaylor candidates of the trajectory checker, one coefficient to a row")
    logistic = traj.candidate(traj.LOGISTIC, 0.125, 0.25, 12, 8)
    example(host, "logistic from 1/8, 8 segments of 1/4", logistic, 12, 1, 0.25, 1.0, 4, 0.1, 0)
    decay = traj.candidate(traj.DECAY, 1.0, 0.5, 8, 8)
    example(host, "decay from 1, 8 segments of 1/2", decay, 8, 1, 0.5, 1.0, 8, 0.01, 0)
    line = traj.candidate(traj.DECAY, 1.0, 2.0, 2, 2)
    example(host, "decay from 1, lines over segments of 2", line, 2, 1, 2.0, 1.0, 4, 0.0, 3)

    print("\nFields with random coefficients")
    rng = random.Random(20)
    counts = {0: 0, 2: 0, 3: 0}
    for t in range(60):
        nx, ny, patches = rng.randint(1, 4), rng.randint(1, 4), rng.randint(1, 3)
        c = [rng.uniform(-1.0, 1.0) for _ in range(nx * ny * patches)]
        for k in range(patches):
            c[k * nx * ny] += rng.uniform(0.0, 3.0)
        hx, hy = rng.choice((0.3, 0.5, 1.0, 1.5)), rng.choice((0.3, 0.5, 1.0, 1.5))
        K, delta = rng.choice((1, 2, 4, 8, 16)), rng.choice((0.0, 0.1, -0.5))
        result = host.check(c, nx, ny, hx, hy, K, delta)
        verify(f"random field {t}", c, nx, ny, hx, hy, K, delta, result)
        counts[result[0]] = counts.get(result[0], 0) + 1
    print("  statuses " + ", ".join(f"{s}: {n}" for s, n in sorted(counts.items())))

    print("\nStatus conditions")
    q = quad(0.1, 0.0, 0.0)
    bad = {
        "nx = 0": (q, 0, 3, 1.0, 1.0, 4, 0.0),
        "ny = 0": (q, 3, 0, 1.0, 1.0, 4, 0.0),
        "nx = 2^16 + 1": (q, 65537, 1, 1.0, 1.0, 4, 0.0),
        "empty c": ([], 3, 3, 1.0, 1.0, 4, 0.0),
        "length not a multiple": (q[:8], 3, 3, 1.0, 1.0, 4, 0.0),
        "NaN coefficient": (q[:4] + [math.nan] + q[5:], 3, 3, 1.0, 1.0, 4, 0.0),
        "infinite coefficient": ([math.inf] + q[1:], 3, 3, 1.0, 1.0, 4, 0.0),
        "hx = 0": (q, 3, 3, 0.0, 1.0, 4, 0.0),
        "hx = -0": (q, 3, 3, -0.0, 1.0, 4, 0.0),
        "hx negative": (q, 3, 3, -1.0, 1.0, 4, 0.0),
        "hx NaN": (q, 3, 3, math.nan, 1.0, 4, 0.0),
        "hy infinite": (q, 3, 3, 1.0, math.inf, 4, 0.0),
        "K = 0": (q, 3, 3, 1.0, 1.0, 0, 0.0),
        "K = 2^16 + 1": (q, 3, 3, 1.0, 1.0, 65537, 0.0),
        "delta NaN": (q, 3, 3, 1.0, 1.0, 4, math.nan),
        "delta infinite": (q, 3, 3, 1.0, 1.0, 4, -math.inf),
    }
    for label, args in bad.items():
        result = host.check(*args)
        ok = result[0] == 1 and all(bits(x) == 0 for x in (result[1], result[3], result[4])) \
            and result[2] == 0
        print(f"  {label:<24} status {result[0]}{'' if ok else ' FAILED'}")
        if not ok:
            failures.append(f"{label}: {result}")
    example(host, "subnormal side hx = 2^-1074", q, 3, 3, 5e-324, 1.0, 16, 0.0, 0)
    example(host, "constant 1/4, delta = 1/4", [0.25], 1, 1, 1.0, 1.0, 1, 0.25, 0)
    example(host, "constant 1/4, delta the next double", [0.25], 1, 1, 1.0, 1.0, 1,
            math.nextafter(0.25, math.inf), 3)
    example(host, "constant -0, delta = 0", [-0.0], 1, 1, 1.0, 1.0, 2, 0.0, 0)
    example(host, "constant 0, delta = 2^-1074", [0.0], 1, 1, 1.0, 1.0, 2, 5e-324, 3)
    signed = [-0.0 if x == 0.0 else x for x in q]
    if host.check(signed, 3, 3, 1.0, 1.0, 16, 0.0) != host.check(q, 3, 3, 1.0, 1.0, 16, 0.0):
        failures.append("negative zeros in the coefficients change the result")
    print("  negative zeros in place of the zero coefficients give the same result")
    example(host, "overflowing field", [1e300] * 9, 3, 3, 1e10, 1e10, 2, 0.0, 2)

    print(f"\nLongest call {host.seconds:.2f} s")
    if failures:
        print("\nFailures:")
        for f in failures:
            print("  " + f)
        sys.exit(1)
    print("All results meet the claim of check_master and the stated statuses.")


if __name__ == "__main__":
    main()
