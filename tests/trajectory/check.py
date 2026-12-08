# /// script
# requires-python = ">=3.12"
# ///
"""The trajectory checker against the analytic solutions of its test equations.

Calls the export certify of build/verified/trajectory.wasm in the Wasmtime host on candidates that
a Taylor integrator in exact rationals builds for exponential decay u' = -u, the logistic equation
u' = u - u^2, and the Riccati equation u' = 1 + u^2, each coefficient rounded to the nearest
double.  For every certified segment, at nine points of the segment and for the ends of the
initial interval and a rational inside it, the script encloses the analytic solution in an interval
of rationals narrower than 2^-200, from series of exp, sin, and cos with bounded remainders, and
fails when a point of the enclosure lies farther from the candidate's exact value than the segment's
bound.  It also checks the status conditions: status 1 with no bounds for each kind of malformed
input, status 0 with a bound for every segment, status 2 with fewer, and finite bounds below the
tube radius.  It prints the bounds and the largest enclosed errors as the time horizon, the number
of coefficients, and the radius vary.
Usage: uv run tests/trajectory/check.py HOST MODULE.  Fails on a violated bound or status."""
import math
import struct
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

PREC = 220
DECAY = [0.0, -1.0]
LOGISTIC = [0.0, 1.0, -1.0]
RICCATI = [1.0, 0.0, 1.0]
RAD = 2.0 ** -10


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def down(x: Fraction) -> Fraction:
    return Fraction(math.floor(x * 2**PREC), 2**PREC)


def up(x: Fraction) -> Fraction:
    return Fraction(math.ceil(x * 2**PREC), 2**PREC)


class Host:
    """Calls of certify in the host's call mode on the module compiled once to MODULE.cwasm."""

    def __init__(self, host: str, module: str):
        self.host, self.module = host, str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)
        self.seconds = 0.0

    def certify(self, f, c, n, h, lo, hi, rad):
        args = ["array-u64:" + ",".join(str(bits(x)) for x in f),
                "array-u64:" + ",".join(str(bits(x)) for x in c), f"i64:{n}"]
        args += [f"f64:{bits(x)}" for x in (h, lo, hi, rad)]
        start = time.perf_counter()
        out = subprocess.run([self.host, "call", self.module, "certify", "list:i64,array-u64"] + args,
                             capture_output=True, text=True, check=True).stdout.split("\n")
        self.seconds = max(self.seconds, time.perf_counter() - start)
        words = [int(w) for w in out[1].strip("[]").split(", ") if w]
        return int(out[0]), [unbits(w) for w in words]


# Candidates from a Taylor integrator in exact rationals.

def mul_trunc(a, b, m):
    return [sum((a[i] * b[j - i] for i in range(j + 1) if i < len(a) and j - i < len(b)),
                Fraction(0)) for j in range(m)]


def compose_trunc(f, p, m):
    q = [Fraction(0)] * m
    for fi in reversed(f):
        q = mul_trunc(q, p, m)
        if m:
            q[0] += fi
    return q


def taylor(f, y, n):
    a = [y]
    for j in range(n - 1):
        a.append(compose_trunc(f, a, j + 1)[j] / (j + 1))
    return a


def evaluate(coeffs, s):
    v = Fraction(0)
    for c in reversed(coeffs):
        v = v * s + Fraction(c)
    return v


def candidate(field, u0, h, n, segments):
    f = [Fraction(x) for x in field]
    y, c = Fraction(u0), []
    for _ in range(segments):
        a = [float(x) for x in taylor(f, y, n)]
        c += a
        y = Fraction(float(evaluate(a, Fraction(h))))
    return c


# Enclosures of the analytic solutions.

def exp_bounds(x: Fraction):
    """An interval of rationals that holds exp(x): the series at x / 2^m with |x / 2^m| <= 1/2,
    whose remainder after N terms is at most 2 |y|^N / N!, then m squarings."""
    m = 0
    while abs(x) / 2**m > Fraction(1, 2):
        m += 1
    y = x / 2**m
    total, term, n = Fraction(0), Fraction(1), 0
    while n < 60:
        total += term
        n += 1
        term = term * y / n
    rem = 2 * abs(term)
    lo, hi = down(total - rem), up(total + rem)
    for _ in range(m):
        lo, hi = down(lo * lo), up(hi * hi)
    return lo, hi


def sin_cos_bounds(x: Fraction):
    """Intervals of sin x and cos x for 0 <= x <= 2 from alternating series whose terms decrease
    after the first, so that the first omitted term bounds the remainder."""
    s, c, ts, tc = Fraction(0), Fraction(0), x, Fraction(1)
    for k in range(40):
        s += ts
        c += tc
        ts = -ts * x * x / ((2 * k + 2) * (2 * k + 3))
        tc = -tc * x * x / ((2 * k + 1) * (2 * k + 2))
    return (down(s - abs(ts)), up(s + abs(ts))), (down(c - abs(tc)), up(c + abs(tc)))


def decay_bounds(u0: Fraction, t: Fraction):
    lo, hi = exp_bounds(-t)
    return tuple(sorted((u0 * lo, u0 * hi)))


def logistic_bounds(u0: Fraction, t: Fraction):
    lo, hi = exp_bounds(-t)
    ends = [u0 / (u0 + (1 - u0) * e) for e in (lo, hi)]
    return min(ends), max(ends)


def riccati_bounds(u0: Fraction, t: Fraction):
    assert u0 == 0
    (s0, s1), (c0, c1) = sin_cos_bounds(t)
    assert c0 > 0 and s0 >= 0
    return s0 / c1, s1 / c0


SOLUTION = {"decay": decay_bounds, "logistic": logistic_bounds, "riccati": riccati_bounds}
FIELD = {"decay": DECAY, "logistic": LOGISTIC, "riccati": RICCATI}

failures = []


def check_run(host, name, u0, starts, h, n, segments, rad=RAD):
    """Certifies the candidate from u0 and checks every certified segment against the analytic
    solutions from each rational of starts.  Returns the status, the bounds, and the largest
    enclosed error on each certified segment."""
    lo, hi = float(min(starts)), float(max(starts))
    c = candidate(FIELD[name], u0, h, n, segments)
    status, E = host.certify(FIELD[name], c, n, h, lo, hi, rad)
    tag = f"{name} u0={u0} h={h} n={n} S={segments} rad={rad}"
    if status not in (0, 2):
        failures.append(f"{tag}: status {status}")
    if (status == 0) != (len(E) == segments) or len(E) > segments:
        failures.append(f"{tag}: status {status} with {len(E)} bounds")
    errors = []
    hq = Fraction(h)
    for k, e in enumerate(E):
        if not (math.isfinite(e) and e < rad):
            failures.append(f"{tag}: bound {k} is {e}")
            continue
        seg = c[k * n:(k + 1) * n]
        worst = Fraction(0)
        for j in range(9):
            s = hq * j / 8
            p = evaluate(seg, s)
            for x in starts:
                a, b = SOLUTION[name](Fraction(x), k * hq + s)
                far = max(abs(a - p), abs(b - p))
                if far > Fraction(e):
                    failures.append(f"{tag}: segment {k} at s={float(s)}: error {float(far)} > {e}")
                worst = max(worst, abs((a + b) / 2 - p))
        errors.append(worst)
    return status, E, errors


def ratio(e, worst):
    return f"{e / float(worst):.3g}" if worst else "inf"


def main():
    host = Host(sys.argv[1], sys.argv[2])

    print("Horizon: logistic from 1/8 and decay from 1, h = 1/4, 12 coefficients, radius 2^-10")
    print(f"{'equation':<9} {'T':>4} {'status':>6} {'certified':>9} {'last bound':>11} "
          f"{'largest error':>13} {'ratio':>9}")
    for name, u0 in (("logistic", 0.125), ("decay", 1.0)):
        for segments in (4, 8, 16, 32, 64):
            status, E, errors = check_run(host, name, u0, [Fraction(u0)], 0.25, 12, segments)
            print(f"{name:<9} {segments / 4:>4g} {status:>6} {len(E):>9} {E[-1]:>11.3g} "
                  f"{float(errors[-1]):>13.3g} {ratio(E[-1], errors[-1]):>9}")

    print("\nRiccati u' = 1 + u^2 from 0 (pole at pi/2), h = 1/8, 12 coefficients, radius 2^-10")
    status, E, errors = check_run(host, "riccati", 0.0, [Fraction(0)], 0.125, 12, 12)
    for k, (e, w) in enumerate(zip(E, errors)):
        print(f"  segment {k:>2} t <= {(k + 1) / 8:<6} bound {e:.3g}  largest error {float(w):.3g}")
    print(f"  status {status}: certified up to t = {len(E) / 8}")
    if status != 2:
        failures.append("riccati near its pole: expected status 2")
    for rad in (1.0, 64.0):
        status, E, errors = check_run(host, "riccati", 0.0, [Fraction(0)], 0.125, 12, 12, rad)
        print(f"  radius {rad:g}: status {status}, {len(E)} segments, bounds "
              + ", ".join(f"{e:.3g}" for e in E[-2:]))

    print("\nCoefficients: logistic from 1/8 to T = 2, h = 1/4")
    for n in (4, 6, 8, 10, 12, 16):
        status, E, errors = check_run(host, "logistic", 0.125, [Fraction(1, 8)], 0.25, n, 8)
        last = f"{E[-1]:.3g}" if E else "-"
        largest = f"{float(errors[-1]):.3g}" if errors else "-"
        print(f"  n = {n:>2}: status {status}, {len(E)} segments, last bound {last}, "
              f"largest error {largest}")

    print("\nRadius: logistic from 1/8 to T = 16, h = 1/4, 12 coefficients")
    for e in (10, 20, 30, 40):
        status, E, _ = check_run(host, "logistic", 0.125, [Fraction(1, 8)], 0.25, 12, 64, 2.0 ** -e)
        print(f"  radius 2^-{e}: status {status}, {len(E)} of 64 segments certified")

    print("\nInitial interval: the doubles around 1/10, logistic to T = 2")
    tenth = 0.1
    lo, hi = unbits(bits(tenth) - 1), unbits(bits(tenth) + 1)
    status, E, errors = check_run(host, "logistic", tenth,
                                  [Fraction(lo), Fraction(hi), Fraction(1, 10)], 0.25, 12, 8)
    print(f"  status {status}, last bound {E[-1]:.3g}, largest error {float(max(errors)):.3g}")

    print("\nStatus conditions")
    c = candidate(LOGISTIC, 0.125, 0.25, 12, 2)
    nan, inf = math.nan, math.inf
    bad = {
        "n = 0": (LOGISTIC, c, 0, 0.25, 0.125, 0.125, RAD),
        "empty candidate": (LOGISTIC, [], 12, 0.25, 0.125, 0.125, RAD),
        "length not a multiple of n": (LOGISTIC, c[:13], 12, 0.25, 0.125, 0.125, RAD),
        "NaN in the field": ([0.0, nan, -1.0], c, 12, 0.25, 0.125, 0.125, RAD),
        "infinity in the candidate": (LOGISTIC, c[:5] + [inf] + c[6:], 12, 0.25, 0.125, 0.125, RAD),
        "h = 0": (LOGISTIC, c, 12, 0.0, 0.125, 0.125, RAD),
        "h = -0": (LOGISTIC, c, 12, -0.0, 0.125, 0.125, RAD),
        "h < 0": (LOGISTIC, c, 12, -0.25, 0.125, 0.125, RAD),
        "h NaN": (LOGISTIC, c, 12, nan, 0.125, 0.125, RAD),
        "h infinite": (LOGISTIC, c, 12, inf, 0.125, 0.125, RAD),
        "lo NaN": (LOGISTIC, c, 12, 0.25, nan, 0.125, RAD),
        "hi infinite": (LOGISTIC, c, 12, 0.25, 0.125, inf, RAD),
        "lo > hi": (LOGISTIC, c, 12, 0.25, 0.2, 0.1, RAD),
        "radius 0": (LOGISTIC, c, 12, 0.25, 0.125, 0.125, 0.0),
        "radius < 0": (LOGISTIC, c, 12, 0.25, 0.125, 0.125, -RAD),
        "radius infinite": (LOGISTIC, c, 12, 0.25, 0.125, 0.125, inf),
    }
    for label, args in bad.items():
        status, E = host.certify(*args)
        ok = status == 1 and E == []
        print(f"  {label:<28} status {status} {'' if ok else 'FAILED'}")
        if not ok:
            failures.append(f"{label}: status {status} with {len(E)} bounds")
    valid = {
        "field 0, constant candidate": ([], [2.0] * 3, 1, 1.0, 2.0, 2.0, RAD, (0, 3)),
        "subnormal radius": (LOGISTIC, c, 12, 0.25, 0.125, 0.125, 5e-324, (2, 0)),
        "overflowing field": ([0.0, 1e300, -1e300], c, 12, 0.25, 0.125, 0.125, RAD, (2, 0)),
        "constant segments for decay": (DECAY, [1.0] * 4, 1, 0.5, 1.0, 1.0, RAD, (2, 0)),
    }
    for label, (*args, (want, count)) in valid.items():
        status, E = host.certify(*args)
        ok = status == want and len(E) == count and all(math.isfinite(e) and e < args[-1] for e in E)
        print(f"  {label:<28} status {status}, {len(E)} bounds {'' if ok else 'FAILED'}")
        if not ok:
            failures.append(f"{label}: status {status} with {len(E)} bounds")

    print(f"\nLongest call, compiled module: {host.seconds:.3f} s")
    for f in failures:
        print("FAILED", f)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
