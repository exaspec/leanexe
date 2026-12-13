# /// script
# requires-python = ">=3.12"
# ///
"""The line rating forecast: the forecast gate and the rating of the line rating demo in Wasmtime.

The forecast model is the heat balance of a Drake conductor in the demo's units, temperatures in
cK and time in s, with the parameters of tests/linerating/ieee738.py: a resistance linear through
its 25 C and 75 C values, convective cooling h_c (T - T_a) with h_c the least ratio of the
script's convective cooling to the temperature difference over conductor temperatures from 45 C
to 100 C, scaled by the demo's margin, radiative cooling s (T^4 - T_a^4), a current of 1,000 A,
900 W/m^2 of sun on the absorptivity times diameter of the demo's table, 40 C air, a
perpendicular wind of 0.61 m/s, and the demo's lower bound of the heat capacity, 1,300 J/(m K).  With these values as
bounds, the heating less the cooling is at most C F(T) for
F(T) = (I^2 R(T) + q_s - h_c (T - T_a) - s (T^4 - T_a^4)) / C, a quartic whose exact coefficients
EXACT the script rounds upward to the binary64 words FIELD, so that the polynomial of FIELD is at
least F at every absolute temperature.  It compares FIELD with the words that
tests/TestSupport/Modules/LineRatingForecast.lean holds.

For each case the script builds a candidate with the Taylor integrator in exact rationals of
tests/trajectory/check.py, calls the export gate of build/verified/lineratingforecast.wasm with the
snapshot's temperature bound, and calls rate of build/verified/linerating.wasm on the snapshot of
the demo's summer example with that bound.  The composed decision accepts when the gate returns
status 0 and the rating is accepted.  It compares the gate's bound B with a reference solution of
the model from the ends of the start interval, a Taylor integration in rationals rounded to
2^-220 at each step, of 24 terms per step of 15 s, whose error it estimates by halving the step.
The reference is no enclosure: the theorem gate_master states the bound, and the comparison
measures its width.  The script fails when a bound lies below a reference value by more than the
reference's estimated error, when a status differs from the one stated for its case, or when the
status conditions fail on malformed inputs.
Usage: uv run tests/lineratingforecast/check.py HOST FORECAST_MODULE RATING_MODULE."""
import importlib.util
import math
import struct
import subprocess
import sys
from enum import IntEnum
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


class ForecastStatus(IntEnum):
    CERTIFIED = 0
    INVALID = 1
    INCONCLUSIVE = 2
    ABOVE_THRESHOLD = 3


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ieee = load("ieee738", "tests/linerating/ieee738.py")
traj = load("trajectory_check", "tests/trajectory/check.py")

# The model, in the demo's units.
C = 1300.0e9 / 100                     # nJ/(m cK), the demo's lower bound of the heat capacity
CURRENT = 1000.0                       # A
T_AIR = 31315.0                        # cK, 40 C
SOLAR = 1000 * 22512 * 900.0           # nW/m: 1,000 nW/m per um of alpha D per W/m^2
R25 = ieee.R25 * 1e9                   # nOhm/m
R75 = ieee.R75 * 1e9
R1 = (R75 - R25) / 5000.0              # nOhm/(m cK)
R0 = R25 - R1 * 29815.0
# The least ratio of the standard's convective cooling to the temperature difference, over
# conductor temperatures from 45 C to 100 C in steps of 0.01 K, scaled by the demo's margin.
H_C = ieee.MARGIN * min(ieee.convection(40.0 + k / 100, 40.0, 0.61, 1.0) / (k / 100)
                        for k in range(500, 6001)) * 1e9 / 100      # nW/(m cK)
SIGMA = 17.8 * ieee.D * ieee.EMISSIVITY * 1e9 / 1e16            # nW/(m cK^4)


def upward(q: Fraction) -> float:
    """The least double at or above q."""
    x = float(q)
    return x if Fraction(x) >= q else math.nextafter(x, math.inf)


EXACT = [(Fraction(CURRENT)**2 * Fraction(R0) + Fraction(SOLAR) + Fraction(H_C) * Fraction(T_AIR)
          + Fraction(SIGMA) * Fraction(T_AIR)**4) / Fraction(C),
         (Fraction(CURRENT)**2 * Fraction(R1) - Fraction(H_C)) / Fraction(C), Fraction(0),
         Fraction(0), -Fraction(SIGMA) / Fraction(C)]
FIELD = [upward(q) for q in EXACT]
FIELD_WORDS = [4630259922852790319, 13784029660436487430, 0, 0, 13568340877883533384]

T_MAX = 37315
START = 33315.0                         # cK, 60 C
STEP = 60.0                             # s
COEFFS = 10
RAD = 1000.0                            # cK
SNAPSHOT = [3, 1800000000, T_MAX, 30815, 31315, 61, 1000, 0, 3600, 4]
RATE_STATUS = ieee.RATE_STATUS


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def celsius(t_ck) -> float:
    return (float(t_ck) - 27315) / 100


class Host:
    def __init__(self, host, forecast, rating):
        self.host = host
        self.modules = {}
        for name, module in (("forecast", forecast), ("rating", rating)):
            compiled = str(Path(module).with_suffix(".cwasm"))
            subprocess.run([host, "compile", module, compiled], check=True)
            self.modules[name] = compiled

    def run(self, module, export, kind, args):
        out = subprocess.run([self.host, "call", self.modules[module], export, kind] + args,
                             capture_output=True, text=True, check=True).stdout.split()
        return [int(w) for w in out]

    def gate(self, f, c, n, h, lo, hi, rad, th):
        args = ["array-u64:" + ",".join(str(bits(x)) for x in f),
                "array-u64:" + ",".join(str(bits(x)) for x in c), f"i64:{n}"]
        args += [f"f64:{bits(x)}" for x in (h, lo, hi, rad)] + [f"i64:{th}"]
        status, b = self.run("forecast", "gate", "list:i64,f64", args)
        return ForecastStatus(status), unbits(b)

    def rate(self, words):
        status, rating, expiry = self.run("rating", "rate", "list:i64,i64,i64",
                                          ["array-u64:" + ",".join(str(w) for w in words)])
        return RATE_STATUS[status], rating


def round220(x: Fraction) -> Fraction:
    return Fraction(round(x * 2**220), 2**220)


def series(f, y: Fraction, terms: int) -> list[Fraction]:
    """The first `terms` Taylor coefficients of the solution of u' = F(u) from y, with the powers
    of the series by Cauchy products, each coefficient rounded to 2^-220."""
    u = [y]
    powers = [[Fraction(1)], [y]] + [[y**k] for k in range(2, len(f))]
    for j in range(terms - 1):
        if j > 0:
            for k in range(2, len(f)):
                powers[k].append(round220(sum(powers[k - 1][i] * u[j - i] for i in range(j + 1))))
        fj = sum(f[k] * powers[k][j] for k in range(len(f)))
        u.append(round220(fj / (j + 1)))
        powers[1].append(u[-1])
        powers[0].append(Fraction(0))
    return u


def reference(x0: Fraction, seconds: float, step: Fraction, terms: int) -> Fraction:
    """The model's solution from x0 after `seconds`, by Taylor steps of `terms` terms."""
    f = [Fraction(x) for x in FIELD]
    y = x0
    for _ in range(round(Fraction(seconds) / step)):
        a = series(f, y, terms)
        y = round220(traj.evaluate(a, step))
    return y


failures = []


def case(host, label, half, minutes, th, rad, want, origin=START, lo=None, hi=None):
    """A forecast from `origin` over `minutes` checked from the start interval [lo, hi], by
    default the interval of half-width `half` around `origin`."""
    segments = round(minutes * 60 / STEP)
    lo = origin - half if lo is None else lo
    hi = origin + half if hi is None else hi
    c = traj.candidate(FIELD, origin, STEP, COEFFS, segments)
    status, b = host.gate(FIELD, c, COEFFS, STEP, lo, hi, rad, th)
    if status != want:
        failures.append(f"{label}: gate status {status}, expected {want}")
    ends = []
    for x0 in (lo, hi):
        fine = reference(Fraction(x0), minutes * 60, Fraction(15), 24)
        coarse = reference(Fraction(x0), minutes * 60, Fraction(30), 24)
        ends.append((fine, abs(fine - coarse)))
    if status in (ForecastStatus.CERTIFIED, ForecastStatus.ABOVE_THRESHOLD):
        for fine, err in ends:
            if Fraction(b) < fine - err:
                failures.append(f"{label}: bound {b} below the reference {float(fine)}")
    snapshot = SNAPSHOT[:2] + [th] + SNAPSHOT[3:]
    rate_status, rating = host.rate(snapshot)
    accept = status == ForecastStatus.CERTIFIED and rate_status == "accepted"
    top = max(e[0] for e in ends)
    spread = (ends[1][0] - ends[0][0]) / 2
    bound = f"{celsius(b):8.3f}" if status in (ForecastStatus.CERTIFIED, ForecastStatus.ABOVE_THRESHOLD) else "       -"
    print(f"{label:<38} {half / 100:5.2f} {minutes:>4} {status:>3} {bound} "
          f"{celsius(top):8.3f} {float(spread) / 100:7.4f} {rate_status:>8} {rating:>5} "
          f"{'accept' if accept else 'reject'}")
    return status, b


def main():
    words = [bits(x) for x in FIELD]
    if any(Fraction(x) < q for x, q in zip(FIELD, EXACT)):
        failures.append("a coefficient of the field lies below the model's")
    if words != FIELD_WORDS:
        failures.append(f"field words {words} differ from {FIELD_WORDS}")
    print("Field F(T) in cK/s: " + ", ".join(f"{x:.6e}" for x in FIELD))
    host = Host(sys.argv[1], sys.argv[2], sys.argv[3])

    print("\nForecast from 60 C toward the steady state, steps of 60 s, 10 coefficients")
    print(f"{'case':<38} {'+-C':>5} {'min':>4} {'gs':>3} {'B (C)':>8} {'ref (C)':>8} "
          f"{'spread':>7} {'rate':>8} {'A':>5} decision")
    case(host, "start known to 0.1 C", 10.0, 30, T_MAX, RAD, 0)
    case(host, "start known to 0.25 C", 25.0, 30, T_MAX, RAD, 0)
    case(host, "0.5 C, 30 min: tube too broad", 50.0, 30, T_MAX, RAD, 3)
    case(host, "point start", 0.0, 30, T_MAX, RAD, 0)
    case(host, "point start at the 0.5 C bound", 0.0, 30, T_MAX, RAD, 0, origin=START + 50)
    for minutes in (10, 20):
        case(host, f"start known to 0.1 C, {minutes} min", 10.0, minutes, T_MAX, RAD, 0)
    case(host, "0.1 C, 45 min: tube too broad", 10.0, 45, T_MAX, RAD, 3)
    case(host, "0.1 C, 60 min: tube radius exceeded", 10.0, 60, T_MAX, RAD, 2)
    case(host, "point start at the 0.1 C bound, 60 min", 0.0, 60, T_MAX, RAD, 0,
         origin=START + 10)
    case(host, "start known to 0.5 C, 10 min", 50.0, 10, T_MAX, RAD, 0)
    case(host, "radius 1 C: tube radius exceeded", 10.0, 30, T_MAX, 100.0, 2)
    case(host, "radius 100 C", 10.0, 30, T_MAX, 10000.0, 0)
    case(host, "bound 90 C: forecast above it", 0.0, 30, 36315, RAD, 3)
    case(host, "bound 101 C: rating rejects", 10.0, 30, 37415, RAD, 0)

    print("\nStatus conditions of the gate")
    c = traj.candidate(FIELD, START, STEP, COEFFS, 2)
    bad = {
        "bound above 2^53": (FIELD, c, COEFFS, STEP, START, START, RAD, 2**53 + 1),
        "n = 0": (FIELD, c, 0, STEP, START, START, RAD, T_MAX),
        "empty candidate": (FIELD, [], COEFFS, STEP, START, START, RAD, T_MAX),
        "NaN in the field": (FIELD[:1] + [math.nan] + FIELD[2:], c, COEFFS, STEP, START, START,
                             RAD, T_MAX),
        "h = 0": (FIELD, c, COEFFS, 0.0, START, START, RAD, T_MAX),
        "lo > hi": (FIELD, c, COEFFS, STEP, START + 1, START, RAD, T_MAX),
        "radius infinite": (FIELD, c, COEFFS, STEP, START, START, math.inf, T_MAX),
    }
    for label, args in bad.items():
        status, _ = host.gate(*args)
        print(f"  {label:<20} status {status}{'' if status == 1 else ' FAILED'}")
        if status != 1:
            failures.append(f"{label}: status {status}")
    status, b = host.gate(FIELD, c, COEFFS, STEP, START, START, RAD, 2**53)
    print(f"  bound 2^53           status {status}")
    if status != 0:
        failures.append(f"bound 2^53: status {status}")

    for f in failures:
        print("FAILED", f)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
