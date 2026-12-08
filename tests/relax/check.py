# /// script
# requires-python = ">=3.12"
# ///
"""The tanh relaxations of librelax against exact rational arithmetic.

Calls the exports of build/verified/librelax.wasm in the Wasmtime host and checks each result with
Python's fractions, which read every binary64 word as its exact value, and with enclosures of tanh
from the Taylor series of exp with a Lagrange remainder.  For tanhRelax the clauses of
TanhRelaxSpec of Library/Numerics/Interval/Relaxation/Spec.lean: status 3 exactly for ends that are
not finite with l <= u, status 0 for finite ends of magnitude at most 2^500, and for status 0 finite
parallel lines whose slope is at most tanh' = 1 - tanh^2 at both ends, the least values of tanh' on
[l, u], with the lower line below tanh at l and the upper line above it at u, which by the
monotonicity of tanh z - a z gives the relaxation on [l, u].  The check passes every accepted
relaxation to tanhCheck on the partition [l, u] and requires status 0, the theorem
tanhCheck_tanhRelax on the compiled modules, and it reports the gap between the lines against the
exact gap of the parallel relaxation.  For tanhCheck the status conditions on valid and invalid
partitions, the inclusion at sampled points of every certified proposal, and proposals that are
false at a stated point, each of which must not be certified.  Chord and tangent relaxations of
concave and convex pieces, with a slack added to the intercepts, measure which slack each
partition certifies.  With --fault NAME the results are corrupted before the checks (accept: status
0 in place of 2 from tanhCheck; slope: the slope of tanhRelax raised by 1/8), and the run succeeds
only when the checks detect the fault.  Usage: uv run tests/relax/check.py [--jobs N] HOST MODULE
[--fault NAME].  It runs N calls at a time with --jobs N and four without.  Fails on any violated
clause."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

INF = float("inf")
NAN = float("nan")
RELAX = "list:i64,f64,f64,f64,f64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


class Session:
    """Calls of the module's exports, `jobs` at a time, on the module that the host compiles once to
    MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str, fault: str | None, jobs: int):
        self.host, self.module, self.fault = host, str(Path(module).with_suffix(".cwasm")), fault
        self.jobs = jobs
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[tuple[str, list[str]]] = []

    def add(self, name: str, kind: str, args: list[str]) -> int:
        self.calls.append((name, [self.host, "call", self.module, name, kind] + args))
        return len(self.calls) - 1

    def run(self) -> list[str]:
        def one(call):
            name, command = call
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return corrupt(self.fault, name, out) if self.fault else out
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            out = list(pool.map(one, self.calls))
        self.calls = []
        return out


def corrupt(fault: str, name: str, out: str) -> str:
    w = out.split()
    if fault == "accept" and name == "tanhCheck" and w[0] == "2":
        w[0] = "0"
    elif fault == "slope" and name == "tanhRelax" and w[0] == "0":
        a = unbits(int(w[1])) + 0.125
        w[1] = w[3] = str(bits(a))
    return "\n".join(w) + "\n"


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def fin(x: float) -> bool:
    return math.isfinite(x)


# ---- Enclosures of tanh -------------------------------------------------------------------------

def outward(lo_: Q, hi_: Q, bits_: int = 200) -> tuple[Q, Q]:
    s = 2 ** bits_
    return Q(math.floor(lo_ * s), s), Q(math.ceil(hi_ * s), s)


def exp_interval(q: Q) -> tuple[Q, Q]:
    """An enclosure of exp q from the Taylor series at q / 2^k with its Lagrange remainder, then k
    squarings."""
    k = 0
    while abs(q) > Q(1, 2) * 2 ** k:
        k += 1
    r = q / 2 ** k
    s, term = Q(0), Q(1)
    for i in range(40):
        s += term
        term = term * r / (i + 1)
    rem = 2 * abs(term)
    lo_, hi_ = outward(s - rem, s + rem)
    for _ in range(k):
        lo_, hi_ = outward(lo_ * lo_, hi_ * hi_)
    return lo_, hi_


def tanh_interval(q: Q) -> tuple[Q, Q]:
    """An enclosure of tanh q; beyond |q| = 20, [1 - 2^-56, 1] or its negative, since
    tanh z >= 1 - 2 exp(-2z) and 2 exp(-40) < 2^-56; for 0 <= q <= 2^-20, [q - q^3/3, q], and its
    reflection for negative q."""
    if q > 20:
        return 1 - Q(1, 2 ** 56), Q(1)
    if q < -20:
        return Q(-1), -1 + Q(1, 2 ** 56)
    if 0 <= q <= Q(1, 2 ** 20):
        return q - q ** 3 / 3, q
    if -Q(1, 2 ** 20) <= q < 0:
        return q, q - q ** 3 / 3
    e1, e2 = exp_interval(2 * q)
    return 1 - 2 / (e1 + 1), 1 - 2 / (e2 + 1)


def slope_lower(q: Q) -> Q:
    """A lower bound of tanh' q = 1 - tanh^2 q."""
    t = tanh_interval(q)
    return 1 - max(t[0] * t[0], t[1] * t[1])


def slope_upper(q: Q) -> Q:
    t = tanh_interval(q)
    m = Q(0) if t[0] <= 0 <= t[1] else min(t[0] * t[0], t[1] * t[1])
    return 1 - m


def relaxed_at(z: Q, aL: Q, bL: Q, aU: Q, bU: Q) -> str:
    """'yes' when the enclosure of tanh z proves both inequalities at z, 'no' when it proves one
    false, and 'open' otherwise."""
    t = tanh_interval(z)
    if aL * z + bL <= t[0] and t[1] <= aU * z + bU:
        return "yes"
    if aL * z + bL > t[1] or t[0] > aU * z + bU:
        return "no"
    return "open"


# ---- The checks ---------------------------------------------------------------------------------

def check_relax(l: float, u: float, out: str, label: str, stats: dict):
    w = out.split()
    st = int(w[0])
    aL, bL, aU, bU = (unbits(int(x)) for x in w[1:5])
    ok = fin(l) and fin(u) and l <= u
    if st not in (0, 1, 3) or (st == 3) != (not ok):
        fail(f"{label}: status {st} for {'valid' if ok else 'invalid'} ends")
        return None
    if ok and abs(l) <= 2.0 ** 500 and abs(u) <= 2.0 ** 500 and st != 0:
        fail(f"{label}: ends of moderate magnitude have status {st}")
    if st != 0:
        return None
    if not (fin(aL) and fin(bL) and fin(aU) and fin(bU)) or bits(aL) != bits(aU):
        fail(f"{label}: nonfinite or nonparallel lines")
        return None
    a, lq, uq = Q(aL), Q(l), Q(u)
    if abs(lq) > 40 and abs(uq) > 40 and (lq > 0) == (uq > 0):
        # saturated: tanh' < 2^-110 on [l, u]; the slope must be at most that bound
        if a > Q(1, 2 ** 110):
            fail(f"{label}: slope {aL!r} above tanh' on a saturated interval")
    elif a > min(slope_lower(lq), slope_lower(uq)):
        fail(f"{label}: slope {aL!r} not below tanh' at the ends")
    tl, tu = tanh_interval(lq), tanh_interval(uq)
    if not (Q(bL) <= tl[0] - a * lq):
        fail(f"{label}: lower line above tanh at l")
    if not (tu[1] - a * uq <= Q(bU)):
        fail(f"{label}: upper line below tanh at u")
    exact_gap = (tu[1] - a * uq) - (tl[0] - a * lq)
    stats["gap"].append(float(Q(bU) - Q(bL) - exact_gap))
    stats["slope"].append(float(min(slope_lower(lq), slope_lower(uq)) - a)
                          if abs(lq) <= 40 and abs(uq) <= 40 else 0.0)
    return aL, bL, aU, bU


def valid_check(x, aL, bL, aU, bU) -> bool:
    return (2 <= len(x) < 2 ** 29 and all(fin(v) for v in x + [aL, bL, aU, bU])
            and all(x[i] <= x[i + 1] for i in range(len(x) - 1)))


def check_status(x, aL, bL, aU, bU, out: str, label: str, samples: int = 8) -> int:
    st = int(out.split()[0])
    ok = valid_check(x, aL, bL, aU, bU)
    if st not in (0, 2, 3) or (st == 3) != (not ok):
        fail(f"{label}: status {st} for {'valid' if ok else 'invalid'} input")
        return st
    if st == 0:
        a1, b1, a2, b2 = Q(aL), Q(bL), Q(aU), Q(bU)
        for i in range(len(x) - 1):
            for k in range(samples + 1):
                z = Q(x[i]) + (Q(x[i + 1]) - Q(x[i])) * k / samples
                if abs(z) > 60:
                    continue
                if relaxed_at(z, a1, b1, a2, b2) == "no":
                    fail(f"{label}: certified proposal false at z = {float(z)!r}")
    return st


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host, module, fault = args.host, args.module, args.fault
    rng = random.Random(17)
    S = Session(host, module, fault, args.jobs)

    # tanhRelax on random and special intervals
    intervals = []
    for _ in range(120):
        a = rng.randint(-40 * 64, 40 * 64) / 64
        b = a + rng.choice([0.0, 1 / 64, 0.25, 1.0, 4.0, 16.0]) * rng.random()
        intervals.append((a, b))
    intervals += [(-1.0, 2.0), (0.0, 0.0), (-0.0, 0.0), (3.0, 25.0), (-30.0, -20.0), (0.5, 0.75),
                  (5e-324, 1e-300), (-3e150, 3e150), (2.0 ** 499, 2.0 ** 500),
                  (-1.7976931348623157e308, 1.7976931348623157e308), (2.0, 1.0), (NAN, 1.0),
                  (-INF, 0.0), (0.0, INF), (math.nextafter(1.0, 2.0), 1.0)]
    ids = [S.add("tanhRelax", RELAX, [f"f64:{bits(l)}", f"f64:{bits(u)}"]) for l, u in intervals]
    out = S.run()
    stats = {"gap": [], "slope": []}
    relaxed = []
    statuses = {0: 0, 1: 0, 3: 0}
    for i, (l, u) in zip(ids, intervals):
        r = check_relax(l, u, out[i], f"tanhRelax [{l!r}, {u!r}]", stats)
        statuses[int(out[i].split()[0])] += 1
        if r:
            relaxed.append(((l, u), r))
    print(f"tanhRelax: {len(intervals)} intervals, statuses {statuses}")
    print(f"  slack of the gap between the lines over the exact gap: max {max(stats['gap']):.3g}")
    print(f"  slope below the least tanh' at the ends: max {max(stats['slope']):.3g}")

    # the constructor's relaxations pass the checker on [l, u]
    ids = [S.add("tanhCheck", "i64", [arr([l, u])] + [f"f64:{bits(v)}" for v in r])
           for (l, u), r in relaxed]
    out = S.run()
    for i, ((l, u), r) in zip(ids, relaxed):
        st = check_status([l, u], *r, out[i], f"tanhCheck of tanhRelax [{l!r}, {u!r}]")
        if st != 0:
            fail(f"tanhCheck of tanhRelax [{l!r}, {u!r}]: status {st}, not 0")
    print(f"tanhCheck on {len(relaxed)} relaxations of tanhRelax: all certified unless listed")

    # false proposals, each with a point at which it is false
    r = next(rr for (lu, rr) in relaxed if lu == (-1.0, 2.0))
    t2 = 0.9640275800758169
    false = [
        ("lower intercept of tanhRelax [-1, 2] raised by 2^-10", [-1.0, 2.0],
         (r[0], r[1] + 2.0 ** -10, r[2], r[3]), Q(-1)),
        ("chord of [0, 2] as an upper line", [0.0, 0.5, 1.0, 1.5, 2.0], (0.0, -1.0, t2 / 2, 0.0),
         Q(1)),
        ("tangent of tanh at 0, z, as a lower line on [-1, 2]",
         [k / 8 - 1.0 for k in range(25)], (1.0, 0.0, 0.0, 1.0), Q(1)),
        ("chord of [-2, 0] as a lower line", [k / 4 - 2.0 for k in range(9)],
         (t2 / 2, 0.0, 0.0, 1.0), Q(-1)),
        ("upper line z on [-1, 0]", [k / 16 - 1.0 for k in range(17)], (0.0, -1.0, 1.0, 0.0),
         Q(-1, 2)),
    ]
    ids = [S.add("tanhCheck", "i64", [arr(x)] + [f"f64:{bits(v)}" for v in c])
           for _, x, c, _ in false]
    out = S.run()
    print("False proposals: point at which each is false, and the checker's status")
    for i, (label, x, c, z) in zip(ids, false):
        verdict = relaxed_at(z, *(Q(v) for v in c))
        st = check_status(x, *c, out[i], label)
        if verdict != "no":
            fail(f"{label}: not proved false at z = {float(z)}")
        if st == 0:
            fail(f"{label}: a false proposal is certified")
        print(f"  {label}: false at z = {float(z):g}, status {st}")

    # invalid input
    invalid = [([1.0], 0.0, 0.0, 0.0, 1.0), ([1.0, 0.5], 0.0, -1.0, 0.0, 1.0),
               ([0.0, 1.0], NAN, 0.0, 0.0, 1.0), ([0.0, INF], 0.0, -1.0, 0.0, 1.0),
               ([], 0.0, -1.0, 0.0, 1.0), ([0.0, NAN], 0.0, -1.0, 0.0, 1.0),
               ([0.0, 1.0], 0.0, -1.0, 0.0, -INF)]
    ids = [S.add("tanhCheck", "i64", [arr(x)] + [f"f64:{bits(v)}" for v in c])
           for (x, *c) in invalid]
    out = S.run()
    for i, (x, *c) in zip(ids, invalid):
        check_status(x, *c, out[i], f"tanhCheck invalid {x}")

    # chord and tangent relaxations with slack on partitions of k cells
    print("Chord and tangent relaxations: the least slack 2^-j that each partition certifies")
    pieces = [("concave [0.25, 2]", 0.25, 2.0), ("convex [-3, -0.5]", -3.0, -0.5),
              ("concave [0.5, 6]", 0.5, 6.0)]
    for label, l, u in pieces:
        lq, uq = Q(l), Q(u)
        tl, tu = math.tanh(l), math.tanh(u)
        chord = (tu - tl) / (u - l)
        m = (l + u) / 2
        tm = math.tanh(m)
        tang = 1 - tm * tm
        if l >= 0:      # concave: chord below, tangent above
            lines = (chord, tl - chord * l, tang, tm - tang * m)
        else:           # convex: tangent below, chord above
            lines = (tang, tm - tang * m, chord, tl - chord * l)
        row = []
        for k in (1, 4, 16, 64):
            x = [l + (u - l) * i / k for i in range(k)] + [u]
            best = None
            calls = []
            for j in range(2, 53, 2):
                d = 2.0 ** -j
                c = (lines[0], lines[1] - d, lines[2], lines[3] + d)
                calls.append((j, c, S.add("tanhCheck", "i64", [arr(x)] + [f"f64:{bits(v)}" for v in c])))
            out = S.run()
            for j, c, idx in calls:
                st = check_status(x, *c, out[idx], f"{label}, {k} cells, slack 2^-{j}", samples=4)
                if st == 0:
                    best = j
            row.append(f"{k} cells: 2^-{best}" if best else f"{k} cells: none")
        print(f"  {label}: " + "; ".join(row))

    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    if fault:
        return 0 if failures else 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
