# /// script
# requires-python = ">=3.12"
# ///
"""The CROWN bound of libcrown against exact rational arithmetic.

Calls the export crownBound of build/verified/libcrown.wasm in the Wasmtime host and checks each
result with Python's fractions, which read every binary64 word as its exact value, and with
enclosures of tanh from the Taylor series of exp with a Lagrange remainder.  The clauses of
CrownSpec of Library/Numerics/Interval/Crown/Spec.lean: status 0, 1, 2, or 3, with 3 exactly for
input that ValidCrown rejects and 2 only with proposals; for status 0 finite ends that hold the
functional d0 + p0^T y(v) at the corners, the center, and random points v of the box, where the
network is evaluated in interval arithmetic of 200-bit rationals; with proposals, every proposed
line on the correct side of tanh at the preactivation of its neuron at each of those points; and
for valid moderate input status 0 without proposals and status 0 or 2 with proposals of magnitude
at most 16; for valid moderate input of one map, ends within affErr of the least and largest
values of the affine functional over the box, computed exactly; and for valid moderate accepted
input, ends within crownErr of the same backward substitution and concretization in exact
arithmetic, with the lines specLines of Spec.lean: the preactivation boxes from the compiled
jetAffine and jetLayer of libjets, whose value intervals are intervalAffine and tanhVal as in the
specification's forward pass fwdAct and fwdPre, and the lines from the compiled tanhRelax of
librelax or the proposals.  The examples: x - x, whose bound must have width below 2^-40; tanh x - tanh x; a
network of two maps on two boxes; one neuron whose proposed upper line z lies below tanh at
z = -1/2, which must give status 2, and the same neuron with a certified proposal.  For every
accepted network the check computes the interval of the functional from interval propagation
through jetLayer and jetAffine of build/verified/libjets.wasm, with the functional's dot product in
exact arithmetic, and prints both widths with the spread of the sampled values; it counts the
networks on which each bound is the narrower, by number of maps for the random networks, lists the
margins where interval propagation is the narrower, and asserts neither order.  With --fault NAME the
results of crownBound are corrupted before the checks (narrow: both ends moved to their midpoint;
widen: both ends moved out by 2^-30; accept: status 2 replaced by 0; reject: status 0 replaced by
1), and the run succeeds only when the checks detect the fault.  Usage: uv run
tests/crown/check.py [--jobs N] HOST CROWN JETS RELAX [--fault NAME].  It runs N calls at a time
with --jobs N and four without.  Fails on any violated clause."""
import argparse
import concurrent.futures
import itertools
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

INF = float("inf")
NAN = float("nan")
IVL = "list:i64,f64,f64"
VEC = "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"
RELAX = "list:i64,f64,f64,f64,f64"


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def words(xs) -> str:
    return "array-u64:" + ",".join(str(x) for x in xs)


class Session:
    """Calls of a module's exports, `jobs` at a time, on the module that the host compiles once to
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
    if name != "crownBound":
        return out
    if fault == "narrow" and w[0] == "0":
        m = (unbits(int(w[1])) + unbits(int(w[2]))) / 2
        w[1] = w[2] = str(bits(m))
    elif fault == "widen" and w[0] == "0":
        w[1] = str(bits(unbits(int(w[1])) - 2.0 ** -30))
        w[2] = str(bits(unbits(int(w[2])) + 2.0 ** -30))
    elif fault == "accept" and w[0] == "2":
        w[0] = "0"
    elif fault == "reject" and w[0] == "0":
        w[0] = "1"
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


# ---- The network --------------------------------------------------------------------------------

class Net:
    """The arguments of crownBound: weights, biases, sizes, box, constant, coefficients, proposals,
    and the partition count."""

    def __init__(self, name, W, b, ns, lo, hi, d0, p0, P=(), K=1):
        self.name, self.W, self.b, self.ns = name, list(W), list(b), list(ns)
        self.lo, self.hi, self.d0, self.p0, self.P, self.K = list(lo), list(hi), d0, list(p0), list(P), K

    def args(self) -> list[str]:
        return [arr(self.W), arr(self.b), words(self.ns), arr(self.lo), arr(self.hi),
                f"f64:{bits(self.d0)}", arr(self.p0), arr(self.P), f"i64:{self.K}"]

    @property
    def depth(self) -> int:
        return len(self.ns) - 1

    def woff(self, k: int) -> int:
        return sum(self.ns[j + 1] * self.ns[j] for j in range(k))

    def boff(self, k: int) -> int:
        return sum(self.ns[j + 1] for j in range(k))


def valid(N: Net) -> bool:
    """ValidCrown."""
    ns = N.ns
    if not (2 <= len(ns) <= 1024 and all(n < 2 ** 16 for n in ns)):
        return False
    L = N.depth
    return (len(N.W) == N.woff(L) and len(N.b) == N.boff(L) and len(N.p0) == ns[L]
            and len(N.lo) == ns[0] and len(N.hi) == ns[0]
            and all(fin(x) for x in N.W + N.b + N.p0) and fin(N.d0)
            and all(fin(l) and fin(h) and l <= h for l, h in zip(N.lo, N.hi))
            and (len(N.P) == 0 or (len(N.P) == 4 * N.boff(L - 1) and 1 <= N.K <= 2 ** 16)))


def moderate(N: Net) -> bool:
    """Moderate."""
    return (all(abs(x) <= 16 for x in N.W + N.b + N.p0 + N.lo + N.hi) and abs(N.d0) <= 16
            and all(n <= 256 for n in N.ns) and N.depth <= 16)


def affine_range(N: Net):
    """affMin, affMax, and affErr of Spec.lean for a network of one map."""
    n0, n1 = N.ns[0], N.ns[1]
    p = [Q(x) for x in N.p0]
    w = [[Q(N.W[i * n0 + j]) for j in range(n0)] for i in range(n1)]
    lo, hi = [Q(x) for x in N.lo], [Q(x) for x in N.hi]
    base = Q(N.d0) + sum(p[i] * Q(N.b[i]) for i in range(n1))
    q = [sum(p[i] * w[i][j] for i in range(n1)) for j in range(n0)]
    amin = base + sum(min(q[j] * lo[j], q[j] * hi[j]) for j in range(n0))
    amax = base + sum(max(q[j] * lo[j], q[j] * hi[j]) for j in range(n0))
    m = [max(abs(lo[j]), abs(hi[j])) for j in range(n0)]
    scale = abs(Q(N.d0)) + sum(abs(p[i]) * (abs(Q(N.b[i])) + sum(abs(w[i][j]) * m[j]
                                                                  for j in range(n0)))
                               for i in range(n1))
    err = (n0 + n1 + 1) * scale / Q(2) ** 45 + Q(1, 2 ** 1000)
    return amin, amax, err


def preacts(N: Net, v: list[Q]):
    """The interval enclosures of the preactivations of each map at the input v, and of the
    functional."""
    y = [(x, x) for x in v]
    pre = []
    for k in range(N.depth):
        n, m = N.ns[k], N.ns[k + 1]
        z = []
        for i in range(m):
            lo_ = hi_ = Q(N.b[N.boff(k) + i])
            for j in range(n):
                w = Q(N.W[N.woff(k) + i * n + j])
                a, c = w * y[j][0], w * y[j][1]
                lo_, hi_ = lo_ + min(a, c), hi_ + max(a, c)
            z.append(outward(lo_, hi_))
        pre.append(z)
        if k + 1 < N.depth:
            y = [(tanh_interval(l)[0], tanh_interval(h)[1]) for l, h in z]
        else:
            y = z
    lo_ = hi_ = Q(N.d0)
    for i, c in enumerate(N.p0):
        a, d = Q(c) * y[i][0], Q(c) * y[i][1]
        lo_, hi_ = lo_ + min(a, d), hi_ + max(a, d)
    return pre, (lo_, hi_)


def samples(N: Net, rng: random.Random) -> list[list[Q]]:
    lo, hi = [Q(x) for x in N.lo], [Q(x) for x in N.hi]
    pts = [[(l + h) / 2 for l, h in zip(lo, hi)]]
    if len(lo) <= 4:
        pts += [list(c) for c in itertools.product(*zip(lo, hi))]
    for _ in range(12):
        pts.append([l + (h - l) * Q(rng.randint(0, 2 ** 20), 2 ** 20) for l, h in zip(lo, hi)])
    return pts


def check(N: Net, out: str, rng: random.Random):
    """The clauses of CrownSpec on one result; returns the status and, for status 0, the exact
    ends and the spread of the sampled functional."""
    w = out.split()
    s, rlo, rhi = int(w[0]), unbits(int(w[1])), unbits(int(w[2]))
    ok_valid = valid(N)
    if s not in (0, 1, 2, 3):
        fail(f"{N.name}: status {s}")
    if (s == 3) != (not ok_valid):
        fail(f"{N.name}: status {s} on {'valid' if ok_valid else 'invalid'} input")
    if s == 2 and not N.P:
        fail(f"{N.name}: status 2 without proposals")
    if ok_valid and moderate(N):
        if not N.P and s != 0:
            fail(f"{N.name}: status {s} on valid moderate input without proposals")
        if all(abs(x) <= 16 for x in N.P) and s not in (0, 2):
            fail(f"{N.name}: status {s} on valid moderate input with moderate proposals")
    if s != 0:
        return s, None
    if not (fin(rlo) and fin(rhi)):
        fail(f"{N.name}: ends {rlo}, {rhi}")
        return s, None
    flo, fhi = Q(rlo), Q(rhi)
    if ok_valid and moderate(N) and N.depth == 1:
        amin, amax, err = affine_range(N)
        if not (amin - err <= flo and fhi <= amax + err):
            fail(f"{N.name}: ends [{rlo}, {rhi}] farther than {float(err)} from the range "
                 f"[{float(amin)}, {float(amax)}]")
    vals = []
    for v in samples(N, rng):
        pre, (glo, ghi) = preacts(N, v)
        vals.append((glo + ghi) / 2)
        if not (flo <= glo and ghi <= fhi):
            fail(f"{N.name}: the functional at {[float(x) for x in v]} lies in "
                 f"[{float(glo)}, {float(ghi)}], outside [{rlo}, {rhi}]")
        if N.P:
            for k in range(N.depth - 1):
                for i, (zl, zh) in enumerate(pre[k]):
                    o = 4 * (N.boff(k) + i)
                    aL, bL, aU, bU = (Q(x) for x in N.P[o:o + 4])
                    if max(aL * zl, aL * zh) + bL > tanh_interval(zl)[0] or \
                            tanh_interval(zh)[1] > min(aU * zl, aU * zh) + bU:
                        fail(f"{N.name}: proposal of neuron {i} of map {k} fails at the "
                             f"preactivation [{float(zl)}, {float(zh)}]")
    return s, (flo, fhi, max(vals) - min(vals))


def ibp(J: Session, N: Net):
    """The interval of the functional from jetLayer through the hidden layers and jetAffine for the
    last map, with derivative boxes of 0, and the dot product with p0 in exact arithmetic."""
    vlo, vhi = N.lo, N.hi
    for k in range(N.depth):
        n, m = N.ns[k], N.ns[k + 1]
        W = N.W[N.woff(k):N.woff(k + 1)]
        b = N.b[N.boff(k):N.boff(k + 1)]
        z = [0.0] * n
        name = "jetLayer" if k + 1 < N.depth else "jetAffine"
        J.add(name, VEC, [arr(W), arr(b), arr(vlo), arr(vhi), arr(z), arr(z), arr(z), arr(z),
                          f"i64:{m}", f"i64:{n}"])
        out = J.run()[0].split("\n")
        if int(out[0]) != 0:
            return None
        vlo = [unbits(int(x)) for x in out[1].strip()[1:-1].split(",")] if out[1].strip() != "[]" else []
        vhi = [unbits(int(x)) for x in out[2].strip()[1:-1].split(",")] if out[2].strip() != "[]" else []
    lo_ = hi_ = Q(N.d0)
    for c, l, h in zip(N.p0, vlo, vhi):
        a, d = Q(c) * Q(l), Q(c) * Q(h)
        lo_, hi_ = lo_ + min(a, d), hi_ + max(a, d)
    return lo_, hi_


def parse_vec2(out: str):
    """The status and the value ends of a vector of jets."""
    w = out.split("\n")
    ends = [[unbits(int(x)) for x in line.strip()[1:-1].split(",")] if line.strip() != "[]" else []
            for line in w[1:3]]
    return int(w[0]), ends[0], ends[1]


def spec_lines(J: Session, R: Session, N: Net):
    """The preactivation boxes and the lines of specLines: jetAffine of each map on the box of its
    input layer, which is the input box for map 0 and jetLayer's values of the previous map
    otherwise, as fwdPre and fwdAct compute them, and tanhRelax of librelax on each hidden neuron's
    box, or the proposals."""
    boxes, lines = [], []
    vlo, vhi = N.lo, N.hi
    for k in range(N.depth):
        n, m = N.ns[k], N.ns[k + 1]
        W = N.W[N.woff(k):N.woff(k + 1)]
        b = N.b[N.boff(k):N.boff(k + 1)]
        z = [0.0] * n
        args = [arr(W), arr(b), arr(vlo), arr(vhi), arr(z), arr(z), arr(z), arr(z),
                f"i64:{m}", f"i64:{n}"]
        J.add("jetAffine", VEC, args)
        if k + 1 < N.depth:
            J.add("jetLayer", VEC, args)
        outs = J.run()
        sa, alo, ahi = parse_vec2(outs[0])
        if sa != 0:
            return None
        boxes.append((alo, ahi))
        if k + 1 < N.depth:
            sl, vlo, vhi = parse_vec2(outs[1])
            if sl != 0:
                return None
            if N.P:
                o = 4 * N.boff(k)
                lines.append([tuple(N.P[o + 4 * i:o + 4 * i + 4]) for i in range(m)])
            else:
                for l, u in zip(alo, ahi):
                    R.add("tanhRelax", RELAX, [f"f64:{bits(l)}", f"f64:{bits(u)}"])
                rl = []
                for out in R.run():
                    w = out.split()
                    if w[0] != "0":
                        return None
                    rl.append(tuple(unbits(int(x)) for x in w[1:5]))
                lines.append(rl)
    return boxes, lines


def exact_upper(N: Net, lines, d: Q, p: list[Q]) -> Q:
    """exactUpper of Spec.lean: the backward substitution and the concretization in exact
    arithmetic, with the sign split on the exact coefficients."""
    D, P = d, list(p)
    for r in range(N.depth):
        k = N.depth - 1 - r
        if r > 0:
            new = []
            for i, (aL, bL, aU, bU) in enumerate(lines[k]):
                a, c = (aU, bU) if P[i] >= 0 else (aL, bL)
                D += P[i] * Q(c)
                new.append(P[i] * Q(a))
            P = new
        n, m = N.ns[k + 1], N.ns[k]
        D += sum(P[i] * Q(N.b[N.boff(k) + i]) for i in range(n))
        P = [sum(P[i] * Q(N.W[N.woff(k) + i * m + j]) for i in range(n)) for j in range(m)]
    return D + sum(max(P[j] * Q(N.lo[j]), P[j] * Q(N.hi[j])) for j in range(N.ns[0]))


def crown_err(N: Net, boxes, lines) -> Q:
    """crownErr of Spec.lean: (L + 1)(7 N + 6) 2^-48 times absTotal, the final constant of the
    magnitude pass absState plus its final coefficients times max(|lo_j|, |hi_j|), plus 2^-100."""
    nu, mu = abs(Q(N.d0)), [abs(Q(x)) for x in N.p0]
    for r in range(N.depth):
        k = N.depth - 1 - r
        if r > 0:
            new = [mu[i] * max(abs(Q(aL)), abs(Q(aU))) for i, (aL, bL, aU, bU) in enumerate(lines[k])]
            nu += sum(mu[i] * max(abs(Q(bL)), abs(Q(bU))) + new[i] *
                      max(abs(Q(boxes[k][0][i])), abs(Q(boxes[k][1][i])))
                      for i, (aL, bL, aU, bU) in enumerate(lines[k]))
            mu = new
        n, m = N.ns[k + 1], N.ns[k]
        new = [sum(mu[i] * abs(Q(N.W[N.woff(k) + i * m + j])) for i in range(n)) for j in range(m)]
        inmag = [max(abs(Q(N.lo[j])), abs(Q(N.hi[j]))) if k == 0 else Q(1) for j in range(m)]
        nu += sum(mu[i] * abs(Q(N.b[N.boff(k) + i])) for i in range(n)) + \
            sum(new[j] * inmag[j] for j in range(m))
        mu = new
    total = nu + sum(mu[j] * max(abs(Q(N.lo[j])), abs(Q(N.hi[j]))) for j in range(N.ns[0]))
    return (N.depth + 1) * (7 * sum(N.ns) + 6) * total / Q(2) ** 48 + Q(1, 2 ** 100)


def check_exact(J: Session, R: Session, N: Net, out: str):
    """The clause of CrownSpec against the exact backward substitution for valid moderate input
    with proposals of magnitude at most 16 and status 0; returns the excesses of the ends over the
    exact ones and the allowed distance."""
    w = out.split()
    if w[0] != "0" or not (valid(N) and moderate(N) and all(abs(x) <= 16 for x in N.P)):
        return None
    got = spec_lines(J, R, N)
    if got is None:
        fail(f"{N.name}: the forward pass or a relaxation was rejected outside crownBound")
        return None
    boxes, lines = got
    up = exact_upper(N, lines, Q(N.d0), [Q(x) for x in N.p0])
    lo_ = -exact_upper(N, lines, -Q(N.d0), [-Q(x) for x in N.p0])
    E = crown_err(N, boxes, lines)
    rlo, rhi = Q(unbits(int(w[1]))), Q(unbits(int(w[2])))
    if abs(rhi - up) > E or abs(rlo - lo_) > E:
        fail(f"{N.name}: ends [{float(rlo)}, {float(rhi)}] farther than {float(E)} from the exact "
             f"substitution's [{float(lo_)}, {float(up)}]")
    return rhi - up, lo_ - rlo, E


def networks() -> list[Net]:
    P1 = [0.0, -1.0, 0.0, 1.0]
    W2 = [1.0, -1.0, 0.5, 1.0, -1.0, 0.25, 1.0, -1.0, 0.5]
    b2 = [0.0, 0.5, -0.25, 0.125]
    W3 = [0.75, -1.5, 1.25, 0.5, -1.0, 2.0, 0.5, 1.5, 1.0, -0.75]
    b3 = [0.25, -0.5, 0.0, 0.125, -0.25]
    nets = [
        Net("x - x", [1.0, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0]),
        Net("tanh x - tanh x", [1.0, 1.0, 1.0, 0.0, 0.0, 1.0], [0.0] * 4, [1, 2, 2], [-1.0], [1.0],
            0.0, [1.0, -1.0]),
        Net("two maps, [-1/2, 1/2]^2", W2, b2, [2, 3, 1], [-0.5, -0.5], [0.5, 0.5], 0.0, [1.0]),
        Net("two maps, [-2, 2]^2", W2, b2, [2, 3, 1], [-2.0, -2.0], [2.0, 2.0], 0.5, [-2.0]),
        Net("three maps", W3, b3, [2, 2, 2, 1], [-1.0, -0.5], [0.5, 1.0], 0.0, [1.0]),
        Net("false proposal", [1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0],
            [1.0, -0.5, 1.0, 0.0], 4),
        Net("certified proposal", [1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0],
            P1, 4),
        Net("two maps with proposals", W2, b2, [2, 3, 1], [-0.5, -0.5], [0.5, 0.5], 0.0, [1.0],
            P1 * 3, 8),
        Net("no inputs", [], [0.5], [0, 1], [], [], 0.25, [2.0]),
        Net("empty hidden layer", [], [0.5], [1, 0, 1], [-1.0], [1.0], 0.0, [3.0]),
        Net("overflow", [1e300, 1e300], [0.0, 0.0], [1, 1, 1], [-1e10], [1e10], 0.0, [1e300]),
        Net("one size", [1.0], [0.0], [1], [0.0], [1.0], 0.0, [1.0]),
        Net("size 2^16", [1.0], [0.0], [1, 65536], [0.0], [1.0], 0.0, [1.0]),
        Net("weights of a wrong size", [1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0]),
        Net("NaN weight", [NAN, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0]),
        Net("infinite constant", [1.0, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], INF, [1.0, -1.0]),
        Net("reversed box", [1.0, 1.0], [0.0, 0.0], [1, 2], [1.25], [0.25], 0.0, [1.0, -1.0]),
        Net("proposals of a wrong size", [1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0,
            [1.0], [0.0, -1.0, 0.0], 4),
        Net("K = 0", [1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], P1, 0),
    ]
    rng = random.Random(23)
    for t in range(40):
        depth = rng.randint(1, 4)
        ns = [rng.randint(1, 4) for _ in range(depth)] + [rng.randint(1, 2)]
        W = [rng.randint(-32, 32) / 16 for _ in range(sum(ns[j + 1] * ns[j] for j in range(depth)))]
        b = [rng.randint(-16, 16) / 16 for _ in range(sum(ns[1:]))]
        r = 2.0 ** rng.randint(-6, 2)
        c = [rng.randint(-8, 8) / 8 for _ in range(ns[0])]
        p0 = [rng.randint(-16, 16) / 8 for _ in range(ns[-1])]
        nets.append(Net(f"random {t}", W, b, ns, [x - r for x in c], [x + r for x in c],
                        rng.randint(-8, 8) / 4, p0))
    return nets


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("crown")
    parser.add_argument("jets")
    parser.add_argument("relax")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host, crown, jets, relax, fault = args.host, args.crown, args.jets, args.relax, args.fault
    C = Session(host, crown, fault, args.jobs)
    J = Session(host, jets, None, args.jobs)
    Rx = Session(host, relax, None, args.jobs)
    nets = networks()
    for N in nets:
        C.add("crownBound", IVL, N.args())
    outs = C.run()
    rng = random.Random(5)
    rows, tighter = [], {"crown": 0, "ibp": 0, "equal": 0}
    by_depth: dict[int, list[int]] = {}
    ibp_wins: list[tuple[str, Q, Q]] = []
    statuses = {}
    excess_rows, worst = [], Q(0)
    for N, out in zip(nets, outs):
        s, res = check(N, out, rng)
        statuses[N.name] = s
        ex = check_exact(J, Rx, N, out)
        if ex is not None:
            up_ex, lo_ex, E = ex
            worst = max(worst, max(abs(up_ex), abs(lo_ex)) / E)
            if not N.name.startswith("random"):
                excess_rows.append((N.name, up_ex, lo_ex, E))
        if res is None:
            continue
        flo, fhi, spread = res
        B = ibp(J, N)
        if B is None:
            fail(f"{N.name}: interval propagation rejected")
            continue
        wc, wi = fhi - flo, B[1] - B[0]
        tighter["crown" if wc < wi else "ibp" if wi < wc else "equal"] += 1
        if N.name.startswith("random"):
            by_depth.setdefault(N.depth, [0, 0])[0 if wc < wi else 1] += 1
        if wi < wc:
            ibp_wins.append((f"{N.name} ({N.depth} maps, sizes {N.ns})", wc, wi))
        if not N.name.startswith("random"):
            rows.append((N.name, wc, wi, spread))
    xx = next(out for N, out in zip(nets, outs) if N.name == "x - x").split()
    if int(xx[0]) != 0 or Q(unbits(int(xx[2]))) - Q(unbits(int(xx[1]))) >= Q(1, 2 ** 40):
        fail(f"x - x: result {xx}")
    if statuses["false proposal"] != 2:
        fail(f"false proposal: status {statuses['false proposal']}")
    if not tanh_interval(Q(-1, 2))[0] > Q(-1, 2):
        fail("the proposed upper line z is not below tanh at -1/2")
    if statuses["certified proposal"] != 0 or statuses["two maps with proposals"] != 0:
        fail("a certified proposal was not accepted")
    print(f"crownBound: {len(nets)} calls; statuses "
          f"{sorted((s, sum(1 for t in statuses.values() if t == s)) for s in set(statuses.values()))}")
    print(f"{'network':28} {'CROWN width':>14} {'interval width':>15} {'sampled spread':>15}")
    for name, wc, wi, sp in rows:
        print(f"{name:28} {float(wc):14.6g} {float(wi):15.6g} {float(sp):15.6g}")
    print(f"accepted networks with the narrower bound: CROWN {tighter['crown']}, interval "
          f"propagation {tighter['ibp']}, equal {tighter['equal']}")
    print("random networks by number of maps, CROWN narrower / interval propagation narrower or "
          "equal: " + ", ".join(f"{d}: {c} / {i}" for d, (c, i) in sorted(by_depth.items())))
    print("networks with the narrower interval propagation, CROWN width less interval width:")
    for name, wc, wi in ibp_wins:
        print(f"  {name}: {float(wc - wi):.3g} of {float(wc):.6g}")
    print("ends against the exact backward substitution: network, upper end less exact upper, exact "
          "lower less lower end, allowed distance crownErr")
    for name, a, b_, E in excess_rows:
        print(f"  {name:28} {float(a):12.4g} {float(b_):12.4g} {float(E):12.4g}")
    print(f"largest distance from the exact substitution over all accepted networks, in units of "
          f"crownErr: {float(worst):.3g}")
    if fault:
        if failures:
            print(f"fault {fault} detected: {failures[0]}")
            sys.exit(0)
        print(f"fault {fault} not detected")
        sys.exit(1)
    for f in failures:
        print(f)
    sys.exit(1 if failures else 0)


main()
