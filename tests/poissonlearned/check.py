# /// script
# requires-python = ">=3.12"
# ///
"""The learned operator's checker in Wasmtime against its specification and the separate exports.

Calls the export learnedPoisson of build/verified/libpoissonlearned.wasm in the Wasmtime host on the
stored operator of tests/poissonfno/companion.json with the supplied proposals of
tests/poissonlearned/proposals.json, and requires:

- the report that the separate exports gave when the proposals were made, bit for bit;
- the report that the separate exports give now, composed in Node's WebAssembly engine by
  separate.mjs from the modules fourierlift, spectral, libjets, and libpoissoncmp, bit for bit;
- on status 0 or 2, in exact rational arithmetic over the separate composition's arrays: finite and
  nonnegative words, B >= E + R / (8 m^2), E and R at least every nodal and residual term, the
  comparison inequalities with h = 1 / m, and 50 B <= 1 exactly on status 0;
- the nodal bracket lo_i <= u(i / m) <= up_i of the exact solution
  u(x) = (8 sin 2 pi x + cos 4 pi x - 1) / (32 pi^2), with rigorous rational enclosures of pi and of
  the Taylor series of sine and cosine;
- the reports of changed inputs: status 1 with node 0 and zero words for malformed input, status 4
  at the changed node for an upper proposal lowered or a lower proposal raised at one interior node,
  and status 3 with zero words for an overflowing weight and for an overflowing proposal, whose
  node is the first one tested.

With --fault the replies of learnedPoisson are corrupted, and the check succeeds only when it
detects the fault.
"""
import argparse
import concurrent.futures
import hashlib
import json
import math
import struct
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

COMPANION_SHA256 = "a8cc3838e9f3e4e440456d2377ec40af3afe182bf9f4ec4c0251e2c8b4cc0017"
# The component modules that answered the proposals' replies when they were made.
COMPONENT_SHA256 = {
    "fourierlift": "47079868cf955e87a49d63aac2caeb9d7e7a30cf7fe5885a9c9914fabb27215d",
    "libpoissoncmp": "adec73eecfd083513ce99900ad8c441895fb44bd34e476dbec015b80d6e1b2af",
    "libjets": "569fc2839a0be96916938a7571bfa9d82bf6dd71697a41e3db337ddd9dd9d2c0",
    "spectral": "a919ba99139f88e811757f5e3e20c6beea4f06efa5fbc2f378efd33259f636ca",
}
HERE = Path(__file__).resolve().parent


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def word(b: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


class Host:
    def __init__(self, host: str, module: str, jobs: int):
        self.host, self.jobs = host, jobs
        self.module = str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)

    def calls(self, cases):
        def one(case):
            P, lo, up, n = case
            out = subprocess.run([self.host, "call-stats", self.module, "learnedPoisson",
                                  "list:i64,i64,f64,f64,f64", arr(P), arr(lo), arr(up), f"i64:{n}"],
                                 capture_output=True, text=True, check=True).stdout.split("\n")
            values = [int(v) for v in out[:5]]
            allocs, frees = (int(v) for v in out[5].split()[1:3])
            return (values[0], values[1], values[2], values[3], values[4]), allocs - frees
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return list(pool.map(one, cases))


# Rigorous rational enclosures of pi and of sine and cosine.
PI_LO = Q(314159265358979323846264338327950288, 10 ** 35)
PI_HI = PI_LO + Q(1, 10 ** 35)


def sincos(t: Q, terms: int = 40):
    s, c, term = Q(0), Q(0), Q(1)
    for k in range(2 * terms):
        if k % 2 == 0:
            c += term if (k // 2) % 2 == 0 else -term
        else:
            s += term if (k // 2) % 2 == 0 else -term
        term = term * t / (k + 1)
    return s, c, abs(term)


def trig_box(lo: Q, hi: Q):
    """Enclosures of sin and cos on [lo, hi] for |hi| <= 13, from the midpoint with the slope 1."""
    mid, rad = (lo + hi) / 2, (hi - lo) / 2
    s, c, rem = sincos(mid)
    return (s - rad - rem, s + rad + rem), (c - rad - rem, c + rad + rem)


def exact_node(i: int, m: int):
    """An interval that contains u(i / m); u(0) = u(1) = 0 exactly."""
    if i in (0, m):
        return Q(0), Q(0)
    x = Q(i, m)
    (s_lo, s_hi), _ = trig_box(2 * x * PI_LO, 2 * x * PI_HI)
    _, (c_lo, c_hi) = trig_box(4 * x * PI_LO, 4 * x * PI_HI)
    num_lo, num_hi = 8 * s_lo + c_lo - 1, 8 * s_hi + c_hi - 1
    den_lo, den_hi = 32 * PI_LO ** 2, 32 * PI_HI ** 2
    cands = [a / b for a in (num_lo, num_hi) for b in (den_lo, den_hi)]
    return min(cands), max(cands)


def certificate(row, arrays, reply, fail):
    """The clauses of status 0 or 2 over the separate composition's arrays."""
    m = row["m"]
    s, node, bw, ew, rw = reply
    a_lo, a_hi, d_lo, d_hi, v_lo, v_hi = ([Q(float.fromhex(x)) if not x.startswith("0x") or "p" in x
                                           else Q(word(int(x, 16))) for x in xs] for xs in arrays)
    lo = [Q(float.fromhex(x)) for x in row["lower"]]
    up = [Q(float.fromhex(x)) for x in row["upper"]]
    B, E, R = (word(w) for w in (bw, ew, rw))
    if not all(math.isfinite(w) for w in (B, E, R)):
        fail("nonfinite word")
        return
    B, E, R = Q(B), Q(E), Q(R)
    if min(B, E, R) < 0:
        fail("negative word")
    if B < E + R / (8 * m * m):
        fail("B below E + R / (8 m^2)")
    if any(v_hi[i] - lo[i] > E or up[i] - v_lo[i] > E for i in range(m + 1)):
        fail("E below a nodal term")
    if any(d_hi[j] + a_hi[j] > R or -d_lo[j] - a_lo[j] > R for j in range(m)):
        fail("R below a residual term")
    c = Q(1, 2 * m * m)
    for i in range(1, m):
        if c * (a_hi[i - 1] + a_hi[i]) > 2 * up[i] - up[i - 1] - up[i + 1] or \
                2 * lo[i] - lo[i - 1] - lo[i + 1] > c * (a_lo[i - 1] + a_lo[i]):
            fail(f"comparison inequality at node {i}")
    if (s == 0) != (50 * B <= 1):
        fail("status against 50 B <= 1")
    for i in range(m + 1):
        e_lo, e_hi = exact_node(i, m)
        if e_lo < lo[i] or e_hi > up[i]:
            fail(f"nodal bracket of the exact solution at node {i}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--fault")
    parser.add_argument("host")
    parser.add_argument("module")
    parser.add_argument("components", help="directory of the component modules")
    args = parser.parse_args()

    data = (HERE.parent / "poissonfno" / "companion.json").read_bytes()
    assert hashlib.sha256(data).hexdigest() == COMPANION_SHA256
    hexes = json.loads(data)["params"]
    P = [float.fromhex(x) for x in hexes]
    rows = json.loads((HERE / "proposals.json").read_text())
    violations: list[str] = []

    def fail(msg: str):
        violations.append(msg)

    for name, digest in COMPONENT_SHA256.items():
        got = hashlib.sha256((Path(args.components) / f"{name}.wasm").read_bytes()).hexdigest()
        if got != digest:
            fail(f"{name}.wasm differs from the module that answered the proposals")

    host = Host(args.host, args.module, args.jobs)
    cases = [(P, [float.fromhex(x) for x in r["lower"]], [float.fromhex(x) for x in r["upper"]], r["n"])
             for r in rows]
    replies = host.calls(cases)
    sep = json.loads(subprocess.run(["node", str(HERE / "separate.mjs"), args.components],
                                    input=json.dumps({"params": hexes, "rows": rows}),
                                    capture_output=True, text=True, check=True).stdout)

    def corrupt(rep):
        s, node, b, e, r = rep
        if args.fault == "status" and s == 2:
            return 0, node, b, e, r
        if args.fault == "bound" and s in (0, 2):
            return s, node, bits(word(b) / 2), e, r
        if args.fault == "node" and s == 4:
            return s, node + 1, b, e, r
        if args.fault == "words" and s in (1, 3, 4):
            return s, node, bits(1.0), e, r
        if args.fault == "accept" and s in (0, 2):
            return 3, 0, 0, 0, 0
        return rep

    print("   N    m  s  B                      E                      R                    allocs")
    for r, (rep, held), s in zip(rows, replies, sep, strict=True):
        rep = corrupt(rep)
        stored = (r["reply"][0], r["reply"][1], *(bits(float.fromhex(x)) for x in r["reply"][2:]))
        separate = (s["reply"][0], s["reply"][1], *(int(x, 16) for x in s["reply"][2:]))
        if rep != stored:
            fail(f"N={r['n']} m={r['m']}: report differs from the stored reply")
        if rep != separate:
            fail(f"N={r['n']} m={r['m']}: report differs from the separate exports")
        if held != 3:
            fail(f"N={r['n']} m={r['m']}: {held} blocks left, not the 3 arguments")
        if rep[0] in (0, 2):
            certificate(r, s["arrays"], rep, fail)
        print(f"{r['n']:4d} {r['m']:4d}  {rep[0]}  {word(rep[2]):.17g}  {word(rep[3]):.17g}  "
              f"{word(rep[4]):.17g}")

    # Changed inputs: malformed, unconfirmed, and failed calculations.
    base = rows[0]
    lo = [float.fromhex(x) for x in base["lower"]]
    up = [float.fromhex(x) for x in base["upper"]]
    n, m = base["n"], base["m"]
    mid = m // 2

    def put(xs, i, v):
        ys = list(xs)
        ys[i] = v
        return ys

    malformed = [(P[:-1], lo, up, n), (P + [0.0], lo, up, n), (put(P, 9, math.nan), lo, up, n),
                 (put(P, 600, math.inf), lo, up, n), (P, lo[:-1], up, n), (P, lo[:-1], up[:-1], n),
                 (P, lo + [0.0], up + [0.0], n), (P, [], [], n), (P, [0.0] * 4, [0.0] * 4, n),
                 (P, [0.0] * 514, [0.0] * 514, n), (P, lo, up, 16), (P, lo, up, 1000), (P, lo, up, 4096),
                 (P, put(lo, 3, math.nan), up, n), (P, lo, put(up, 5, math.inf), n),
                 (P, put(lo, mid, up[mid] + 1.0), up, n), (P, put(lo, 0, 1e-3), up, n),
                 (P, lo, put(up, 0, -1e-3), n), (P, put(lo, m, 1e-3), up, n), (P, lo, put(up, m, -1e-3), n)]
    unconfirmed = [((P, lo, put(up, mid, lo[mid]), n), mid), ((P, put(lo, mid, up[mid]), up, n), mid)]
    failed = [((put(P, 0, 1e300), lo, up, n), 0), ((P, lo, put(up, 1, 1.7e308), n), 1)]
    changed = host.calls(malformed + [c for c, _ in unconfirmed] + [c for c, _ in failed])
    replies2 = [corrupt(rep) for rep, _ in changed]
    for i, rep in enumerate(replies2[:len(malformed)]):
        if rep != (1, 0, 0, 0, 0):
            fail(f"malformed input {i}: report {rep}")
    for (case, node), rep in zip(unconfirmed, replies2[len(malformed):len(malformed) + 2]):
        if rep != (4, node, 0, 0, 0):
            fail(f"unconfirmed proposal at node {node}: report {rep}")
    for (case, node), rep in zip(failed, replies2[len(malformed) + 2:]):
        if rep != (3, node, 0, 0, 0):
            fail(f"failed calculation: report {rep}, expected node {node}")
    print(f"changed inputs: {len(malformed)} malformed, {len(unconfirmed)} unconfirmed, "
          f"{len(failed)} failed calculations")

    if args.fault:
        if violations:
            print(f"fault {args.fault}: detected with {len(violations)} violations")
            return 0
        print(f"fault {args.fault}: not detected")
        return 1
    for v in violations:
        print("violation:", v)
    return 1 if violations else 0


if __name__ == "__main__":
    sys.exit(main())
