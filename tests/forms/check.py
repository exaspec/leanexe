# /// script
# requires-python = ">=3.12"
# ///
"""The affine-form module against exact rational arithmetic.

Calls the exports of build/verified/libforms.wasm in the Wasmtime host and checks each result with
Python's fractions, which read every binary64 word as its exact value.  For formAffine the clauses
of FormAffineSpec of Library/Numerics/Interval/AffineForms/Spec.lean, transcribed here: status 3
exactly for input that is not ValidFormAffine; for status 0 the sizes, finite results, residual
radii at least 0, the inequality r'_j >= sum_k |W_jk| r_k + |c'_j - C_j| + sum_i |g'_ji - G_ji| h_i
against the exact centers C and coefficients G, which gives the representation of W F + b for
every represented F (represents_affine), the distances of the centers and coefficients, and the
bound of the residual radii; and acceptance of valid input of moderate magnitude.  For formRange
the clauses of FormRangeSpec: status 3 exactly for invalid forms; for status 0 ends in order with
lo_j <= c_j - rho_j and c_j + rho_j <= hi_j, which gives the inclusion of every represented
function, and their distances; and acceptance.  The corpus holds random dyadic forms, the
difference x - x, signed zeros, subnormals, values near the overflow threshold, zero sizes, and
invalid input.  Dependency examples compare the forms with the interval affine map of the module
liblinalgaffine and with the exact range: x - x, a sum and difference of correlated
coordinates, and networks of linear layers.  The comparison prints widths and the part of each
width that comes from rounding, and asserts no order between the two methods.  With --fault NAME
the results are corrupted before the checks (residual: a residual radius of formAffine halved;
range: a lower end of formRange raised to the center), and the run succeeds only when the checks
detect the fault.  For formTanh the clauses of FormTanhSpec: the statuses, sizes, finite results,
acceptance of moderate forms, and the representation of tanh of the represented function, checked at
sampled points of the box and residual with enclosures of tanh from the Taylor series of exp; then
the widths of forms through tanh against interval propagation through the tanh of the module
libjets on tanh(x) - tanh(x), tanh(x) - x, and a network of two tanh layers (fault tanh:
the residual radii of formTanh halved).  Usage: uv run tests/forms/check.py [--jobs N] HOST FORMS
LINALG JETS [--fault NAME].  It runs N calls at a time with --jobs N and four without.  Fails on
any violated clause."""
import argparse
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

INF = float("inf")
NAN = float("nan")
FORMS = "list:i64,array-u64,array-u64,array-u64"
IVEC = "list:i64,array-u64,array-u64"
T29 = 2 ** 29


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def arr(xs) -> str:
    return "array-u64:" + ",".join(str(bits(x)) for x in xs)


def parse(out: str, k: int):
    w = out.strip().split("\n")
    arrays = [[unbits(int(x)) for x in line.strip()[1:-1].split(",")] if line.strip() != "[]"
              else [] for line in w[1:1 + k]]
    return int(w[0]), arrays


class Session:
    """Calls of exports, `jobs` at a time, on modules that the host compiles once to .cwasm
    files."""

    def __init__(self, host: str, fault: str | None, jobs: int):
        self.host, self.fault, self.jobs = host, fault, jobs
        self.modules: dict[str, str] = {}
        self.calls: list[tuple[str, list[str]]] = []

    def module(self, path: str) -> str:
        if path not in self.modules:
            out = str(Path(path).with_suffix(".cwasm"))
            subprocess.run([self.host, "compile", path, out], check=True)
            self.modules[path] = out
        return self.modules[path]

    def add(self, path: str, name: str, kind: str, args: list[str]) -> int:
        self.calls.append((name, [self.host, "call", self.module(path), name, kind] + args))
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
    w = out.strip().split("\n")
    if fault == "residual" and name == "formAffine" and w[0] == "0" and w[3] != "[]":
        r = [unbits(int(x)) for x in w[3].strip()[1:-1].split(",")]
        r[0] = r[0] / 2
        w[3] = "[" + ", ".join(str(bits(x)) for x in r) + "]"
    elif fault == "tanh" and name == "formTanh" and w[0] == "0" and w[3] != "[]":
        r = [unbits(int(x)) / 2 for x in w[3].strip()[1:-1].split(",")]
        w[3] = "[" + ", ".join(str(bits(x)) for x in r) + "]"
    elif fault == "range" and name == "formRange" and w[0] == "0" and w[1] != "[]":
        lo = [unbits(int(x)) for x in w[1].strip()[1:-1].split(",")]
        hi = [unbits(int(x)) for x in w[2].strip()[1:-1].split(",")]
        lo[0] = (lo[0] + hi[0]) / 2
        w[1] = "[" + ", ".join(str(bits(x)) for x in lo) + "]"
    return "\n".join(w) + "\n"


failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def fin(x: float) -> bool:
    return math.isfinite(x)


# ---- The predicates and quantities of Spec.lean -------------------------------------------------

def valid_forms(c, g, r, h, n: int, p: int) -> bool:
    return (n + p < T29 and len(c) == n and len(g) == p * n and len(r) == n and len(h) == p
            and all(fin(x) for x in c + g) and all(fin(x) and x >= 0 for x in r + h))


def valid_affine(W, b, c, g, r, h, m: int, n: int, p: int) -> bool:
    return (m < T29 and len(W) == m * n and len(b) == m and all(fin(x) for x in W + b)
            and valid_forms(c, g, r, h, n, p))


E49, E1071, E1042, E20 = Q(1, 2 ** 49), Q(1, 2 ** 1071), Q(1, 2 ** 1042), Q(1, 2 ** 20)


def exact_affine(W, b, c, g, m: int, n: int, p: int):
    """The exact centers, coefficients, and the distances of Spec.lean."""
    Wq = [[Q(W[j * n + k]) for k in range(n)] for j in range(m)]
    C = [sum((Wq[j][k] * Q(c[k]) for k in range(n)), Q(0)) + Q(b[j]) for j in range(m)]
    G = [[sum((Wq[j][k] * Q(g[i * n + k]) for k in range(n)), Q(0)) for i in range(p)]
         for j in range(m)]
    cmag = [sum((abs(Wq[j][k]) * abs(Q(c[k])) for k in range(n)), Q(0)) + abs(Q(b[j]))
            for j in range(m)]
    gmag = [[sum((abs(Wq[j][k]) * abs(Q(g[i * n + k])) for k in range(n)), Q(0)) for i in range(p)]
            for j in range(m)]
    cdist = [(n + 1) * (cmag[j] * E49 + E1071) for j in range(m)]
    gdist = [[(n + 1) * (gmag[j][i] * E49 + E1071) for i in range(p)] for j in range(m)]
    return Wq, C, G, cmag, gmag, cdist, gdist


def check_affine(args, out: str, label: str) -> dict | None:
    W, b, c, g, r, h, m, n, p = args
    st, (c2, g2, r2) = parse(out, 3)
    ok = valid_affine(W, b, c, g, r, h, m, n, p)
    if st not in (0, 1, 3):
        fail(f"{label}: status {st}")
        return None
    if (st == 3) != (not ok):
        fail(f"{label}: status {st} for {'valid' if ok else 'invalid'} input")
        return None
    if st != 0:
        if c2 or g2 or r2:
            fail(f"{label}: status {st} with nonempty arrays")
    Wq, C, G, cmag, gmag, cdist, gdist = exact_affine(W, b, c, g, m, n, p) if ok else ([],) * 7
    budget = []
    if ok:
        for j in range(m):
            prop = sum((abs(Wq[j][k]) * Q(r[k]) for k in range(n)), Q(0))
            budget.append(prop + 3 * cdist[j] + sum((3 * gdist[j][i] * Q(h[i]) for i in range(p)), Q(0)))
        if all(cmag[j] <= Q(2) ** 897 and all(x <= Q(2) ** 897 for x in gmag[j])
               and budget[j] <= Q(2) ** 897 for j in range(m)) and st != 0:
            fail(f"{label}: valid input of moderate magnitude has status {st}")
    if st != 0:
        return None
    if len(c2) != m or len(g2) != p * m or len(r2) != m:
        fail(f"{label}: sizes {len(c2)}, {len(g2)}, {len(r2)}")
        return None
    if not all(fin(x) for x in c2 + g2 + r2) or not all(x >= 0 for x in r2):
        fail(f"{label}: nonfinite result or negative residual radius")
        return None
    info = {"rounding": [], "prop": []}
    for j in range(m):
        prop = sum((abs(Wq[j][k]) * Q(r[k]) for k in range(n)), Q(0))
        need = prop + abs(Q(c2[j]) - C[j]) + sum(
            (abs(Q(g2[i * m + j]) - G[j][i]) * Q(h[i]) for i in range(p)), Q(0))
        if Q(r2[j]) < need:
            fail(f"{label}: output {j}: residual radius {r2[j]!r} below the required {float(need)!r}")
        if abs(Q(c2[j]) - C[j]) > cdist[j]:
            fail(f"{label}: output {j}: center beyond centerDist")
        for i in range(p):
            if abs(Q(g2[i * m + j]) - G[j][i]) > gdist[j][i]:
                fail(f"{label}: output {j}: coefficient {i} beyond coefDist")
        if Q(r2[j]) > budget[j] * (1 + E20) + E1042:
            fail(f"{label}: output {j}: residual radius beyond the budget")
        info["rounding"].append(Q(r2[j]) - prop)
        info["prop"].append(prop)
    info["c"], info["g"], info["r"] = c2, g2, r2
    return info


def radius(g, r, h, m: int, p: int, j: int) -> Q:
    return sum((abs(Q(g[i * m + j])) * Q(h[i]) for i in range(p)), Q(0)) + Q(r[j])


def check_range(args, out: str, label: str):
    c, g, r, h, m, p = args
    st, (lo, hi) = parse(out, 2)
    ok = valid_forms(c, g, r, h, m, p)
    if st not in (0, 1, 3) or (st == 3) != (not ok):
        fail(f"{label}: status {st} for {'valid' if ok else 'invalid'} forms")
        return None
    if ok and st != 0 and all(abs(Q(c[j])) + radius(g, r, h, m, p, j) <= Q(2) ** 897
                              for j in range(m)):
        fail(f"{label}: valid forms of moderate magnitude have status {st}")
    if st != 0:
        if lo or hi:
            fail(f"{label}: status {st} with nonempty arrays")
        return None
    if len(lo) != m or len(hi) != m or not all(fin(x) for x in lo + hi):
        fail(f"{label}: sizes or nonfinite ends")
        return None
    for j in range(m):
        rho = radius(g, r, h, m, p, j)
        cj = Q(c[j])
        dist = (p + 2) * ((abs(cj) + rho) * E49 + E1071)
        if not (Q(lo[j]) <= cj - rho and cj + rho <= Q(hi[j]) and lo[j] <= hi[j]):
            fail(f"{label}: form {j}: [{lo[j]!r}, {hi[j]!r}] does not contain the range of "
                 "the form")
        if abs(Q(lo[j]) - (cj - rho)) > dist or abs(Q(hi[j]) - (cj + rho)) > dist:
            fail(f"{label}: form {j}: ends beyond rangeDist")
    return lo, hi


# ---- The corpus ---------------------------------------------------------------------------------

def dyadic(rng: random.Random, scale: int) -> float:
    return rng.randint(-2 ** 12, 2 ** 12) / 2 ** rng.randint(0, scale)


def corpus(rng: random.Random):
    """Random valid input, crafted edge cases, and invalid input for formAffine."""
    cases = []
    for _ in range(60):
        m, n, p = rng.randint(0, 4), rng.randint(0, 4), rng.randint(0, 3)
        W = [dyadic(rng, 10) for _ in range(m * n)]
        b = [dyadic(rng, 10) for _ in range(m)]
        c = [dyadic(rng, 10) for _ in range(n)]
        g = [dyadic(rng, 10) if rng.random() < 0.8 else 0.0 for _ in range(p * n)]
        r = [abs(dyadic(rng, 14)) if rng.random() < 0.6 else 0.0 for _ in range(n)]
        h = [abs(dyadic(rng, 8)) if rng.random() < 0.9 else 0.0 for _ in range(p)]
        cases.append((W, b, c, g, r, h, m, n, p))
    tiny, sub = 5e-324, 2.2250738585072014e-308
    big = 1.7976931348623157e308
    cases += [
        ([1.0, -1.0], [0.0], [0.75, 0.75], [1.0, 1.0], [0.0, 0.0], [0.5], 1, 2, 1),
        ([-0.0, tiny], [-0.0], [tiny, -0.0], [-0.0, tiny], [0.0, -0.0], [1.0], 1, 2, 1),
        ([sub, -sub], [sub], [sub, tiny], [1.0, -1.0], [tiny, 0.0], [sub], 1, 2, 1),
        ([1.0, math.nextafter(1.0, 2.0)], [0.0], [1.0, -1.0], [1.0, -1.0], [0.0, 0.0], [1.0], 1, 2, 1),
        ([1e100, -1e100], [1e200], [1e100, 1e100], [1e100, -1e100], [1e100, 1e100], [1e50], 1, 2, 1),
        ([2.0 ** 440], [0.0], [2.0 ** 450], [2.0 ** 440], [0.0], [1.0], 1, 1, 1),
        ([1e300], [0.0], [1e300], [1.0], [0.0], [1.0], 1, 1, 1),
        ([1e300], [0.0], [1.0], [1e300], [0.0], [1.0], 1, 1, 1),
        ([1.0], [0.0], [1.0], [1.0], [big], [1.0], 1, 1, 1),
        ([1.0, 1.0], [big], [big, big], [], [0.0, 0.0], [], 1, 2, 0),
        ([], [], [1.0], [1.0], [0.0], [0.5], 0, 1, 1),
        ([], [0.5, -0.25], [], [], [], [1.0], 2, 0, 1),
        ([], [], [], [], [], [], 0, 0, 0),
        ([3.0, -1.0], [1.0], [1.0, 2.0], [], [0.5, 0.25], [], 1, 2, 0),
        ([1.0], [0.0], [1.0], [1.0], [-1.0], [1.0], 1, 1, 1),
        ([1.0], [0.0], [1.0], [1.0], [1.0], [-0.5], 1, 1, 1),
        ([NAN], [0.0], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
        ([1.0], [INF], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
        ([1.0], [0.0], [1.0], [-INF], [0.0], [1.0], 1, 1, 1),
        ([1.0], [0.0], [1.0], [1.0], [0.0], [NAN], 1, 1, 1),
        ([1.0, 1.0], [0.0], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
        ([1.0], [0.0], [1.0], [1.0, 2.0], [0.0], [1.0], 1, 1, 1),
        ([1.0], [0.0, 0.0], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
        ([], [], [], [], [], [], 0, T29 // 2, T29 // 2),
        ([], [], [], [], [], [], T29, 0, 0),
        ([], [], [], [], [], [], 2 ** 63, 2 ** 63, 0),
    ]
    return cases


def range_corpus(rng: random.Random):
    cases = []
    for _ in range(40):
        m, p = rng.randint(0, 4), rng.randint(0, 3)
        c = [dyadic(rng, 10) for _ in range(m)]
        g = [dyadic(rng, 10) for _ in range(p * m)]
        r = [abs(dyadic(rng, 14)) for _ in range(m)]
        h = [abs(dyadic(rng, 8)) for _ in range(p)]
        cases.append((c, g, r, h, m, p))
    cases += [
        ([-0.0], [-0.0], [0.0], [5e-324], 1, 1),
        ([1.7e308], [1e308], [0.0], [1.0], 1, 1),
        ([1e300], [1e300], [0.0], [1.0], 1, 1),
        ([1.0, -2.0], [], [0.5, 0.0], [], 2, 0),
        ([], [], [], [1.0], 0, 1),
        ([1.0], [1.0], [0.0], [-1.0], 1, 1),
        ([1.0], [1.0], [NAN], [1.0], 1, 1),
        ([INF], [1.0], [0.0], [1.0], 1, 1),
        ([1.0], [1.0, 2.0], [0.0], [1.0], 1, 1),
        ([], [], [], [], 2 ** 62, 2 ** 62),
    ]
    return cases


# ---- Dependency examples and networks -----------------------------------------------------------

def identity_forms(center, half):
    """The forms x_k = c_k + t_k of a box, |t_k| <= h_k, stored by variable."""
    n = len(center)
    g = [1.0 if i == k else 0.0 for i in range(n) for k in range(n)]
    return list(center), g, [0.0] * n, list(half)


def exact_box_range(M, b, center, half):
    """The exact range of M x + b over the box: center image plus and minus sum |M_jk| h_k."""
    out = []
    for j in range(len(M)):
        mid = sum((M[j][k] * Q(center[k]) for k in range(len(center))), Q(0)) + b[j]
        rad = sum((abs(M[j][k]) * Q(half[k]) for k in range(len(center))), Q(0))
        out.append((mid - rad, mid + rad))
    return out


def run_network(S: Session, forms: str, linalg: str, layers, center, half, label: str):
    """Propagates the box through the affine layers with formAffine and formRange and with
    intervalAffine, and returns the widths with the exact widths."""
    n = len(center)
    c, g, r, h = identity_forms(center, half)
    lo = [x - y for x, y in zip(center, half)]
    hi = [x + y for x, y in zip(center, half)]
    if any(Q(lo[k]) != Q(center[k]) - Q(half[k]) or Q(hi[k]) != Q(center[k]) + Q(half[k])
           for k in range(n)):
        raise SystemExit(f"{label}: box ends must be exact")
    p = n
    for (W, b) in layers:
        m = len(b)
        k = S.add(forms, "formAffine", FORMS, [arr(W), arr(b), arr(c), arr(g), arr(r), arr(h),
                                                f"i64:{m}", f"i64:{n}", f"i64:{p}"])
        q = S.add(linalg, "intervalAffine", IVEC, [arr(W), arr(b), arr(lo), arr(hi), f"i64:{m}",
                                                   f"i64:{n}"])
        out = S.run()
        info = check_affine((W, b, c, g, r, h, m, n, p), out[k], f"{label} layer")
        st, (lo, hi) = parse(out[q], 2)
        if info is None or st != 0:
            fail(f"{label}: a layer was not accepted")
            return None
        c, g, r = info["c"], info["g"], info["r"]
        n = m
    k = S.add(forms, "formRange", IVEC, [arr(c), arr(g), arr(r), arr(h), f"i64:{n}", f"i64:{p}"])
    out = S.run()
    rng_ = check_range((c, g, r, h, n, p), out[k], f"{label} range")
    if rng_ is None:
        fail(f"{label}: the range was not accepted")
        return None
    flo, fhi = rng_
    # the exact composite map
    M = [[Q(1) if i == k else Q(0) for k in range(p)] for i in range(p)]
    bb = [Q(0)] * p
    for (W, b) in layers:
        m, nn = len(b), len(M)
        Wq = [[Q(W[j * nn + k]) for k in range(nn)] for j in range(m)]
        M = [[sum((Wq[j][k] * M[k][i] for k in range(nn)), Q(0)) for i in range(p)] for j in range(m)]
        bb = [sum((Wq[j][k] * bb[k] for k in range(nn)), Q(0)) + Q(b[j]) for j in range(m)]
    ex = exact_box_range(M, bb, center, half)
    rows = []
    for j in range(n):
        e_lo, e_hi = ex[j]
        if not (Q(flo[j]) <= e_lo and e_hi <= Q(fhi[j])):
            fail(f"{label}: the forms' range does not contain the exact range at output {j}")
        if not (Q(lo[j]) <= e_lo and e_hi <= Q(hi[j])):
            fail(f"{label}: the interval range does not contain the exact range at output {j}")
        rows.append((float(e_hi - e_lo), float(Q(fhi[j]) - Q(flo[j])), float(Q(hi[j]) - Q(lo[j])),
                     float(2 * Q(r[j]))))
    return rows


def network_layers(rng: random.Random, sizes, scale: int):
    layers = []
    for a, b_ in zip(sizes, sizes[1:]):
        W = [rng.randint(-64, 64) / 2 ** scale for _ in range(a * b_)]
        bias = [rng.randint(-64, 64) / 2 ** 6 for _ in range(b_)]
        layers.append((W, bias))
    return layers


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("host")
    parser.add_argument("forms")
    parser.add_argument("linalg")
    parser.add_argument("jets")
    parser.add_argument("--fault")
    args = parser.parse_args()
    host, forms, linalg, jets, fault = args.host, args.forms, args.linalg, args.jets, args.fault
    rng = random.Random(17)
    S = Session(host, fault, args.jobs)
    acases = corpus(rng)
    ids = [S.add(forms, "formAffine", FORMS, [arr(W), arr(b), arr(c), arr(g), arr(r), arr(h),
                                              f"i64:{m}", f"i64:{n}", f"i64:{p}"])
           for (W, b, c, g, r, h, m, n, p) in acases]
    rcases = range_corpus(rng)
    rids = [S.add(forms, "formRange", IVEC, [arr(c), arr(g), arr(r), arr(h), f"i64:{m}", f"i64:{p}"])
            for (c, g, r, h, m, p) in rcases]
    out = S.run()
    statuses = {0: 0, 1: 0, 3: 0}
    for i, case in zip(ids, acases):
        check_affine(case, out[i], f"formAffine case {i}")
        statuses[int(out[i].split()[0])] = statuses.get(int(out[i].split()[0]), 0) + 1
    rstat = {0: 0, 1: 0, 3: 0}
    for i, case in zip(rids, rcases):
        check_range(case, out[i], f"formRange case {i - len(ids)}")
        rstat[int(out[i].split()[0])] = rstat.get(int(out[i].split()[0]), 0) + 1
    print(f"formAffine: {len(acases)} cases, statuses {statuses}")
    print(f"formRange: {len(rcases)} cases, statuses {rstat}")

    print("Dependency examples and networks: exact width, forms width, interval width, 2 r")
    examples = [
        ("x - x on [1/4, 5/4]", [([1.0, 1.0], [0.0, 0.0]), ([1.0, -1.0], [0.0])], [0.75], [0.5]),
        ("(x + y, x - y), then their sum, on [0, 1]^2",
         [([1.0, 1.0, 1.0, -1.0], [0.0, 0.0]), ([1.0, 1.0], [0.0])], [0.5, 0.5], [0.5, 0.5]),
        ("x - x on [1e6 - 1, 1e6 + 1]", [([1.0, 1.0], [0.0, 0.0]), ([1.0, -1.0], [0.0])],
         [1e6], [1.0]),
    ]
    for label, layers, center, half in examples:
        rows = run_network(S, forms, linalg, layers, center, half, label)
        if rows:
            for e, f, iv, rr in rows:
                print(f"  {label}: {e:.6g}, {f:.6g}, {iv:.6g}, {rr:.3g}")
    for depth, scale in [(2, 5), (3, 5), (4, 6), (6, 6)]:
        sizes = [4] + [6] * (depth - 1) + [2]
        layers = network_layers(rng, sizes, scale)
        center = [rng.randint(-8, 8) / 8 for _ in range(4)]
        half = [1 / 16] * 4
        label = f"linear network {'-'.join(map(str, sizes))}"
        rows = run_network(S, forms, linalg, layers, center, half, label)
        if rows:
            for e, f, iv, rr in rows:
                print(f"  {label}: {e:.6g}, {f:.6g}, {iv:.6g}, {rr:.3g}")

    run_tanh_checks(S, forms, linalg, jets, rng)

    # times of single calls, host startup included, against a call with no outputs
    print("Times of one call in the host, startup included (seconds):")
    for size in (0, 16, 64):
        m = n = p = size
        W = [rng.randint(-64, 64) / 64 for _ in range(m * n)]
        b = [0.0] * m
        c, g, r, h = identity_forms([0.5] * n, [1 / 16] * n)
        lo = [0.5 - 1 / 16] * n
        hi = [0.5 + 1 / 16] * n
        for name, args, kind, path in [
                ("formAffine", [arr(W), arr(b), arr(c), arr(g), arr(r), arr(h), f"i64:{m}",
                                f"i64:{n}", f"i64:{p}"], FORMS, forms),
                ("intervalAffine", [arr(W), arr(b), arr(lo), arr(hi), f"i64:{m}", f"i64:{n}"],
                 IVEC, linalg)]:
            t0 = time.perf_counter()
            subprocess.run([host, "call", S.module(path), name, kind] + args, capture_output=True,
                           check=True)
            t1 = time.perf_counter()
            print(f"  {name}, m = n = p = {size}: {t1 - t0:.3f}")

    for message in failures[:40]:
        print("FAIL", message)
    print(f"{len(failures)} failures")
    if fault:
        return 0 if failures else 1
    return 1 if failures else 0


# ---- Forms through tanh -------------------------------------------------------------------------

def outward_q(lo_: Q, hi_: Q, bits_: int = 200) -> tuple[Q, Q]:
    sc = 2 ** bits_
    return Q(math.floor(lo_ * sc), sc), Q(math.ceil(hi_ * sc), sc)


def exp_interval(q: Q) -> tuple[Q, Q]:
    k = 0
    while abs(q) > Q(1, 2) * 2 ** k:
        k += 1
    r = q / 2 ** k
    s_, term = Q(0), Q(1)
    for i in range(40):
        s_ += term
        term = term * r / (i + 1)
    rem = 2 * abs(term)
    lo_, hi_ = outward_q(s_ - rem, s_ + rem)
    for _ in range(k):
        lo_, hi_ = outward_q(lo_ * lo_, hi_ * hi_)
    return lo_, hi_


def tanh_q(q: Q) -> tuple[Q, Q]:
    """An enclosure of tanh q: Taylor series of exp, q - q^3/3 <= tanh q <= q near 0, and
    [1 - 2^-56, 1] beyond 20."""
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


def tanh_box(lo_: Q, hi_: Q) -> tuple[Q, Q]:
    return tanh_q(lo_)[0], tanh_q(hi_)[1]


def radius_q(g, r, h, m: int, p: int, j: int) -> Q:
    return sum((abs(Q(g[i * m + j])) * Q(h[i]) for i in range(p)), Q(0)) + Q(r[j])


def check_tanh(args, out: str, label: str, rng: random.Random, samples: int = 6) -> dict | None:
    c, g, r, h, m, p = args
    st, (c2, g2, r2) = parse(out, 3)
    ok = valid_forms(c, g, r, h, m, p)
    if st not in (0, 1, 3) or (st == 3) != (not ok):
        fail(f"{label}: formTanh status {st} for {'valid' if ok else 'invalid'} forms")
        return None
    if st != 0:
        if c2 or g2 or r2:
            fail(f"{label}: status {st} with nonempty arrays")
        if ok and all(abs(Q(c[j])) + radius_q(g, r, h, m, p, j) <= Q(2) ** 400 for j in range(m)) \
                and all(abs(Q(x)) <= Q(2) ** 400 for x in g) and all(Q(x) <= Q(2) ** 400 for x in h):
            fail(f"{label}: moderate forms have status {st}")
        return None
    if len(c2) != m or len(g2) != p * m or len(r2) != m or \
            not all(fin(x) for x in c2 + g2 + r2) or not all(x >= 0 for x in r2):
        fail(f"{label}: sizes, nonfinite results, or a negative radius")
        return None
    for j in range(m):
        if abs(Q(c[j])) + radius_q(g, r, h, m, p, j) > 60:
            continue
        points = [[Q(0)] * p]
        for _ in range(samples):
            points.append([Q(rng.choice([-1, 1, rng.randint(-8, 8) / 8])) * Q(h[i]) for i in range(p)])
        for t in points:
            lin = Q(c[j]) + sum((Q(g[i * m + j]) * t[i] for i in range(p)), Q(0))
            lin2 = Q(c2[j]) + sum((Q(g2[i * m + j]) * t[i] for i in range(p)), Q(0))
            for e in (-Q(r[j]), Q(0), Q(r[j])):
                th = tanh_q(lin + e)
                if th[0] - lin2 > Q(r2[j]) or lin2 - th[1] > Q(r2[j]):
                    fail(f"{label}: form {j} does not represent tanh at a sampled point")
    return {"c": c2, "g": g2, "r": r2}


def ibp_layer(S: Session, jets: str, W, b, lo, hi):
    """The value intervals of tanh (W x + b) for x in [lo, hi] from jetLayer of libjets, with
    derivative boxes of zeros."""
    m, n = len(b), len(lo)
    k = S.add(jets, "jetLayer", "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64",
              [arr(W), arr(b), arr(lo), arr(hi), arr([0.0] * n), arr([0.0] * n), arr([0.0] * n),
               arr([0.0] * n), f"i64:{m}", f"i64:{n}"])
    st, arrays = parse(S.run()[k], 6)
    return st, arrays[0], arrays[1]


def ibp_affine(S: Session, linalg: str, W, b, lo, hi):
    m, n = len(b), len(lo)
    k = S.add(linalg, "intervalAffine", IVEC, [arr(W), arr(b), arr(lo), arr(hi), f"i64:{m}",
                                               f"i64:{n}"])
    st, (l2, h2) = parse(S.run()[k], 2)
    return st, l2, h2


def forms_call(S: Session, forms: str, name: str, args: list[str], k: int):
    i = S.add(forms, name, FORMS if name != "formRange" else IVEC, args)
    return parse(S.run()[i], k)


def run_tanh_checks(S: Session, forms: str, linalg: str, jets: str, rng: random.Random) -> None:
    # the clauses on a corpus
    corpus_t = []
    for _ in range(40):
        m, p = rng.randint(0, 3), rng.randint(0, 3)
        c = [dyadic(rng, 6) for _ in range(m)]
        g = [dyadic(rng, 8) for _ in range(p * m)]
        r = [abs(dyadic(rng, 10)) for _ in range(m)]
        h = [abs(dyadic(rng, 6)) for _ in range(p)]
        corpus_t.append((c, g, r, h, m, p))
    corpus_t += [([0.5], [1.0], [0.0], [0.25], 1, 1), ([25.0, -30.0], [1.0, 2.0], [0.5, 0.0], [1.0], 2, 1),
                 ([], [], [], [1.0], 0, 1), ([1.0, -2.0], [], [0.5, 0.0], [], 2, 0),
                 ([1.7e308], [1.7e308], [0.0], [1.0], 1, 1), ([0.5], [1.0], [-1.0], [0.25], 1, 1),
                 ([NAN], [1.0], [0.0], [0.25], 1, 1), ([0.5], [1.0, 2.0], [0.0], [0.25], 1, 1)]
    ids = [S.add(forms, "formTanh", FORMS, [arr(c), arr(g), arr(r), arr(h), f"i64:{m}", f"i64:{p}"])
           for (c, g, r, h, m, p) in corpus_t]
    out = S.run()
    st = {0: 0, 1: 0, 3: 0}
    for i, case in zip(ids, corpus_t):
        check_tanh(case, out[i], f"formTanh case {i}", rng)
        st[int(out[i].split()[0])] += 1
    print(f"formTanh: {len(corpus_t)} cases, statuses {st}")

    print("tanh(x) - tanh(x), tanh(x) - x, and a tanh network: center, radius, exact or sampled width, "
          "forms width, interval width")
    for cx in (0.0, 0.5):
        for d in (1.0, 0.25, 1 / 16, 1 / 64):
            lo, hi = cx - d, cx + d
            # forms: x, then (x, x), then tanh, then the difference
            fc, fg, fr, fh = [cx], [1.0], [0.0], [d]
            s2, (c2, g2, r2) = forms_call(S, forms, "formAffine", [arr([1.0, 1.0]), arr([0.0, 0.0]),
                arr(fc), arr(fg), arr(fr), arr(fh), "i64:2", "i64:1", "i64:1"], 3)
            s3, (c3, g3, r3) = forms_call(S, forms, "formTanh", [arr(c2), arr(g2), arr(r2), arr(fh),
                "i64:2", "i64:1"], 3)
            check_tanh((c2, g2, r2, fh, 2, 1), forms_out(s3, c3, g3, r3), f"tanh of (x, x) at {cx}, {d}", rng)
            s4, (c4, g4, r4) = forms_call(S, forms, "formAffine", [arr([1.0, -1.0]), arr([0.0]),
                arr(c3), arr(g3), arr(r3), arr(fh), "i64:1", "i64:2", "i64:1"], 3)
            s5, (l5, h5) = forms_call(S, forms, "formRange", [arr(c4), arr(g4), arr(r4), arr(fh),
                "i64:1", "i64:1"], 2)
            # intervals: tanh of (x, x), then the difference
            t1, tl, th = ibp_layer(S, jets, [1.0, 1.0], [0.0, 0.0], [lo], [hi])
            t2, dl, dh = ibp_affine(S, linalg, [1.0, -1.0], [0.0], tl, th)
            if 0 in (s2, s3, s4, s5, t1, t2) and not all(x == 0 for x in (s2, s3, s4, s5, t1, t2)):
                fail(f"tanh(x) - tanh(x) at {cx}, {d}: a step was rejected")
                continue
            if not (Q(l5[0]) <= 0 <= Q(h5[0])) or not (Q(dl[0]) <= 0 <= Q(dh[0])):
                fail(f"tanh(x) - tanh(x) at {cx}, {d}: 0 not enclosed")
            fw, iw = float(Q(h5[0]) - Q(l5[0])), float(Q(dh[0]) - Q(dl[0]))
            print(f"  tanh(x) - tanh(x), {cx}, {d}: 0, {fw:.4g}, {iw:.4g}")
            # tanh(x) - x: the tanh form stacked with the form of x
            s6, (c6, g6, r6) = forms_call(S, forms, "formTanh", [arr(fc), arr(fg), arr(fr), arr(fh),
                "i64:1", "i64:1"], 3)
            s7, (c7, g7, r7) = forms_call(S, forms, "formAffine", [arr([1.0, -1.0]), arr([0.0]),
                arr([c6[0], cx]), arr([g6[0], 1.0]), arr([r6[0], 0.0]), arr(fh), "i64:1", "i64:2",
                "i64:1"], 3)
            s8, (l8, h8) = forms_call(S, forms, "formRange", [arr(c7), arr(g7), arr(r7), arr(fh),
                "i64:1", "i64:1"], 2)
            t3, ul, uh = ibp_layer(S, jets, [1.0], [0.0], [lo], [hi])
            t4, el, eh = ibp_affine(S, linalg, [1.0, -1.0], [0.0], [ul[0], lo], [uh[0], hi])
            # exact range of tanh(x) - x, which decreases
            top, bot = tanh_q(Q(lo))[1] - Q(lo), tanh_q(Q(hi))[0] - Q(hi)
            if not (Q(l8[0]) <= bot and top <= Q(h8[0])) or not (Q(el[0]) <= bot and top <= Q(eh[0])):
                fail(f"tanh(x) - x at {cx}, {d}: the exact range is not enclosed")
            print(f"  tanh(x) - x, {cx}, {d}: {float(top - bot):.4g}, "
                  f"{float(Q(h8[0]) - Q(l8[0])):.4g}, {float(Q(eh[0]) - Q(el[0])):.4g}")
    # a network of two tanh layers and a linear output
    W1 = [1.0, -0.5, 0.75, 1.25, -1.5, 0.5, 0.25, -1.0]
    b1 = [0.25, -0.5, 0.0, 0.5]
    W2 = [0.5, -0.75, 1.0, 0.25, -0.5, 1.0, 0.5, -1.25]
    b2 = [0.125, -0.25]
    W3 = [1.0, -1.0]
    b3 = [0.0]
    center = [0.25, -0.5]
    for d in (0.5, 0.125, 1 / 32):
        lo = [x - d for x in center]
        hi = [x + d for x in center]
        fc, fg, fr, fh = identity_forms(center, [d, d])
        a1 = forms_call(S, forms, "formAffine", [arr(W1), arr(b1), arr(fc), arr(fg), arr(fr), arr(fh),
                                                 "i64:4", "i64:2", "i64:2"], 3)
        t1 = forms_call(S, forms, "formTanh", [arr(a1[1][0]), arr(a1[1][1]), arr(a1[1][2]), arr(fh),
                                               "i64:4", "i64:2"], 3)
        check_tanh((a1[1][0], a1[1][1], a1[1][2], fh, 4, 2), forms_out(t1[0], *t1[1]),
                   f"network layer 1 at {d}", rng)
        a2 = forms_call(S, forms, "formAffine", [arr(W2), arr(b2), arr(t1[1][0]), arr(t1[1][1]),
                                                 arr(t1[1][2]), arr(fh), "i64:2", "i64:4", "i64:2"], 3)
        t2 = forms_call(S, forms, "formTanh", [arr(a2[1][0]), arr(a2[1][1]), arr(a2[1][2]), arr(fh),
                                               "i64:2", "i64:2"], 3)
        a3 = forms_call(S, forms, "formAffine", [arr(W3), arr(b3), arr(t2[1][0]), arr(t2[1][1]),
                                                 arr(t2[1][2]), arr(fh), "i64:1", "i64:2", "i64:2"], 3)
        fr_ = forms_call(S, forms, "formRange", [arr(a3[1][0]), arr(a3[1][1]), arr(a3[1][2]), arr(fh),
                                                 "i64:1", "i64:2"], 2)
        i1 = ibp_layer(S, jets, W1, b1, lo, hi)
        i2 = ibp_layer(S, jets, W2, b2, i1[1], i1[2])
        i3 = ibp_affine(S, linalg, W3, b3, i2[1], i2[2])
        if any(x[0] != 0 for x in (a1, t1, a2, t2, a3, fr_, i1, i2, i3)):
            fail(f"tanh network at {d}: a step was rejected")
            continue
        flo, fhi = Q(fr_[1][0][0]), Q(fr_[1][1][0])
        ilo, ihi = Q(i3[1][0]), Q(i3[2][0])
        # sampled values, each enclosed with interval arithmetic in rationals
        vals = []
        for a in range(9):
            for bq in range(9):
                x = [Q(center[0]) + Q(d) * (Q(a, 4) - 1), Q(center[1]) + Q(d) * (Q(bq, 4) - 1)]
                y1 = []
                for k in range(4):
                    z = Q(W1[2 * k]) * x[0] + Q(W1[2 * k + 1]) * x[1] + Q(b1[k])
                    y1.append(tanh_q(z))
                y2 = []
                for k in range(2):
                    zl = Q(b2[k]) + sum(min(Q(W2[4 * k + i]) * y1[i][0], Q(W2[4 * k + i]) * y1[i][1])
                                        for i in range(4))
                    zh = Q(b2[k]) + sum(max(Q(W2[4 * k + i]) * y1[i][0], Q(W2[4 * k + i]) * y1[i][1])
                                        for i in range(4))
                    y2.append(tanh_box(zl, zh))
                vlo = y2[0][0] - y2[1][1]
                vhi = y2[0][1] - y2[1][0]
                if vhi < flo or fhi < vlo or vhi < ilo or ihi < vlo:
                    fail(f"tanh network at {d}: a sampled value outside an enclosure")
                vals.append((vlo + vhi) / 2)
        print(f"  network 2-4-2-1 with tanh, radius {d}: sampled {float(max(vals) - min(vals)):.4g}, "
              f"forms {float(fhi - flo):.4g}, intervals {float(ihi - ilo):.4g}")


def forms_out(st: int, c, g, r) -> str:
    def a(xs):
        return "[" + ", ".join(str(bits(x)) for x in xs) + "]"
    return f"{st}\n{a(c)}\n{a(g)}\n{a(r)}\n"


if __name__ == "__main__":
    sys.exit(main())
