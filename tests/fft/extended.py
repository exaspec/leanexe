# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Compare the optional FFT files with rational enclosures of the direct sums."""

from fractions import Fraction as Q
import math
from pathlib import Path
import random
import struct
import subprocess
from tempfile import TemporaryDirectory

import check as exact
from files import OUT
from modules import GROUPS, PROGRAMS, checked
from performance.measure import HOST, output

U = exact.U


def pack(x):
    return struct.pack(f"<{len(x)}d", *x)


def unpack(data, size):
    return struct.unpack(f"<{size}d", data)


class Module:
    def __init__(self, path, group):
        self.path = path
        self.pairs = {}
        self.wasm = path / (group + ".cwasm")
        output(HOST, "compile", GROUPS[group][group.lower()], self.wasm)

    def call(self, name, *args):
        params = []
        for i, arg in enumerate(args):
            if isinstance(arg, int):
                params.append(f"i64:{arg}")
            else:
                data = self.path / f"arg-{i}"
                data.write_bytes(arg if isinstance(arg, bytes) else pack(arg))
                params.append(f"file-u64:{data}")
        result = self.path / "result"
        output(HOST, "call", self.wasm, name, f"file-u64:{result}", *params)
        value = result.read_bytes()
        result.unlink()
        return value

    def direct(self, forward, inverse, x, y, z, cost, stats, *, shape=(), plan=None):
        n = len(x)//2
        limit = 4288 + 16*n + 56 + cost
        if limit > 65536*65535:
            raise ValueError((forward, n, limit))
        source = self.path / "source"
        source.write_bytes(pack(x))
        commands, expected = [], []
        if plan is not None:
            commands.extend([f"arg-u64 {n}", "call prepare 1", "keep 2 result:0",
                             f"save-u64 result:0 {self.path}/prepared"])
            expected.append(("prepared", plan))
        commands.append(f"file-u64 0 {source}")
        for i, (name, value) in enumerate(((forward, y), (inverse, z))):
            if plan is not None:
                commands.append("arg-ptr 2")
            commands.append(f"arg-ptr {i}")
            commands.extend(f"arg-u64 {v}" for v in shape)
            commands.extend([f"call {name} 1", f"save-u64 result:0 {self.path}/{name}"])
            expected.append((name, value if isinstance(value, bytes) else pack(value)))
            if i == 0:
                commands.append("keep 1 result:0")
        commands.extend(["stats", "memory-size", "done"])
        lines = subprocess.check_output([HOST, "session", self.wasm], text=True,
                                        input="\n".join(commands) + "\n").splitlines()
        if len(lines) != 2*len(expected)+2:
            raise ValueError((forward, n, lines))
        for i, (name, value) in enumerate(expected):
            file = self.path / name
            if (not lines[2*i].startswith("results ") or lines[2*i+1] != f"saved {len(value)//8}"
                    or file.read_bytes() != value):
                raise ValueError(f"direct and reloaded results differ for {name}, n={n}, shape={shape}")
            file.unlink()
        tag, memory = lines[-1].split()
        if (lines[-2] != f"stats {stats[0]} {stats[1]}" or tag != "memory-size"
                or int(memory) > max(16, (limit+65535)//65536)*65536):
            raise ValueError((forward, n, shape, lines[-2:]))
        self.pairs[forward] = self.pairs.get(forward, 0) + 1

    def reject(self, name, *args):
        if self.call(name, *args):
            raise ValueError(f"{name} accepted {args}")


class Results:
    def __init__(self, name):
        self.name = name
        self.maxima = {}
        self.counts = {}

    def record(self, key, bound, real, imag=Q(0)):
        ratio = (real**2 + imag**2) / bound**2
        if ratio > 1:
            raise ValueError((self.name, key, self.counts.get(key, 0), float(ratio)))
        self.maxima[key] = max(self.maxima.get(key, 0), ratio)
        self.counts[key] = self.counts.get(key, 0) + 1

    def check(self, x, y, z, w, forward, inverse, trip, width=None):
        n = len(x)//2
        for k, (rl, rh, il, ih, pl, ph, ql, qh) in enumerate(exact.enclosure(x, width)):
            j = 2*k
            self.record("forward", forward, exact.error(y[j], rl, rh), exact.error(y[j+1], il, ih))
            self.record("inverse", inverse, exact.error_div(z[j], pl, ph, n),
                        exact.error_div(z[j+1], ql, qh, n))
            if w is not None:
                self.record("round", trip, Q(w[j])-Q(x[j]), Q(w[j+1])-Q(x[j+1]))

    def report(self):
        for key, value in self.maxima.items():
            print(f"{self.name} {key} checked {self.counts[key]} values, "
                  f"largest error/bound {math.sqrt(float(value)):.6g}", flush=True)


def signals(n, rng):
    for e in (-1074, -1022, -500, 0, 500, 944):
        yield [math.ldexp(rng.randint(-8192, 8192), e) for _ in range(2*n)]
    yield [1., -1.] * n
    yield [0., -0.] * n
    yield [float(j == 2*n-1) for j in range(2*n)]
    yield [float(j == 0) for j in range(2*n)]


INVALID = [[], [0.], [1., 2., 3.], [0., math.nan], [math.inf, 0.],
           [0., -math.inf], [2.**1000, 0.], [2.**1023, -2.**1023]]


def held(module, name, n, plan, xs, expected):
    root = module.path
    commands = [f"arg-u64 {n}", "call prepare 1", "keep 0 result:0", f"save-u64 result:0 {root}/plan"]
    for i, x in enumerate(xs):
        source = root / f"x-{i}"
        source.write_bytes(pack(x))
        commands.extend([f"file-u64 1 {source}", "arg-ptr 0", "arg-ptr 1", f"call {name} 1",
                         f"save-u64 result:0 {root}/y-{i}"])
    commands.extend(["stats", "memory-size", "done"])
    lines = subprocess.check_output([HOST, "session", module.wasm], text=True,
                                    input="\n".join(commands) + "\n").splitlines()
    if (root / "plan").read_bytes() != plan or len(lines) != 2*len(xs) + 4:
        raise ValueError((n, lines))
    for i, result in enumerate(expected):
        if (root / f"y-{i}").read_bytes() != result:
            raise ValueError((name, n, i))
    frees = (1 + (name == "unPlanned")) * len(xs)
    limit = 4288 + 16*n + 56 + len(xs)*(64*n + 224)
    tag, memory = lines[-1].split()
    if (lines[-2] != f"stats {1+2*len(xs)+frees} {frees}" or tag != "memory-size"
            or int(memory) > max(16, (limit+65535)//65536)*65536):
        raise ValueError((n, name, lines[-2:]))


def plans(module):
    results = Results("plans")
    rng = random.Random(1781)
    for m in range(9):
        n = 1 << m
        plan = module.call("prepare", n)
        if len(plan) != 16*n:
            raise ValueError(f"plan length at {n}")
        xs = list(signals(n, rng))
        outputs = []
        for base, name in (("grouped", "planned"), ("unGrouped", "unPlanned")):
            ys = [module.call(base, x) for x in xs]
            if ys != [module.call(name, plan, x) for x in xs]:
                raise ValueError(f"{name} differs from {base} at {n}")
            held(module, name, n, plan, xs, ys)
            outputs.append(ys)
        for x, y, z in zip(xs, *outputs, strict=True):
            mass, upper = exact.modulus_sum(x)
            if upper > 2**970:
                raise ValueError("plan input exceeds the round-trip bound")
            w = module.call("unPlanned", plan, y)
            module.direct("grouped", "unGrouped", x, y, w, 96*n+392, (8, 5))
            module.direct("planned", "unPlanned", x, y, w, 96*n+336, (7, 3), plan=plan)
            results.check(x, unpack(y, 2*n), unpack(z, 2*n), unpack(w, 2*n),
                          36*m*U*mass + Q(n, 2**1072),
                          (36*m+3)*U*mass/n + Q(1, 2**1071),
                          (72*m+4)*U*mass + Q(n, 2**1070))
    for n in (0, 3, 17, 2**28, 2**63):
        module.reject("prepare", n)
    for x in INVALID + [[0.]*6]:
        for name in ("grouped", "unGrouped"):
            module.reject(name, x)
    for name in ("planned", "unPlanned"):
        module.reject(name, module.call("prepare", 2), [0., 1.])
        module.reject(name, module.call("prepare", 1), [math.inf, 0.])
    results.report()


def real_error(x):
    n = len(x)//2
    a = sum(abs(Q(v)) for v in x[::2])
    b = sum(abs(Q(v)) for v in x[1::2])
    lower, _ = exact.modulus_sum(x)
    e = (n.bit_length()-1)*36*U*lower + Q(n, 2**1072)
    d = 2*(3*(a+b+e)*U + Q(1, 2**1075)) + e
    return d + (1+22*U)*d + b*22*U + (2*(a+d)+13*(b+d))*U + Q(7, 2**1075)


def real_signals():
    rng = random.Random(51039)
    for m in range(1, 9):
        n = 2**m
        for e in (-1074, -1022, -500, 0, 500, 972-m):
            yield [math.ldexp(rng.randint(-8192, 8192), e) for _ in range(n)]
        yield [1.0] * n
        yield [1.0, -1.0] * (n//2)
        yield [float(j == n//2 + 1 or (j == 1 and n == 2)) for j in range(n)]
        yield [float(j == 0) for j in range(n)]
        yield [0.0, -0.0] * (n//2)
    yield [math.ldexp(1, 1000)-math.ldexp(1, 981), -0.0]


def half_spectra():
    rng = random.Random(96415)
    for m in range(8):
        n = 2**m
        for e in [-1074, -1022, -500, 0, 500, 977-m]:
            z = [math.ldexp(rng.randint(-8192, 8192), e) for _ in range(2*n+2)]
            z[1] = z[-1] = 0.
            yield z
        for p in sorted({0, 2*n, n//2*2, n//2*2+1} - {1, 2*n+1}):
            z = [0.] * (2*n+2)
            z[p] = 1.
            yield z
        yield [-0.] * (2*n+2)
    yield [math.ldexp(1., 1000) - math.ldexp(1., 981), -0., 0., 0.]


def inverse_bound(n, mass, e):
    m = n.bit_length()-1
    eps = 100*mass/2**53 + n*(3*e + Q(1, 2**1071))
    return (36*m+3)*(2*mass + eps)/(n*2**53) + Q(1, 2**1071) + eps/n


def real(module):
    results = Results("real")
    for x in real_signals():
        n = len(x)//2
        z = unpack(module.call("real", x), 2*n+2)
        bound = real_error(x)
        spectrum = exact.enclosure([v for t in x for v in (t, 0.)])
        for k, (rl, rh, il, ih, *_) in enumerate(spectrum[:n+1]):
            results.record("forward", bound, exact.error(z[2*k], rl, rh),
                           exact.error(z[2*k+1], il, ih))
        mass = sum(abs(Q(v)) for v in x)
        if n*mass <= 2**995:
            y = unpack(module.call("inverseReal", z), 2*n)
            module.direct("real", "inverseReal", x, z, y, 128*n+520, (10, 7))
            limit = inverse_bound(n, (n+1)*mass, bound)
            for i in range(0, 2*n, 2):
                results.record("round", limit, Q(y[i])-Q(x[i]), Q(y[i+1])-Q(x[i+1]))
    for z in half_spectra():
        n = len(z)//2 - 1
        x = unpack(module.call("inverseReal", z), 2*n)
        full = z + [v for i in range(n-1, 0, -1) for v in (z[2*i], -z[2*i+1])]
        mass, _ = exact.modulus_sum(z)
        limit = inverse_bound(n, mass, Q(0))
        for j, row in enumerate(exact.enclosure(full)):
            results.record("inverse", limit, exact.error_div(x[j], *row[4:6], 2*n))
    for x in INVALID + [[0.]*6]:
        module.reject("real", x)
    for z in ([], [0.], [0.]*2, [0.]*3, [0.]*5, [0.]*8, [0.]*12,
              [math.nan, 0., 0., 0.], [0., math.inf, 0., 0.], [0., 0., 0., -math.inf],
              [2.**1000, 0., 0., 0.], [2.**1023, 0., -2.**1023, 0.]):
        module.reject("inverseReal", z)
    results.report()


def rectangle(module):
    results = Results("rectangle")
    rng = random.Random(1832)
    for a in range(7):
        for b in range(min(7, 9-a)):
            h, w = 1 << a, 1 << b
            n = h*w

            def backward(m, e):
                t = (36*b+3)*U*(m+e)/w + Q(h, 2**1071) + e/w
                return (36*a+3)*U*(m/w+t)/h + Q(1, 2**1071) + t/h

            for x in signals(n, rng):
                mass, upper = exact.modulus_sum(x)
                if n*upper > 2**993:
                    raise ValueError("matrix input exceeds the round-trip bound")
                row = 36*b*U*mass + Q(n, 2**1072)
                bound = 36*a*U*(mass+row) + Q(h, 2**1072) + row
                data = module.call("rowsCols", x, a, b)
                if module.call("rectangle", x, a, b) != data:
                    raise ValueError(f"rectangle and rowsCols differ for {h} by {w}")
                y = unpack(data, 2*n)
                z = unpack(module.call("undoRows", x, a, b), 2*n)
                t = unpack(module.call("undoRows", y, a, b), 2*n)
                cost = 2*(64*n + 40*(h+w) + 560)
                for name in ("rectangle", "rowsCols"):
                    module.direct(name, "undoRows", x, y, t, cost, (21, 18), shape=(a, b))
                results.check(x, y, z, t, bound, backward(mass, Q(0)), backward(n*mass, n*bound), w)
    for name in ("rectangle", "rowsCols", "undoRows"):
        for a, b, x in [(0, 0, []), (0, 0, [1.]), (0, 0, [0., math.inf]), (0, 0, [math.nan, 0.]),
                        (0, 0, [2.**1000, 0.]), (3, 0, [0., 0.]), (64, 0, [0., 0.]),
                        (0, 64, [0., 0.]), (29, 1, []), (2, 2, [2.**998, 0.]*16)]:
            module.reject(name, x, a, b)
    results.report()


def general_error(n, mass, shape):
    if shape:
        a, b = shape
        m = b.bit_length()-1
        t = (36*m+32)*U*mass + Q(n, 2**1071)
        return t + 3*a*U*(mass+t)
    m = (2*n-2).bit_length()
    size = 2**m
    d = 22*U

    def forward(x, e):
        return 36*m*U*(x+e) + Q(size, 2**1072) + e

    def product(e, f):
        return 2*(Q(17, 4)*(mass+e)*(1+f)*U + Q(3, 2**1075)) + (mass+e)*f + e

    a = forward(mass, 31*U*mass + Q(size, 2**1072))
    b = (36*m+3)*U*(1+d) + Q(1, 2**1071) + d
    return product(forward(size*mass, size*product(a, b)), d)


def general_cases(mixed):
    rng = random.Random(1981074)
    sizes = [*range(1, 34), 49, 61, 64, 65, 96, 97, 127, 129, 153, 191, 251, 257]
    for a in ((1, 2, 3, 5, 6, 7, 9, 15, 17, 31, 64, 127, 191) if mixed else sizes):
        for b in ((1, 2, 4, 8, 16, 32, 64, 128) if mixed else (1,)):
            if mixed and a*b > 256:
                continue
            for x in signals(a*b, rng):
                yield (a, b) if mixed else (), x
    yield (1, 1) if mixed else (), [math.ldexp(1, 969), -0.0]


def inverse_error(n, mass, e):
    return (e + 2*U*(mass+e))/n + Q(1, 2**1074)


def general(module):
    for name, back in (("fastTransform", "fastInverse"), ("fastMixed", "inverseMixed")):
        results = Results(name)
        mixed = name == "fastMixed"
        for shape, x in general_cases(mixed):
            n = len(x)//2
            y = unpack(module.call(name, x, *shape), 2*n)
            z = unpack(module.call(back, x, *shape), 2*n)
            mass, upper = exact.modulus_sum(x)
            e = general_error(n, mass, shape)
            w = trip = None
            if n*upper <= 2**968:
                w = unpack(module.call(back, y, *shape), 2*n)
                if mixed:
                    cost = 2*(64*n + 40*shape[1] + 392)
                    module.direct(name, back, x, y, w, cost, (15, 12), shape=shape)
                else:
                    pad = 1 << (2*n-2).bit_length()
                    cost = 2*(184*pad + 16*n + 784)
                    module.direct(name, back, x, y, w, cost, (29, 26))
                t = n*(mass+e)
                trip = e + inverse_error(n, t, general_error(n, t, shape))
            results.check(x, y, z, w, e, inverse_error(n, mass, e), trip)
        for mode in (name, back):
            for x in INVALID:
                module.reject(mode, x, *((1, 1) if mixed else ()))
            if mixed:
                for a, b in ((0, 0), (1, 0), (0, 1), (1, 2), (2, 1), (2, 3), (2**63+1, 1),
                             (1, 2**63+1)):
                    module.reject(mode, [0., 1.] * (6 if b == 3 else 1), a, b)
        results.report()


def main():
    before = {group: checked(group) for group in PROGRAMS}
    with TemporaryDirectory(dir=OUT) as tmp:
        for name, test in (("Plans", plans), ("Real", real), ("Rectangle", rectangle),
                           ("General", general)):
            module = Module(Path(tmp), name)
            test(module)
            for export, count in module.pairs.items():
                print(f"{export} checked {count} direct round trips")
    if before != {group: checked(group) for group in PROGRAMS}:
        raise ValueError("an FFT file changed during execution")


if __name__ == "__main__":
    main()
