# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Independent reference for the two native Lean bit traces from make kalman.

The reference uses Fraction for scalar data and Decimal at 65 digits for
navigation. It evaluates HCW by Taylor series, inverts a 3 by 3 system,
applies Joseph's covariance formula, and checks both matrix inequalities
by positive pivots on the differences. This is numerical evidence only.
"""
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from struct import pack, unpack
import sys

getcontext().prec = 65


def word(x):
    return unpack(">d", pack(">Q", int(x)))[0]


def real(x):
    return Decimal(word(x))


def vector(x):
    return [real(v) for v in x.split(",")]


def scalar(path):
    rows = path.read_text().splitlines()
    assert len(rows) == 8
    x, p, last = Fraction(200), Fraction(4), 200
    for line, sample in zip(rows, [202, 201, 199, 204, 206, 205, 207, 208], strict=True):
        z, xl, xu, pl, pu, tick = line.split()
        assert int(z) == sample
        p += 1
        k = p / (p + 4)
        x += k * (sample - x)
        p *= 1 - k
        assert Fraction(word(xl)) <= x <= Fraction(word(xu))
        assert Fraction(word(pl)) <= p <= Fraction(word(pu))
        assert abs(2 * int(tick) - last - sample) <= 1
        last = int(tick)
    print("Scalar: 8 exact-rational comparisons and 8 controller steps passed.")


def transpose(a):
    return [list(column) for column in zip(*a, strict=True)]


def apply(f, a):
    return [[f(x) for x in row] for row in a]


def product(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in cols]
            for row in a]


def plus(a, b, sign=1):
    return [[x + sign * y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def identity(n, kind):
    return [[kind(int(i == j)) for j in range(n)] for i in range(n)]


def inverse(a):
    """Gauss-Jordan for the positive definite reference systems."""
    n = len(a)
    unit = identity(n, type(a[0][0]))
    rows = [r + s for r, s in zip(a, unit, strict=True)]
    for j in range(n):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [v / pivot for v in rows[j]]
        for i in range(n):
            if i != j:
                coeff = rows[i][j]
                rows[i] = [x - coeff * y for x, y in zip(rows[i], rows[j], strict=True)]
    return [r[n:] for r in rows]


def reference_update(p, x, h, r, z):
    c = product(p, transpose(h))
    s = plus(product(h, c), r)
    nu = plus(z, product(h, x), -1)
    si = inverse(s)
    gain = product(c, si)
    x_new = plus(x, product(gain, nu))
    j = plus(identity(len(p), type(p[0][0])), product(gain, h), -1)
    p_new = plus(product(product(j, p), transpose(j)),
                 product(product(gain, r), transpose(gain)))
    distance = product(product(transpose(nu), si), nu)[0][0]
    return p_new, x_new, distance


def augment(p, x, b):
    return [row + xi for row, xi in zip(p, x, strict=True)] + [transpose(x)[0] + [b]]


def block(s, cross, w):
    """Assemble [[s, cross^T], [cross, w]]."""
    return [row + col for row, col in zip(s + cross, transpose(cross) + w, strict=True)]



def diagonal(values):
    return [[v if i == j else Decimal(0) for j in range(6)] for i, v in enumerate(values)]


def positive(a):
    for i in range(7):
        for j in range(i):
            a[i][j] = a[j][i] = (a[i][j] + a[j][i]) / 2
    for k in range(7):
        assert a[k][k] > 0
        for i in range(k+1, 7):
            ratio = a[i][k] / a[k][k]
            for j in range(k+1, 7):
                a[i][j] -= ratio * a[k][j]


def hcw(dt):
    n = Decimal(0.0011)
    u = n * dt
    c = a = Decimal(1)
    s = b = u
    for i in range(1, 18):
        a *= -u*u / (2*i*(2*i-1))
        b *= -u*u / (2*i*(2*i+1))
        c += a
        s += b
    return [
        [4-3*c, 0, 0, s/n, 2/n*(1-c), 0],
        [6*(s-u), 1, 0, -2/n*(1-c), (4*s-3*u)/n, 0],
        [0, 0, c, 0, 0, s/n],
        [3*n*s, 0, 0, c, 2*s, 0],
        [-6*n*(1-c), 0, 0, -2*s, 4*c-3, 0],
        [0, 0, -n*s, 0, 0, c],
    ]


def matrix(x):
    xs = vector(x)
    assert len(xs) == 49
    w = [xs[i:i+7] for i in range(0, 49, 7)]
    assert w == transpose(w)
    return w


def replay(path):
    rows = path.read_text().splitlines()
    assert len(rows) == 1000
    counts = Counter()
    x = [[Decimal(u)] for u in [0, 80, 0, 0, 0, 0]]
    p = diagonal([Decimal(100)]*3 + [Decimal(0.01)]*3)
    q = diagonal([Decimal(0)]*3 + [Decimal(1e-6)]*3)
    r = apply(Decimal, [[4, 1, 0], [1, 4, .5], [0, .5, 4]])
    h = identity(6, Decimal)[:3]
    b = width = Decimal(0)
    for k, row in enumerate(rows, 1):
        number, dt, dv, sample, verdict, dl, du, coords, lower, upper = row.split()
        assert k == int(number) and real(dt) == (5 if k % 11 == 0 else 10)
        assert vector(dv) == [0, Decimal(0.01) if k == 8 else 0, 0]
        assert (sample == "-") == (k == 4 or k % 37 == 0)
        f = hcw(real(dt))
        x = plus(product(f, x), [[v] for v in [0, 0, 0] + vector(dv)])
        p = plus(product(product(f, p), transpose(f)), q)
        if sample == "-":
            expected = 0
        else:
            z = [[v] for v in vector(sample)]
            pp, xx, distance = reference_update(p, x, h, r, z)
            assert real(dl) <= distance <= real(du), (k, "gate", distance)
            if distance <= 16:
                assert real(du) <= 16
                p, x, b = pp, xx, b - distance
                expected = 1
            else:
                assert real(dl) > 16
                expected = 2
        assert int(verdict) == expected, (k, verdict, expected)
        counts[expected] += 1
        ref = augment(p, x, b)
        positive(plus(ref, matrix(lower), -1))
        positive(plus(matrix(upper), ref, -1))
        ends = vector(coords)
        assert len(ends) == 12
        for i in range(6):
            assert ends[2*i] <= x[i][0] <= ends[2*i+1], (k, i)
            if i < 3:
                width = max(width, ends[2*i+1] - ends[2*i])
    assert counts == {0: 28, 1: 965, 2: 7}, counts
    assert width < Decimal("1e-6")
    print(f"Navigation: {counts[1]} updates, {counts[0]} gaps, {counts[2]} outliers.")
    print(f"All 1000 state and matrix checks passed. Maximum position width {width:.5g} m.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    scalar(Path(sys.argv[1]))
    replay(Path(sys.argv[2]))
