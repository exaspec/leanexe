# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.5.3"]
# ///
"""Measures the widths that the method of the flow checker reaches, with an unproved prototype.

The prototype follows `Library/Numerics/Flow/requirements.md`.  A proposer in binary64 gives, for
each segment of time, a polynomial candidate `p` for one solution of `x' = F(x)` and a polynomial
candidate `M` for the fundamental matrix of the linearization along `p`.  The checker bounds

  - the residual `p' - F(p)` on the segment,
  - the Jacobian of `F` on the tube `p ± rad`, as polynomials in the time with radii,
  - the residual `M' - A M` for each `A` at the same local time, and from it the distance of
    `x - p` from `M (x(0) - p(0))` on the segment, by a series in the bound of `|A|`,

and carries the set of solutions from knot to knot as `p(0) + L r + ζ`, with `r` in the box of the
initial parameters and `|C ζ| ≤ δ` entry by entry.  `L` and `B` are the products of the values of
`M` at the ends of the segments with the initial `L` and the identity, and `C` is the computed
inverse of `B`, so that `C ζ` is the remainder in the coordinates of the initial time.  This is the
form of `Library.Numerics.Flow.chain`, in which no matrix is inverted exactly.  The bounds are
entry by entry, so that a row of zeros of the Jacobian, such as that of a conserved quantity
carried as a state, receives no remainder from the other rows.

Three fields state the same motion, a satellite under the point mass and J2 of the Earth:

  - `cart`: position, velocity, and `u = 1/r`, in the time `t`;
  - `sb`: Sperling–Burdet variables in the fictitious time `s` with `dt = r ds`, in which
    two-body motion is `x'' = -α x - μ ε`, with twice the negative of the total energy as a state;
  - `ea`: the same variables scaled by `λ`, in the fictitious time `τ` with `dt = λ r dτ`, in
    which two-body motion is `x'' = -x - λ² μ ε` and `τ` advances as the eccentric anomaly.

The prototype bounds rounding in the enclosure calculation.  The candidates, proposed changes
of basis, and sampled trajectories use ordinary binary64 arithmetic.  No Lean theorem covers
the floating-point code.  The test assumes round-to-nearest binary64 operations with
gradual underflow.  At each checkpoint the script compares the Cartesian position from
each initial corner with its own affine prediction at the same physical time.  With a disturbance
it also runs `ea` with signed generators, the row `ea+g`.

Units: the Earth's equatorial radius, and the time in which `μ = 1` (806.81 s).

    uv run tests/flow/width.py [days ...]
    uv run tests/flow/width.py contained [days ...]
    uv run tests/flow/width.py disturbed [days ...]
"""

from fractions import Fraction
import itertools
import math
import sys
import time
from types import SimpleNamespace

import numpy as np

N = 16  # degree of the polynomials in the local time
M1 = N + 1
TAIL_LIMIT = next(k for k in range(N + 1) if k**N >= math.factorial(N))
EPS = np.finfo(float).eps
TINY = np.finfo(float).tiny

DU_KM = 6378.137
TU_S = 806.8111238
J2 = 1.08262668e-3

_POW = np.arange(M1)


def conv(a, b):
    """Coefficients of the product of two polynomials, of degrees 0 to 2N, over leading axes."""
    out = np.zeros(np.broadcast_shapes(a.shape[:-1], b.shape[:-1]) + (2 * N + 1,))
    for k in range(M1):
        out[..., k : k + M1] += a[..., k : k + 1] * b
    return out


def convlo(a, b):
    """The coefficients of degrees 0 to N of the product."""
    out = np.zeros(np.broadcast_shapes(a.shape[:-1], b.shape[:-1]) + (M1,))
    for k in range(M1):
        out[..., k:] += a[..., k : k + 1] * b[..., : M1 - k]
    return out


def lift(x):
    z = np.zeros(np.shape(x) + (M1,))
    z[..., 0] = x
    return z


class P:
    """Polynomial in the local time with binary64 coefficients, truncated at degree N."""

    __slots__ = ("c",)

    def __init__(self, c):
        self.c = c

    def __add__(self, o):
        return P(self.c + (o.c if isinstance(o, P) else lift(o)))

    __radd__ = __add__

    def __sub__(self, o):
        return P(self.c - (o.c if isinstance(o, P) else lift(o)))

    def __rsub__(self, o):
        return P(lift(o) - self.c)

    def __neg__(self):
        return P(-self.c)

    def __mul__(self, o):
        if isinstance(o, P):
            return P(convlo(self.c, o.c))
        return P(self.c * o)

    __rmul__ = __mul__


def up(x):
    return np.nextafter(x, np.inf)


def down(x):
    return np.nextafter(x, -np.inf)


def add(*terms):
    """Upper bound for the sum of nonnegative terms."""
    total = terms[0]
    for term in terms[1:]:
        total = up(total + term)
    return total


def total(a, axis=-1):
    """Upper bound for a sum of nonnegative binary64 numbers in any order."""
    n = a.shape[axis]
    return up(a.sum(axis) * (1 + n * EPS))


def error(magnitude, n, copies=1):
    """Allowance for a sum of products with at most 2n roundings per path.  With
    unit roundoff EPS/2 the relative allowance 2n EPS also covers using the rounded
    nonnegative sum for magnitude.  copies counts dot products for the absolute
    underflow allowance.  The dimensions here satisfy n EPS < 1/4."""
    return up((2 * n * EPS) * magnitude + (4 * n * copies * TINY))


def product(a, b):
    """Upper bound for a product of nonnegative matrices or a matrix and a vector."""
    z = a @ b
    return up(z + error(z, a.shape[-1]))


def defect(a, b, c):
    """Entrywise bound on |a b − c|, including cancellation in the matrix product."""
    return add(up(np.abs(a @ b - c)), error(product(np.abs(a), np.abs(b)), a.shape[-1]))


def two_sum(a, b):
    s = a + b
    z = s - a
    return s, (a - (s - z)) + (b - z)


def endpoint(coeff):
    """Value at 1 and a bound for the jump from the exact sum of the stored coefficients."""
    s, radius = coeff[0], 0.0
    for a in coeff[1:]:
        s, e = two_sum(s, a)
        radius = add(radius, np.abs(e))
    return s, radius


class T:
    """Polynomial m on [0, 1] with a uniform absolute error e in each entry."""

    __slots__ = ("m", "e", "mag")

    def __init__(self, m, e=None):
        self.m = m
        self.e = np.zeros(m.shape[:-1]) if e is None else e
        self.mag = total(np.abs(m))

    def upper_abs(self):
        """Bound |m(t)| + e for 0 ≤ t ≤ 1 using 0 ≤ t^j ≤ 1 for j > 0."""
        tail = self.m[..., 1:]
        hi = up(self.m[..., 0] + total(np.maximum(tail, 0.0)))
        lo = up(-self.m[..., 0] + total(np.maximum(-tail, 0.0)))
        return add(np.maximum(hi, lo), self.e)

    def __add__(self, o):
        m, err = two_sum(self.m, o.m if isinstance(o, T) else lift(o))
        return T(m, add(self.e, o.e if isinstance(o, T) else 0.0, total(np.abs(err))))

    __radd__ = __add__

    def __neg__(self):
        return T(-self.m, self.e)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, T):
            return T(self.m * o, add(up(self.e * abs(o)), error(up(self.mag * abs(o)), 1, M1)))
        full = conv(self.m, o.m)
        tail = total(np.abs(full[..., M1:]))
        rounding = error(up(self.mag * o.mag), M1, M1)
        e = add(tail, rounding, up(self.e * add(o.mag, o.e)), up(self.mag * o.e))
        return T(full[..., :M1], e)

    __rmul__ = __mul__


class D:
    """A value with its gradient in the state, for the Jacobian of a field."""

    __slots__ = ("v", "g")

    def __init__(self, v, g):
        self.v, self.g = v, g

    def __add__(self, o):
        return D(self.v + o.v, self.g + o.g) if isinstance(o, D) else D(self.v + o, self.g)

    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, -self.g)

    def __sub__(self, o):
        return D(self.v - o.v, self.g - o.g) if isinstance(o, D) else D(self.v - o, self.g)

    def __rsub__(self, o):
        return D(o - self.v, -self.g)

    def __mul__(self, o):
        if isinstance(o, D):
            return D(self.v * o.v, self.v * o.g + o.v * self.g)
        return D(self.v * o, self.g * o)

    __rmul__ = __mul__


# The fields.  Each is a polynomial in its state, and every true motion, with `u` or `rho` equal
# to 1/r and the other redundant variables equal to their definitions, solves it.


def cart(Y, j2, acc=None):
    """State x, y, z, vx, vy, vz, u = 1/r in the time t."""
    x, y, z, vx, vy, vz, u = Y
    w = u * u
    u3 = u * w
    k = (u3 * w) * j2 * 1.5
    q = (z * z) * w * 5.0
    ax = -(x * u3) - k * (x * (1.0 - q))
    ay = -(y * u3) - k * (y * (1.0 - q))
    az = -(z * u3) - k * (z * (3.0 - q))
    if acc is not None:
        ax, ay, az = ax + acc[0], ay + acc[1], az + acc[2]
    du = -(u3 * (x * vx + y * vy + z * vz))
    return [vx, vy, vz, ax, ay, az, du]


def regularized(Y, j2, scaled):
    """With dt/ds = r the energy coordinate is β = 2/r − v² + 2R.  With dt/dτ = λr it
    is λ = 1/√β.  Both use position x, its derivative y, r, r′, the energy coordinate,
    the Laplace vector, physical time, and ρ = 1/r.  R is the J2 potential."""
    x, y, eps = Y[:3], Y[3:6], Y[9:12]
    r, sigma, energy = Y[6:9]
    rho = Y[13]
    r2 = rho * rho
    r3, r4 = r2 * rho, r2 * r2
    k3, k4, k5 = r3 * j2 * 1.5, r4 * j2 * 1.5, (r4 * rho) * j2 * 1.5
    q = x[2] * x[2] * r2
    R2 = r3 * j2 * (1.0 - q * 3.0)
    b = [a * (factor - q * 5.0) for a, factor in zip(x, (1.0, 1.0, 3.0))]
    yp = sum(a * p for a, p in zip(y, b))
    xp = sum(a * p for a, p in zip(x, b))
    xy = sum(a * v for a, v in zip(x, y))
    fe = [-(k5 * ((yp * x[i]) * 2.0 - xp * y[i] - xy * b[i])) for i in range(3)]
    if scaled:
        l2 = energy * energy
        fy = [l2 * (R2 * x[i] - eps[i] - k3 * b[i]) - x[i] for i in range(3)]
        fsg = l2 * ((1.0 + R2 * r) - k4 * xp) - r
        rate = energy * r
    else:
        alpha = energy - R2
        fy = [-(alpha * x[i]) - eps[i] - k3 * b[i] for i in range(3)]
        fsg = (1.0 - alpha * r) - k4 * xp
        rate = r
    return [*y, *fy, sigma, fsg, energy * 0.0, *fe, rate, -(sigma * r2)]


def to_cart(x, v):
    return np.concatenate([x, v, (1.0 / np.linalg.norm(x, axis=-1))[..., None]], axis=-1)


# The proposer, in binary64.


def integ(c):
    out = np.zeros_like(c)
    out[..., 1:] = c[..., :-1] / np.arange(1, M1)
    return out


def taylor(F, y0, h):
    """Taylor coefficients in τ = (time)/h of the solution from y0, by N Picard iterations."""
    base = [lift(v) for v in y0]
    Y = [P(c) for c in base]
    for _ in range(N):
        Fy = F(Y)
        Y = [P(base[i] + h * integ(Fy[i].c)) for i in range(len(base))]
    return [p.c for p in Y]


def seeds(n, cls):
    eye = np.zeros((n, n, M1))
    eye[np.arange(n), np.arange(n), 0] = 1.0
    return [cls(eye[i]) for i in range(n)]


def variational(Ac, h):
    """Taylor coefficients of M with M' = A M and M(0) = I, from the coefficients of A."""
    Mc = np.zeros_like(Ac)
    Mc[0] = np.eye(Ac.shape[1])
    for k in range(N):
        Mc[k + 1] = (h / (k + 1)) * np.einsum("jab,jbc->ac", Ac[: k + 1], Mc[k::-1])
    return Mc


# The checker.


class Rejected(Exception):
    pass


class Knot:
    """States c + L r + ζ with |r| ≤ rho and |C ζ| ≤ delta, plus optional generators.
    Each row of Gam has an independent multiplier in [−1, 1]."""

    def __init__(self, c, L, C, B, delta, rho, Gam=None):
        self.c, self.L, self.C, self.B = c, L, C, B
        self.delta, self.rho, self.Gam = delta, rho, Gam
        self.resid = defect(B, C, np.eye(len(c)))
        eta = total(self.resid).max()
        if not eta < 1.0:
            raise Rejected("inverse residual reaches one")
        Bd = product(np.abs(B), delta)
        self.zb = add(Bd, up(up(eta / down(1 - eta)) * Bd.max()))
        self.gsum = 0.0 if Gam is None else total(np.abs(Gam), 0)
        self.spread = add(product(np.abs(L), rho), self.zb, self.gsum)
        if not np.all(np.isfinite(self.spread)):
            raise Rejected("nonfinite knot bound")

    def image(self, D):
        """Linear part and remainder of the image under D, relative to D c."""
        linear = D @ self.L
        rem = add(product(defect(D, self.B, 0.0), self.delta),
                  product(np.abs(D), product(self.resid, self.zb)),
                  product(defect(D, self.L, linear), self.rho))
        if self.Gam is not None:
            rem = add(rem, total(defect(self.Gam, D.T, 0.0), 0))
        return linear, rem


def residual(coeff, h, value):
    """Supremum bound for |d/ds p(s/h) − value(s/h)|, with degree on the first axis."""
    factors = np.arange(1, M1).reshape((N,) + (1,) * (coeff.ndim - 1))
    scaled = coeff[1:] * factors
    lo, hi = down(down(scaled) / h), up(up(scaled) / h)
    diff = up(np.maximum(hi - value[:N], value[:N] - lo))
    return add(total(diff, 0), total(np.abs(value[N:]), 0))


def linear_residual(A, Mc, h):
    """Bound |A| and |A M − M′|, multiplying the polynomials at the same local time."""
    Am = np.stack([a.m for a in A]).transpose(2, 0, 1)
    Ae = np.stack([a.e for a in A])
    a, m = total(np.abs(Am), 0), total(np.abs(Mc), 0)
    full = np.zeros((2 * N + 1, *a.shape))
    for i in range(M1):
        full[i : i + M1] += Am[i] @ Mc
    rounding = error(product(a, m), len(A) + M1, M1 * M1)
    return add(a, Ae), add(residual(Mc, h, full), rounding, product(Ae, m))


def series(A, forcing, u, h):
    """All but h times the forcing in Flow.bound of order N, by nested multiplication."""
    b = u
    for j in range(N, 1, -1):
        b = up(up(h / j) * add(forcing, product(A, b)))
    return up(h * product(A, b))


def segment(F, cf, Mc, h, base, spread, disturbance):
    """Test candidate radii using the comparison of Segment.enclosure."""
    Fp = F([T(c) for c in cf])
    values = np.stack([p.m for p in Fp], axis=1)
    Rp = add(residual(cf.T, h, values), np.array([p.e for p in Fp]))
    gradients = seeds(len(cf), T)
    rad = 1.01 * base + 1e-13
    for _ in range(8):
        tube = [T(c, r) for c, r in zip(cf, rad)]
        W = disturbance(tube)
        Abar, RM = linear_residual([f.g for f in F([D(t, g) for t, g in zip(tube, gradients)])],
                                   Mc, h)
        # The last term of order N includes (h Aii)^N / N! times rad[i].
        diag = down(h * Abar.diagonal())
        if diag.max() >= TAIL_LIMIT:
            raise Rejected(f"comparison tail reaches the radius in component {diag.argmax()}")
        R = add(product(RM, spread), Rp)
        tail = series(Abar, add(R, W), add(rad, base), h)
        q = add(up(h * R), tail)
        kick = np.where(W > 0, up(h * W), 0.0)
        bound = add(base, q, kick)
        if not np.all(np.isfinite(bound)):
            raise Rejected("nonfinite segment bound")
        if np.all(bound < rad):
            return bound, q, kick, total(Abar).max()
        rad = np.maximum(rad, 1.01 * bound + 1e-13)
    raise Rejected("segment bound reaches the tube radius")


def step(F, h, start, disturbance):
    """Propose the candidate and variational polynomials, then check the segment and knot."""
    n = len(start.c)
    cf = np.stack(taylor(F, start.c, h))
    field = F([D(P(a), g) for a, g in zip(cf, seeds(n, P))])
    Mc = variational(np.stack([f.g.c for f in field]).transpose(2, 0, 1), h)
    L, C, B, delta = start.L, start.C, start.B, start.delta
    base = add(product(total(defect(Mc, L, 0.0), 0), start.rho),
               product(total(defect(Mc, B, 0.0), 0), delta),
               product(total(np.abs(Mc), 0), add(product(start.resid, start.zb), start.gsum)))
    bound, q, kick, K = segment(F, cf, Mc, h, base, start.spread, disturbance)

    c1, jump = endpoint(cf.T)
    Mh, err = endpoint(Mc)
    L1, B1 = Mh @ L, Mh @ B
    try:
        C1 = np.linalg.inv(B1)
    except np.linalg.LinAlgError as exc:
        raise Rejected("singular proposed basis") from exc

    Gam = start.Gam
    if Gam is None:
        q = add(q, kick)
    else:
        # The new generators cover h W.  The box covers higher orders and transport errors.
        rounding = error(product(np.abs(Mh), start.gsum), n, len(Gam))
        q = add(q, rounding, product(err, start.gsum))
        Gam = np.vstack([Gam @ Mh.T, np.diag(kick)[kick > 0]])

    lin = add(defect(Mh, L, L1), product(err, np.abs(L)))
    back = add(defect(C1, Mh, C), product(np.abs(C1), err))
    delta1 = add(delta, product(back, start.zb),
                 product(np.abs(C1), add(product(lin, start.rho), q, jump)))
    return Knot(c1, L1, C1, B1, delta1, start.rho, Gam), bound, K


def corners(rho):
    signs = np.array(list(itertools.product([-1.0, 1.0], repeat=len(rho))))
    return signs * rho


def root(a, inverse=False):
    """Square root or inverse square root of a positive initial coordinate."""
    if isinstance(a, D):
        r = root(a.v, True)
        slope = -0.5 * r * r * r if inverse else 0.5 * r
        return D(r if inverse else root(a.v), slope * a.g)
    if isinstance(a, T):
        if np.any(a.m[..., 1:]):
            raise ValueError("initial root requires a constant polynomial")
        v = a.m[..., 0]
        lo, hi = down(v - a.e), up(v + a.e)
        if np.any(lo <= 0):
            raise Rejected("initial box includes a nonpositive radicand")
        lo, hi = down(np.sqrt(lo)), up(np.sqrt(hi))
        if inverse:
            lo, hi = down(1.0 / hi), up(1.0 / lo)
        center = root(v, inverse)
        return T(lift(center), up(np.maximum(center - lo, hi - center)))
    return 1.0 / np.sqrt(a) if inverse else np.sqrt(a)


def state(name, x, v, j2):
    """Map Cartesian coordinates to one of the three states, with μ and Re equal to 1."""
    r2 = sum(a * a for a in x)
    u = root(r2, True)
    if name == "cart":
        return [*x, *v, u]
    r = root(r2)
    v2 = sum(a * a for a in v)
    xv = sum(a * b for a, b in zip(x, v))
    eps = [(v2 - u) * a - xv * b for a, b in zip(x, v)]
    z = x[2] * u
    beta = 2.0 * u - v2 + j2 * u * u * u * (1.0 - 3.0 * z * z)
    scale = root(beta, True) if name == "ea" else 1.0
    return [*x, *(scale * r * b for b in v), r, scale * xv, scale if name == "ea" else beta,
            *eps, r * 0.0, u]


def initial(name, x, v, rho, j2):
    """Enclose the map on the full initial box by bounding the gradient along every radius."""
    point = [T(lift(a)) for a in [*x, *v]]
    center = state(name, point[:3], point[3:], j2)
    inputs = [D(T(a.m, w), d) for a, w, d in zip(point, rho, seeds(6, T))]
    image = state(name, inputs[:3], inputs[3:], j2)
    c = np.array([a.m[0] for a in center])
    L = np.stack([a.g.m[:, 0] for a in image])
    widths = np.stack([np.broadcast_to(a.g.e, 6) for a in image])
    delta = add(np.array([a.e for a in center]), product(widths, rho))
    return c, L, delta


def disturbance(name, tube, wbar):
    """Bound each row of the disturbance matrix over the proposed tube and full step."""
    W = np.zeros(len(tube))
    if not wbar:
        return W
    if name == "cart":
        W[3:6] = wbar
        return W

    def row(a):
        return up(wbar * total(a.upper_abs()))

    x, y = (T(np.stack([a.m for a in group]), np.array([a.e for a in group]))
            for group in (tube[:3], tube[3:6]))
    r, sigma, lam = tube[6:9]
    xy = sum(a * b for a, b in zip(tube[:3], tube[3:6]))
    for i, e in enumerate(np.eye(3)):
        axis = T(lift(e))
        W[9 + i] = row(2.0 * tube[i] * y - tube[3 + i] * x - xy * axis)
        if name == "ea":
            W[3 + i] = row(lam * lam * (tube[3 + i] * y + r * r * axis))
    if name == "ea":
        W[7] = row(lam * lam * (sigma * y + r * x))
        W[8] = row(lam * lam * lam * y)
    else:
        W[3:6] = up((r * r).upper_abs() * wbar)
        W[7] = row(r * x)
        W[8] = row(-2.0 * y)
    return W


def formulation(name, j2):
    if name == "cart":
        return (lambda y: cart(y, j2)), 0.2
    if name in ("sb", "ea"):
        return (lambda y: regularized(y, j2, name == "ea")), 0.2
    raise ValueError(f"unknown field {name}")


def shift(name, c, width, v, j2, wbar):
    """Bound the error of extrapolating from the knot to c[12] at velocity v."""
    r = down(c[6] - width[6])
    lo, hi = r, up(c[6] + width[6])
    if name == "ea":
        lo = down(lo * down(c[8] - width[8]))
        hi = up(hi * up(c[8] + width[8]))
    if r <= 0 or lo <= 0:
        raise Rejected("time rate reaches zero")
    yl, yh = down(c[3:6] - width[3:6]), up(c[3:6] + width[3:6])
    vl = down(yl / np.where(yl < 0, lo, hi))
    vh = up(yh / np.where(yh < 0, hi, lo))
    dv = up(np.maximum(vh - v, v - vl))
    speed = np.maximum(vh, -vl)
    radial = up(add(abs(c[7]), width[7]) / lo)
    dt = width[12]
    half_sq = up(up(dt * dt) * 0.5)

    def gravity(radius):
        inv_sq = up(1.0 / down(radius * radius))
        return up(inv_sq * add(1.0, up(up(6.0 * abs(j2)) * inv_sq)))

    # Project the displacement onto the radial unit vector at the knot.
    half = down(0.5 * r)
    acc = add(gravity(half), up(up(np.sqrt(3.0)) * wbar))
    loss = add(up(radial * dt), up(acc * half_sq))
    if not loss < half:
        raise Rejected("time shift may halve the radius")
    lower = down(r - loss)
    travel = add(up(speed * dt), up(acc * half_sq))
    direction = np.minimum(1.0, up(add(np.abs(c[:3]), width[:3], travel) / lower))
    accel = add(up(gravity(lower) * direction), wbar)
    return add(up(dv * dt), up(accel * half_sq))


def position(name, knot, j2, wbar):
    """Affine prediction and componentwise remainder at the nominal physical time."""
    c = knot.c
    Dm = np.eye(len(c))[:3]
    if name == "cart":
        return knot.image(Dm)
    v = c[3:6] / c[6] / (c[8] if name == "ea" else 1.0)
    Dm[:, 12] = -v
    linear, rem = knot.image(Dm)
    return linear, add(rem, shift(name, c, knot.spread, v, j2, wbar))


def run(name, x, v, rho, days, j2, wbar, generators=False):
    """Yield the first knot at or beyond each requested physical time."""
    F, h = formulation(name, j2)
    c, L, delta = initial(name, x, v, rho, j2)
    n = len(c)
    Gam = np.zeros((0, n)) if generators else None
    knot = Knot(c, L, np.eye(n), np.eye(n), delta, rho, Gam)
    targets = [d * 86400.0 / TU_S for d in days]
    t, steps = 0.0, 0

    def forcing(tube):
        return disturbance(name, tube, wbar)

    while targets:
        try:
            with np.errstate(over="raise", invalid="raise", divide="raise", under="ignore"):
                knot, bound, K = step(F, h, knot, forcing)
                steps += 1
                end = steps * h if name == "cart" else knot.c[12]
                if not np.isfinite(end) or end <= t:
                    raise Rejected("physical time failed to advance")
                if end >= targets[0]:
                    linear, rem = position(name, knot, j2, wbar)
                    if not np.all(np.isfinite(rem)):
                        raise Rejected("nonfinite position remainder")
        except (Rejected, FloatingPointError) as err:
            raise Rejected(f"{err} after {t * TU_S / 86400:.4f} days") from err
        t = end
        while targets and t >= targets[0]:
            targets.pop(0)
            yield SimpleNamespace(t=t, steps=steps, c=knot.c, L=knot.L, zb=knot.zb, bound=bound,
                                  K=K, linear=linear, rem=rem)


def ratios(diff, bound):
    """Maximum sample error divided by its allowance in each component."""
    worst = np.abs(diff).max(0)
    if not np.all(np.isfinite(worst)) or not np.all(np.isfinite(bound)) or np.any(worst > bound):
        raise ArithmeticError(f"sample outside enclosure, errors {worst}, bounds {bound}")
    return np.divide(worst, bound, out=np.zeros_like(worst), where=bound > 0)


def contained(name, x, v, rho, days, j2):
    """Compare the state of each corner with its affine form at equal transformed time."""
    F, h = formulation(name, j2)
    cs = corners(rho)
    y = np.stack(state(name, (x + cs[:, :3]).T, (v + cs[:, 3:]).T, j2))
    done = 0
    for rec in run(name, x, v, rho, days, j2, 0.0):
        while done < rec.steps:
            y = np.stack([c.sum(-1) for c in taylor(F, y, h)])
            done += 1
        ratio = ratios(y.T - rec.c - cs @ rec.L.T, rec.zb)
        top = int(ratio.argmax())
        yield rec.t * TU_S / 86400, ratio[top], top, np.delete(ratio, top).max()


def sample(x0s, v0s, times, j2, wsign=None, wbar=0.0, h=0.2):
    """Positions of sampled trajectories at the given times, by the proposer on `cart`.  With
    `wsign`, each trajectory has the acceleration wsign · wbar · sign(v), frozen on each step."""
    y = to_cart(x0s, v0s).T
    t, out = 0.0, []
    for target in times:
        while True:
            acc = None
            if wsign is not None:
                acc = [P(lift(wsign * wbar * np.sign(y[3 + i]))) for i in range(3)]
            co = taylor(lambda Y: cart(Y, j2, acc), y, h)
            if t + h > target:
                break
            y = np.stack([c.sum(-1) for c in co])
            t += h
        tau = (target - t) / h
        out.append(np.stack([(c * tau**_POW).sum(-1) for c in co[:3]], axis=1))
    return out


def elements(a, e, inc, raan, argp, nu):
    p = a * (1 - e * e)
    r = p / (1 + e * math.cos(nu))
    pf = np.array([r * math.cos(nu), r * math.sin(nu), 0.0])
    vf = np.array([-math.sin(nu), e + math.cos(nu), 0.0]) / math.sqrt(p)

    def rot(axis, ang):
        c, s = math.cos(ang), math.sin(ang)
        return (np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.0]]) if axis == 3
                else np.array([[1.0, 0, 0], [0, c, -s], [0, s, c]]))

    R = rot(3, raan) @ rot(1, inc) @ rot(3, argp)
    return R @ pf, R @ vf


def agree(x, v, name):
    """Gap in mm between the nominal regularized and Cartesian solutions after 200 steps."""
    F, h = formulation(name, J2)
    c = np.array(state(name, x, v, J2))
    for _ in range(200):
        c = np.array([p.sum() for p in taylor(F, c, h)])
    pos = sample(x[None], v[None], [c[12]], J2)[0][0]
    return np.abs(pos - c[0:3]).max() * DU_KM * 1e6, c[12] * TU_S / 86400.0


def measure(x, v, rho, days, wbar):
    cs = corners(rho)
    rows = []
    for name in (("ea+g", "ea", "sb", "cart") if wbar else ("ea", "sb", "cart")):
        t0 = time.monotonic()
        try:
            for rec in run(name.split("+")[0], x, v, rho, days, J2, wbar, name == "ea+g"):
                rows.append((name, rec, time.monotonic() - t0))
        except Rejected as err:
            rows.append((name, None, str(err)))

    signs = None
    if wbar:
        signs = np.concatenate([[0.0], np.ones(len(cs)), -np.ones(len(cs))])
        cs = np.vstack([cs, cs])
    params = np.vstack([np.zeros(6), cs])
    times = sorted({rec.t for _, rec, _ in rows if rec is not None})
    samples = dict(zip(times, sample(x + params[:, :3], v + params[:, 3:], times, J2, signs, wbar),
                       strict=True))
    print("field  day      sampled km  linear km   paired m  remainder m  ratio   tube km    K     s")
    for name, rec, info in rows:
        if rec is None:
            print(f"{name:5s}  rejected, {info}")
            continue
        pos = samples[rec.t]
        offsets = params @ rec.linear.T
        diff = pos - rec.c[:3] - offsets
        ratio = ratios(diff, rec.rem).max()
        extent = np.linalg.norm(pos - pos[0], axis=1).max()
        lin = np.linalg.norm(offsets, axis=1).max()
        paired = np.linalg.norm(diff, axis=1).max()
        print(f"{name:5s}  {rec.t * TU_S / 86400:7.4f}  {extent * DU_KM:10.4f} "
              f"{lin * DU_KM:10.4f} {paired * DU_KM * 1e3:10.4f} "
              f"{np.linalg.norm(rec.rem) * DU_KM * 1e3:12.4f} {ratio:6.3f} "
              f"{np.linalg.norm(rec.bound[:3]) * DU_KM:9.3f} {rec.K:4.1f} {info:5.0f}", flush=True)


def limits(dr, dv, w):
    """Round the decimal SI half-widths upward in the units of the orbit."""
    meters = 1000 * Fraction(str(DU_KM))
    seconds = Fraction(str(TU_S))

    def upper(a):
        x = float(a)
        return up(x) if x < a else x

    pos = upper(Fraction(str(dr)) / meters)
    vel = upper(Fraction(str(dv)) * seconds / meters)
    acc = upper(Fraction(str(w)) * seconds**2 / meters)
    return np.array([pos] * 3 + [vel] * 3), acc


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] in ("contained", "disturbed") else None
    days = [float(a) for a in sys.argv[2 if mode else 1 :]] or [1.0, 3.0, 7.0]
    if (any(not math.isfinite(d * 86400.0) or d <= 0 for d in days)
            or any(a >= b for a, b in zip(days, days[1:]))):
        raise SystemExit("days must be finite, positive, and increasing")
    x, v = elements(7000.0 / DU_KM, 0.001, math.radians(98.0), math.radians(30.0),
                    math.radians(40.0), math.radians(10.0))
    for name in ("sb", "ea"):
        gap, at = agree(x, v, name)
        print(f"cart and {name} positions differ by {gap:.3g} mm after {at:.2f} days")

    cases = [
        ("10 m, 1 mm/s", 10.0, 1e-3, 0.0),
        ("10 m, 1 cm/s", 10.0, 1e-2, 0.0),
        ("100 m, 10 cm/s", 100.0, 1e-1, 0.0),
    ]
    disturbed = [(f"10 m, 1 cm/s, |w| <= {w:g} m/s2 per axis", 10.0, 1e-2, w)
                 for w in (1e-7, 1e-8, 1e-9)]
    if mode == "disturbed":
        cases = disturbed
    elif mode is None:
        cases.append(disturbed[0])
    for label, dr, dv, w in cases:
        rho, wbar = limits(dr, dv, w)
        if mode == "contained":
            try:
                for day, ratio, top, rest in contained("ea", x, v, rho, days, J2):
                    print(f"ea, box {label}, day {day:.4f}, largest ratio {ratio:.3g} in "
                          f"component {top}, {rest:.3g} in the others", flush=True)
            except Rejected as err:
                print(f"ea, box {label}, rejected, {err}", flush=True)
        else:
            print(f"\nInitial box {label}", flush=True)
            measure(x, v, rho, days, wbar)


if __name__ == "__main__":
    main()
