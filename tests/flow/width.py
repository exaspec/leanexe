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
  - the residual `M' - A M` for every `A` of that enclosure, and from it the distance of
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

The arithmetic is midpoint–radius arithmetic in binary64 with padding for rounding.  The padding
is conservative and not proved, the remainders of the initial sets are sampled, and the mapping
of the `sb` and `ea` sets to a fixed physical time is first order.  The script establishes no
theorem.  It prints, at checkpoints, the largest deviation of sampled true trajectories from the
center, the part of the enclosure that is the linear image of the initial box, and the part that
is the accumulated remainder.  For the case with a disturbance it also runs `ea` with signed
generators for the disturbance, the row `ea+g`.

Units: the Earth's equatorial radius, and the time in which `μ = 1` (806.81 s).

    uv run tests/flow/width.py [days ...]
    uv run tests/flow/width.py contained [days ...]
"""

import itertools
import math
import sys
import time
from types import SimpleNamespace

import numpy as np

N = 16  # degree of the polynomials in the local time
M1 = N + 1
UA = 2.0**-52  # padding of a sum
UC = 2.0**-48  # padding of a convolution of at most 17 products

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


class T:
    """A set of functions on [0, 1]: polynomials with coefficients `m ± r`, plus a function
    bounded by `e`."""

    __slots__ = ("m", "r", "e")

    def __init__(self, m, r=None, e=None):
        self.m = m
        self.r = np.zeros_like(m) if r is None else r
        self.e = np.zeros(m.shape[:-1]) if e is None else e

    def __add__(self, o):
        if isinstance(o, T):
            m = self.m + o.m
            return T(m, self.r + o.r + UA * np.abs(m), self.e + o.e)
        m = self.m + lift(o)
        return T(m, self.r + UA * np.abs(m), self.e)

    __radd__ = __add__

    def __neg__(self):
        return T(-self.m, self.r, self.e)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, T):
            m = self.m * o
            return T(m, self.r * abs(o) + UA * np.abs(m), self.e * abs(o))
        am, bm = np.abs(self.m), np.abs(o.m)
        full = conv(self.m, o.m)
        ab = conv(am, bm)
        # conv(|a|, rb) + conv(ra, |b|) + conv(ra, rb), and the padding of the products' rounding
        fr = np.maximum(conv(am + self.r, bm + o.r) - ab, 0.0) + 3.0 * UC * ab
        hi = np.abs(full[..., M1:]).sum(-1) + fr[..., M1:].sum(-1)
        ba = (am + self.r).sum(-1)
        bb = (bm + o.r).sum(-1)
        e = (hi + self.e * bb + o.e * ba + self.e * o.e) * (1 + 2.0**-40)
        return T(full[..., :M1], fr[..., :M1], e)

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
    k = (1.5 * j2) * (u3 * w)
    q = (z * z) * w * 5.0
    ax = -(x * u3) - k * (x * (1.0 - q))
    ay = -(y * u3) - k * (y * (1.0 - q))
    az = -(z * u3) - k * (z * (3.0 - q))
    if acc is not None:
        ax, ay, az = ax + acc[0], ay + acc[1], az + acc[2]
    du = -(u3 * (x * vx + y * vy + z * vz))
    return [vx, vy, vz, ax, ay, az, du]


def sb(Y, j2):
    """State x (3), y = r v (3), r, σ = x·v, β, ε (3), t, ρ = 1/r in the fictitious time s with
    dt = r ds.  With P the perturbing acceleration and α = 2μ/r - v²: y' = -α x - μ ε + r² P,
    μ ε' = 2 (y·P) x - (x·P) y - (x·y) P, σ' = μ - α r + r (x·P), t' = r, ρ' = -σ ρ².  P is J2's
    acceleration, the gradient of R = k ρ³ (1/3 - z² ρ²) with k = 1.5 J2 μ Re², and r² ρ⁵ and
    r ρ⁵ are written ρ³ and ρ⁴.  The state β = α + 2R is twice the negative of the total energy,
    which the motion conserves, so β' = 0 and the field uses α = β - 2R."""
    x0, x1, x2, y0, y1, y2, r, sg, be, e0, e1, e2, _t, rho = Y
    r2 = rho * rho
    r3 = r2 * rho
    r4 = r2 * r2
    k3, k4, k5 = r3 * (1.5 * j2), r4 * (1.5 * j2), (r4 * rho) * (1.5 * j2)
    q = (x2 * x2) * r2 * 5.0
    q1, q3 = 1.0 - q, 3.0 - q
    al = be - k3 * (2.0 / 3.0 - q * 0.4)
    b = [x0 * q1, x1 * q1, x2 * q3]
    xs, ys, es = [x0, x1, x2], [y0, y1, y2], [e0, e1, e2]
    yp = y0 * b[0] + y1 * b[1] + y2 * b[2]
    xp = x0 * b[0] + x1 * b[1] + x2 * b[2]
    xy = x0 * y0 + x1 * y1 + x2 * y2
    fy = [-(al * xs[i]) - es[i] - k3 * b[i] for i in range(3)]
    fe = [-(k5 * ((yp * xs[i]) * 2.0 - xp * ys[i] - xy * b[i])) for i in range(3)]
    fsg = (1.0 - al * r) - k4 * xp
    return [y0, y1, y2, *fy, sg, fsg, be * 0.0, *fe, r, -(sg * r2)]


def to_sb(x, v, j2):
    r = np.linalg.norm(x, axis=-1)
    v2 = (v * v).sum(-1)
    xv = (x * v).sum(-1)
    eps = (v2 - 1.0 / r)[..., None] * x - xv[..., None] * v
    R = 1.5 * j2 / r**3 * (1.0 / 3.0 - (x[..., 2] / r) ** 2)
    one = np.ones_like(r)
    return np.concatenate(
        [x, r[..., None] * v, r[..., None], xv[..., None], (2.0 / r - v2 + 2.0 * R)[..., None],
         eps, 0.0 * one[..., None], (1.0 / r)[..., None]], axis=-1)


def ea(Y, j2):
    """State x (3), y = dx/dτ (3), r, σ = dr/dτ, λ, ε (3), t, ρ = 1/r in the fictitious time τ
    with dt = λ r dτ, where λ = (2μ/r - v² + 2R)^(-1/2) and the total energy is -1/(2λ²).  The
    field is that of `sb` with the derivatives scaled by λ and with λ² α = 1 - 2R λ²:
    y' = -x + λ² (2R x - μ ε + r² P), σ' = -r + λ² (μ + 2R r + r (x·P)), t' = λ r, λ' = 0,
    ρ' = -σ ρ², and the equation of ε keeps its form.  Two-body motion is then a harmonic
    oscillator of frequency 1 for every energy, and τ advances as the eccentric anomaly."""
    x0, x1, x2, y0, y1, y2, r, sg, lam, e0, e1, e2, _t, rho = Y
    r2 = rho * rho
    r3 = r2 * rho
    r4 = r2 * r2
    k3, k4, k5 = r3 * (1.5 * j2), r4 * (1.5 * j2), (r4 * rho) * (1.5 * j2)
    q = (x2 * x2) * r2 * 5.0
    q1, q3 = 1.0 - q, 3.0 - q
    R2 = k3 * (2.0 / 3.0 - q * 0.4)
    l2 = lam * lam
    b = [x0 * q1, x1 * q1, x2 * q3]
    xs, ys, es = [x0, x1, x2], [y0, y1, y2], [e0, e1, e2]
    yp = y0 * b[0] + y1 * b[1] + y2 * b[2]
    xp = x0 * b[0] + x1 * b[1] + x2 * b[2]
    xy = x0 * y0 + x1 * y1 + x2 * y2
    fy = [l2 * (R2 * xs[i] - es[i] - k3 * b[i]) - xs[i] for i in range(3)]
    fe = [-(k5 * ((yp * xs[i]) * 2.0 - xp * ys[i] - xy * b[i])) for i in range(3)]
    fsg = l2 * ((1.0 + R2 * r) - k4 * xp) - r
    return [y0, y1, y2, *fy, sg, fsg, lam * 0.0, *fe, lam * r, -(sg * r2)]


def to_ea(x, v, j2):
    r = np.linalg.norm(x, axis=-1)
    v2 = (v * v).sum(-1)
    xv = (x * v).sum(-1)
    eps = (v2 - 1.0 / r)[..., None] * x - xv[..., None] * v
    R = 1.5 * j2 / r**3 * (1.0 / 3.0 - (x[..., 2] / r) ** 2)
    lam = (2.0 / r - v2 + 2.0 * R) ** -0.5
    one = np.ones_like(r)
    return np.concatenate(
        [x, (lam * r)[..., None] * v, r[..., None], (lam * xv)[..., None], lam[..., None], eps,
         0.0 * one[..., None], (1.0 / r)[..., None]], axis=-1)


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


def box(B, C, delta):
    """The bound of |ζ| from |C ζ| ≤ delta and the approximate inverse B of C, and the padded
    entries of |I - B C|: ζ = B (C ζ) + (I - B C) ζ gives |ζ| ≤ |B| delta + η/(1 - η) max(|B| delta)
    for a bound η < 1 of the row sums of |I - B C|."""
    absB = np.abs(B)
    resid = np.abs(np.eye(len(delta)) - B @ C) + UC * (absB @ np.abs(C))
    eta = resid.sum(1).max()
    if not eta < 0.5:
        raise Rejected("the inverse of the basis is not accurate")
    Bd = absB @ delta
    return Bd + eta / (1 - eta) * Bd.max(), resid


def step(F, c, h, L, C, B, delta, rho, W, Gam=None):
    """One segment.  The solutions at its start are c + L r + ζ with |r| ≤ rho the initial
    parameters and |C ζ| ≤ delta the accumulated remainder, in the coordinates of the initial
    time, B is an approximate inverse of C, and every solution has x' - F(x) within ±W.  Returns
    the next center, L, C, B, and delta, and the bound on |x - p| over the segment.

    With `Gam`, a matrix whose rows are generators, the solutions at the start are
    c + L r + ζ + Σ_j θ_j Gam[j] with |θ_j| ≤ 1.  The step maps each generator by M(h) with
    its sign and adds one generator h W_i e_i for each component with W_i > 0, so that the effect
    of the disturbance of an earlier segment enters the bounds as the absolute value of its image
    and not as the sum of the absolute values of a remainder drawn back and of its image."""
    n = len(c)
    coef = taylor(F, c, h)
    cf = np.stack(coef)
    g0 = seeds(n, P)
    Ac = np.stack([f.g.c for f in F([D(P(coef[i]), g0[i]) for i in range(n)])]).transpose(2, 0, 1)
    Mc = variational(Ac, h)
    absM = np.abs(Mc)

    # The residual p' - F(p), with the derivative in the time and not in τ.
    Fp = F([T(coef[i]) for i in range(n)])
    dp = np.zeros((n, M1))
    dp[:, :N] = cf[:, 1:] * np.arange(1, M1) / h
    Rp = np.array([(np.abs(dp[i] - Fp[i].m) + Fp[i].r + UA * np.abs(dp[i])).sum() + Fp[i].e
                   for i in range(n)])

    absL = np.abs(L)
    zb, resid = box(B, C, delta)
    gsum = np.zeros(n) if Gam is None else np.abs(Gam).sum(0)
    spread = absL @ rho + zb + gsum
    base = (np.abs(Mc @ L).sum(0) @ rho + np.abs(Mc @ B).sum(0) @ delta
            + absM.sum(0) @ (resid @ zb) + absM.sum(0) @ gsum)
    dM = np.zeros_like(Mc)
    dM[:N] = Mc[1:] * (np.arange(1, M1)[:, None, None] / h)
    tot = Rp + W
    rad = 1.5 * base + 1e-13
    gt = seeds(n, T)
    for _ in range(8):
        tube = []
        for i in range(n):
            r = np.zeros(M1)
            r[0] = rad[i]
            tube.append(D(T(coef[i], r), gt[i]))
        Fb = F(tube)
        Am = np.stack([f.g.m for f in Fb]).transpose(2, 0, 1)
        Ar = np.stack([f.g.r for f in Fb]).transpose(2, 0, 1)
        Ae = np.stack([f.g.e for f in Fb])
        full_m = np.zeros((2 * N + 1, n, n))
        full_r = np.zeros_like(full_m)
        for a in range(M1):
            full_m[a : a + M1] += Am[a] @ Mc
            full_r[a : a + M1] += Ar[a] @ absM + UC * (np.abs(Am[a]) @ absM)
        # |A M - M'| entry by entry, for every A of the enclosure and every time of the segment.
        RM = (np.abs(dM - full_m[:M1]).sum(0) + np.abs(full_m[M1:]).sum(0) + full_r.sum(0)
              + Ae @ absM.sum(0))
        # Abar bounds |A| entry by entry, and Ebar bounds the integral of exp(Abar u) over [0, h],
        # which bounds entry by entry the integral of every fundamental matrix of the inclusion.
        Abar = np.abs(Am).sum(0) + Ar.sum(0) + Ae
        K = Abar.sum(1).max()
        if not K * h < 30.0:
            raise Rejected("the Jacobian's bound is too large")
        Ebar, term = np.zeros((n, n)), h * np.eye(n)
        for k in range(1, 13):
            Ebar += term
            term = term @ Abar * (h / (k + 1))
        Ebar += h * (K * h) ** 12 / math.factorial(13) * math.exp(K * h)
        Dbar = Ebar @ RM  # |Ψ - M| entry by entry
        dvec = Ebar @ tot  # the part of x - p that the residual and the disturbance give
        bound = base + Dbar @ spread + dvec
        if Gam is not None:
            dvec = Ebar @ Rp + (Ebar - h * np.eye(n)) @ W
        if not np.all(np.isfinite(bound)):
            raise Rejected("nonfinite bound")
        if np.all(bound < rad):
            break
        rad = 1.5 * bound + 1e-13
    else:
        raise Rejected("the bound did not fall below the tube radius")

    Mh = Mc.sum(0)
    absMh = absM.sum(0)
    L1 = Mh @ L
    B1 = Mh @ B
    C1 = np.linalg.inv(B1)
    absC1 = np.abs(C1)
    rc = UA * np.abs(cf).sum(1)
    q = Dbar @ spread + dvec + rc
    if Gam is not None:
        q = q + UC * (np.abs(Gam) @ absMh.T).sum(0)
        Gam = np.vstack([Gam @ Mh.T, np.diag(h * W)[W > 0]])
    # |C1 (M(h) L - L1)| rho and |C1 M(h) - C| zb, with padding for the products.
    lin = absC1 @ ((np.abs(Mh @ L - L1) + UC * (absMh @ absL)) @ rho)
    back = (np.abs(C1 @ Mh - C) + UC * (absC1 @ absMh)) @ zb
    delta1 = delta + lin + back + absC1 @ q
    return cf.sum(1), L1, C1, B1, delta1, bound, (K, RM.sum(1).max(), Rp.max()), Gam


def corners(rho):
    signs = np.array(list(itertools.product([-1.0, 1.0], repeat=len(rho))))
    return signs * rho


def jacobian(f, x, v, step_=1e-6):
    cols = []
    for k in range(6):
        d = np.zeros(6)
        d[k] = step_
        cols.append((f(x + d[:3], v + d[3:]) - f(x - d[:3], v - d[3:])) / (2 * step_))
    return np.stack(cols, axis=1)


def initial(f, x, v, rho):
    """The center, the matrix of the linear part, and a sampled remainder of the initial set."""
    c = f(x, v)
    A = jacobian(f, x, v)
    cs = corners(rho)
    rem = np.abs(f(x + cs[:, :3], v + cs[:, 3:]) - c - cs @ A.T).max(0)
    return c, A, 2.0 * rem + 1e-15


def disturbance(name, c, wbar):
    """Bounds on x' - F(x), component by component, for an acceleration w outside the field with
    |w| ≤ wbar on each axis, from the center's state with a margin for the tube."""
    if name == "cart":
        return np.array([0, 0, 0, wbar, wbar, wbar, 0.0])
    ax, ay, r = np.abs(c[0:3]), np.abs(c[3:6]), c[6]
    yw, xw, xy = ay.sum() * wbar, ax.sum() * wbar, abs(c[0:3] @ c[3:6])
    W = np.zeros(14)
    W[9:12] = 2.0 * yw * ax + xw * ay + xy * wbar
    if name == "sb":
        # y' gains r² w, σ' gains r (x·w), and β' = -2 y·w.
        W[3:6], W[7], W[8] = r * r * wbar, r * xw, 2.0 * yw
    else:
        # λ' = λ³ (y·w), and y' and σ' gain (λ'/λ) y + λ² r² w and (λ'/λ) σ + λ² r (x·w).
        l2 = c[8] * c[8]
        W[3:6] = l2 * (yw * ay + r * r * wbar)
        W[7] = l2 * (yw * abs(c[7]) + r * xw)
        W[8] = l2 * c[8] * yw
    return 1.05 * W


def formulation(name, j2):
    """The field, the map from position and velocity to its state, the step, and the dimension."""
    if name == "cart":
        return (lambda Y: cart(Y, j2)), to_cart, 0.2, 7
    if name == "sb":
        return (lambda Y: sb(Y, j2)), (lambda a, b: to_sb(a, b, j2)), 0.2, 14
    return (lambda Y: ea(Y, j2)), (lambda a, b: to_ea(a, b, j2)), 0.2, 14


def run(name, x, v, rho, days, j2, wbar, generators=False):
    """Runs one formulation to the last checkpoint.  At each checkpoint yields a record with the
    physical time `t`, the count of steps, the center `c`, the matrix `L`, the bound `zb` of the
    remainder, the segment's bound, the bound `K` of the Jacobian's row sums, `D`, and `rem`: to
    first order, the position of a solution at the time `t` less the center's is `D L r` for its
    initial parameters `r` plus a vector within ±`rem`."""
    F, f, h, n = formulation(name, j2)
    c, L, delta = initial(f, x, v, rho)
    B, C = np.eye(n), np.eye(n)
    Gam = np.zeros((0, n)) if generators else None
    targets = [d * 86400.0 / TU_S for d in days]
    t, steps = 0.0, 0
    while targets:
        W = disturbance(name, c, wbar)
        try:
            with np.errstate(all="ignore"):
                c, L, C, B, delta, bound, diag, Gam = step(F, c, h, L, C, B, delta, rho, W, Gam)
        except Rejected as err:
            raise Rejected(f"{err}, after {t * TU_S / 86400:.3f} days") from None
        steps += 1
        t = t + h if name == "cart" else c[12]
        if t >= targets[0]:
            targets.pop(0)
            if name == "cart":
                Dm = np.eye(7)[0:3]
            else:
                vel = c[3:6] / c[6] / (c[8] if name == "ea" else 1.0)
                Dm = np.eye(14)[0:3] - np.outer(vel, np.eye(14)[12])
            zb, resid = box(B, C, delta)
            rem = np.abs(Dm @ B) @ delta + np.abs(Dm) @ (resid @ zb)
            if generators:
                rem = rem + np.abs(Gam @ Dm.T).sum(0)
            yield SimpleNamespace(t=t, steps=steps, c=c, L=L, zb=zb, bound=bound, K=diag[0],
                                  D=Dm, rem=rem)


def contained(name, x, v, rho, days, j2):
    """Tests the affine form on the solutions from the corners of the box, with no disturbance.
    Each is integrated by the proposer in the same field for the same count of steps, and its
    state less `c + L r` is compared with the bound `zb` of the remainder, component by component.
    Returns, at each checkpoint, the largest ratio, at most 1 when the form holds on the samples,
    the index of its component, and the largest ratio among the other components."""
    F, f, h, _ = formulation(name, j2)
    cs = corners(rho)
    y = f(x + cs[:, :3], v + cs[:, 3:]).T
    done, out = 0, []
    for rec in run(name, x, v, rho, days, j2, 0.0):
        while done < rec.steps:
            y = np.stack([c.sum(-1) for c in taylor(F, y, h)])
            done += 1
        ratio = (np.abs(y.T - rec.c - cs @ rec.L.T) / rec.zb).max(0)
        top = int(ratio.argmax())
        out.append((rec.t * TU_S / 86400, ratio[top], top, np.delete(ratio, top).max()))
    return out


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


def agree(F, c):
    """The gap in mm between a regularized field's position and that of `cart` at the same
    physical time, after 200 steps."""
    for _ in range(200):
        c = np.array([p.sum() for p in taylor(F, c, 0.2)])
    pos = sample(c[None, 0:3] * 0 + X0[None], V0[None], [c[12]], J2)[0][0]
    return np.abs(pos - c[0:3]).max() * DU_KM * 1e6, c[12] * TU_S / 86400.0


def main():
    check = sys.argv[1:2] == ["contained"]
    days = [float(a) for a in sys.argv[2 if check else 1 :]] or [1.0, 3.0, 7.0]
    x, v = elements(7000.0 / DU_KM, 0.001, math.radians(98.0), math.radians(30.0),
                    math.radians(40.0), math.radians(10.0))
    global X0, V0
    X0, V0 = x, v
    for name, F, c in (("sb", lambda Y: sb(Y, J2), to_sb(x, v, J2)),
                       ("ea", lambda Y: ea(Y, J2), to_ea(x, v, J2))):
        gap, at = agree(F, c)
        print(f"cart and {name} positions differ by {gap:.3g} mm after {at:.2f} days")

    cases = [
        ("10 m, 1 mm/s", 10.0, 1e-3, 0.0),
        ("10 m, 1 cm/s", 10.0, 1e-2, 0.0),
        ("100 m, 10 cm/s", 100.0, 1e-1, 0.0),
        ("10 m, 1 cm/s, |w| <= 1e-7 m/s2 per axis", 10.0, 1e-2, 1e-7),
    ]
    for label, dr, dv, w in cases:
        rho = np.array([dr / (DU_KM * 1e3)] * 3 + [dv * TU_S / (DU_KM * 1e3)] * 3)
        wbar = w * TU_S**2 / (DU_KM * 1e3)
        if check:
            if not w:
                for day, ratio, top, rest in contained("ea", x, v, rho, days, J2):
                    print(f"ea, box {label}, day {day:.2f}: largest ratio {ratio:.3g} in "
                          f"component {top}, {rest:.3g} in the others", flush=True)
            continue
        cs = corners(rho)
        rows = []
        order = ("ea+g", "ea", "sb", "cart") if w else ("ea", "sb", "cart")
        for name in order:
            t0 = time.time()
            try:
                for rec in run(name[:2] if name == "ea+g" else name, x, v, rho, days, J2, wbar,
                               name == "ea+g"):
                    lin = np.linalg.norm(cs @ (rec.D @ rec.L).T, axis=1).max()
                    rows.append((rec.t, name, lin, np.linalg.norm(rec.rem),
                                 np.linalg.norm(rec.bound[0:3]), rec.K, time.time() - t0))
            except Rejected as err:
                rows.append((math.inf, name, str(err)))
        x0s = np.concatenate([x[None], x + cs[:, :3]])
        v0s = np.concatenate([v[None], v + cs[:, 3:]])
        ws = None
        if w:
            x0s, v0s = np.concatenate([x0s, x0s[1:]]), np.concatenate([v0s, v0s[1:]])
            ws = np.concatenate([[0.0], np.ones(64), -np.ones(64)])
        rows.sort(key=lambda row: row[0])
        times = [row[0] for row in rows if math.isfinite(row[0])]
        smp = [np.linalg.norm(pos[1:] - pos[0], axis=1).max()
               for pos in sample(x0s, v0s, times, J2, ws, wbar)]
        print(f"\nInitial box {label}")
        print("field  day     sampled km   linear km    remainder km   tube km    K     s")
        for row in sorted(rows, key=lambda row: (order.index(row[1]), row[0])):
            if not math.isfinite(row[0]):
                print(f"{row[1]:5s}  rejected: {row[2]}")
                continue
            t, name, lin, rem, tube, K, secs = row
            print(f"{name:5s}  {t * TU_S / 86400:5.2f}  {smp[times.index(t)] * DU_KM:11.4f}  "
                  f"{lin * DU_KM:11.4f}  {rem * DU_KM:13.6f}  {tube * DU_KM:9.3f}  {K:4.1f}  "
                  f"{secs:5.0f}", flush=True)


if __name__ == "__main__":
    main()
