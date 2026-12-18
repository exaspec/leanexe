# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.5.3"]
# ///
"""Tests of the flow prototype.  Run with uv run tests/flow/check.py."""

from fractions import Fraction
import math
import unittest

import numpy as np

import width


class Flow(unittest.TestCase):
    def test_endpoint(self):
        # Every small term rounds away in a left-to-right sum.
        row = np.array([1.0] + [2.0**-54] * width.N)
        s, err = width.endpoint(row)
        exact = sum(map(Fraction, row))
        self.assertLessEqual(abs(exact - Fraction(s)), Fraction(err))

    def test_series(self):
        """Compare the nested evaluation with every term after h R, including the last A^N u."""
        n = width.N
        exact = sum(Fraction(4**j, 8 * math.factorial(j + 1)) for j in range(1, n))
        exact += Fraction(4**n, math.factorial(n))
        value = width.series(np.array([[4.0]]), np.array([1 / 8]), np.ones(1), 1.0)[0]
        self.assertGreaterEqual(Fraction(value), exact)
        self.assertAlmostEqual(value, float(exact), places=12)

    def test_cubic(self):
        """The matrices in Example.Cubic must use the same time as the candidate."""
        def field(y):
            return [y[0] * 0.0 + 1.0, 3.0 * y[0] * y[0]]

        eye = np.eye(2)
        rho = np.array([1 / 32, 0.0])
        start = width.Knot(np.zeros(2), eye, eye, eye, np.zeros(2), rho)
        end, bound, _ = width.step(field, 0.5, start, lambda tube: np.zeros(2))
        self.assertLess(bound[1], 1 / 32)
        for e in (-rho[0], rho[0]):
            y = np.array([0.5 + e, (0.5 + e) ** 3 - e ** 3])
            self.assertTrue(np.all(np.abs(y - end.c - end.L[:, 0] * e) <= end.zb))

    def test_disturbance(self):
        """The largest |λ′| in this tube occurs at the far end and the top of both intervals."""
        tube = [width.T(width.lift(0.0)) for _ in range(14)]
        y = width.lift(0.0)
        y[1] = 1 / 8
        tube[3] = width.T(y, 1 / 32)
        tube[4] = width.T(width.lift(1.0))
        tube[8] = width.T(width.lift(1.0), 1 / 64)
        W = width.disturbance("ea", tube, 1.0)
        required = (1 + Fraction(1, 64)) ** 3 * (1 + Fraction(1, 8) + Fraction(1, 32))
        self.assertGreaterEqual(Fraction(W[8]), required)

    def test_generators(self):
        """After x′ = w for one step and y′ = x for the next, x − y cancels the same w."""
        eye = np.eye(2)
        start = width.Knot(np.zeros(2), eye, eye, eye, np.zeros(2), np.zeros(2),
                           np.empty((0, 2)))
        mid, _, _ = width.step(lambda u: [a * 0.0 for a in u], 1.0, start,
                               lambda tube: np.array([1.0, 0.0]))
        end, _, _ = width.step(lambda u: [u[0] * 0.0, u[0]], 1.0, mid,
                               lambda tube: np.zeros(2))
        _, rem = end.image(np.array([[1.0, -1.0], [1.0, 1.0]]))
        self.assertLess(rem[0], 1e-12)
        self.assertGreaterEqual(rem[1], 2.0)

    def test_physical_time(self):
        """A tilted circular orbit has both a curvature error and a velocity error."""
        c = np.array([1., 0., 0., 0., 1., 0., 1., 0., 1., 0., 0., 0., 1., 1.])
        eye = np.eye(len(c))
        L = eye[:, [4, 5, 12]]
        rho = np.array([0.006, 0.1, 0.1])
        delta = np.zeros(len(c))
        knot = width.Knot(c, L, eye, eye, delta, rho)
        linear, rem = width.position("ea", knot, 0.0, 0.0)
        vy = math.sqrt(1 - rho[1] ** 2)
        for dt in (-rho[2], rho[2]):
            prediction = c[:3] + linear @ [vy - 1, rho[1], dt]
            actual = np.array([math.cos(dt), -vy * math.sin(dt), -rho[1] * math.sin(dt)])
            self.assertTrue(np.all(np.abs(actual - prediction) <= rem))


if __name__ == "__main__":
    unittest.main()
