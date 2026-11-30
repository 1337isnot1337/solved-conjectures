"""Exact rational checks of the short-chord estimate before taking square roots."""

from fractions import Fraction as F
from random import Random


def verify():
    rng = Random(657)
    for _ in range(2000):
        t = F(rng.randrange(1, 700), 10000)
        # A rational unit point from stereographic parametrization at t.
        x = (1 - t * t) / (1 + t * t)
        y = 2 * t / (1 + t * t)
        assert x * x + y * y == 1
        h = F(rng.randrange(1, 100), 10**6)
        r1 = 1 + h * F(rng.randrange(-100, 101), 100)
        r2 = 1 + h * F(rng.randrange(-100, 101), 100)
        d02 = (1 - x) ** 2 + y * y
        d2 = (r1 - r2 * x) ** 2 + (r2 * y) ** 2
        assert d2 == (r1 - r2) ** 2 + r1 * r2 * d02
        assert abs(d2 - d02) <= 3 * h * d02 + 4 * h * h
        # This is |d−d0| <= 3h*d0 + 4h^2/d0 after the coarser divisor d0.
        # The third assertion justifies replacing d0 by t up to absolute factors.
        assert 2 * t * t <= d02 <= 4 * t * t
    print("Verified 2000 exact rational short-chord cases.")


if __name__ == "__main__":
    verify()
