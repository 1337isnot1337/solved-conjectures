"""Exact finite-circle check of the occupied-center gap bound."""

from fractions import Fraction as F
from random import Random


def verify(rng):
    m = rng.randrange(60, 101)
    period = 120*m
    sites = [(120*i + rng.randrange(-30, 31)) % period for i in range(m)]
    sites.sort()
    gap = max((sites[(i+1) % m] - sites[i]) % period for i in range(m))
    # Units: period is one turn. Uniform mass at radius r is 2r/period.
    # The supremum of the step-function error occurs at jump endpoints
    # or one-sided limits, or the boundary of the allowed radius interval.
    cutoff = period//4
    error = F(0)
    for x in sites:
        gaps = sorted(min((x-y) % period, (y-x) % period) for y in sites)
        for j, r in enumerate(gaps):
            if r <= cutoff:
                error = max(error, abs(F(j, m)-F(2*r, period)),
                            abs(F(j+1, m)-F(2*r, period)))
        error = max(error, abs(F(sum(r <= cutoff for r in gaps), m)-F(1, 2)))
    assert error < F(1, 40)
    assert F(gap, period) <= 6*error


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(200):
        verify(rng)
    print("Verified 200 exact cyclic support-gap bounds.")
