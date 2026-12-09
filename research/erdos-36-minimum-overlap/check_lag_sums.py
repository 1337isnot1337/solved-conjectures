#!/usr/bin/env python3
"""Replay the lag allocation on rational grids and compare with direct overlap integrals."""

from fractions import Fraction as Q
from itertools import product

from check_bands import direct_bands


def knots(a):
    n = len(a)
    return [Q(2, n)*sum(a[i]*(1-a[i+j]) for i in range(n) if 0 <= i+j < n)
            for j in range(1-n, n)]


def run_bound(v):
    return max(sum(v[p:q+1])/(q-p+2) for p in range(len(v)) for q in range(p, len(v)))


def allocate(v, cap):
    """Fill the previous band before carrying the rest into the current band."""
    previous = Q(0)
    for weight in v:
        left = min(weight, cap-previous)
        previous = weight-left
        if previous > cap:
            return False
    return True


def check(a, coarse_n):
    fine = knots(a)
    fine_bound = run_bound(fine)
    assert allocate(fine, fine_bound) and not allocate(fine, fine_bound-Q(1, 10000))
    step = len(a)//coarse_n
    means = [sum(a[i:i+step])/step for i in range(0, len(a), step)]
    bound = run_bound(knots(means))
    assert bound <= fine_bound
    assert bound <= max(direct_bands(a, coarse_n))

    # Linearly interpolated step overlaps, at m equally spaced points of a common phase.
    v = dict(zip(range(1-len(a), len(a)), fine))
    phase = Q(2, 5)
    for m in (1, len(a), 2*len(a)):
        for p in range(1-len(a)-m, len(a)+1):
            total = sum((1-phase)*v.get(j, 0) + phase*v.get(j+1, 0) for j in range(p,p+m))
            assert total <= (m+1)*fine_bound


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python so the exact assertions run.')
    count = 0
    for n, parent in ((4, 2), (6, 3)):
        for a in product((Q(0), Q(1, 2), Q(1)), repeat=n):
            if sum(a) == Q(n, 2):
                check(a, parent)
                count += 1
    assert run_bound(knots([Q(1, 2)]*2)) == Q(1, 4)
    print(f'Checked exact allocations, refinement, and overlap estimates for {count} balanced grids.')
