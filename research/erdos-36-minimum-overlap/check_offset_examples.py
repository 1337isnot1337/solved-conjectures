#!/usr/bin/env python3
"""Integrate shift estimators directly on balanced rational step profiles."""

from fractions import Fraction as F
from itertools import combinations, product


def grid_statistics(spins, n, m):
    total = n*m
    if len(spins) != total or sum(spins) != 0:
        raise ValueError("unbalanced grid")
    prefix = [F(0)]
    for spin in spins:
        prefix.append(prefix[-1] + spin)
    moment, energy = [], []
    for r in range(m+1):
        cells = []
        for i in range(n+1):
            left = max(0, i*m-r)
            right = min(total, (i+1)*m-r)
            cells.append((prefix[right]-prefix[left])/m)
        moment.append(sum(F(-2*(2*i+1-n), n*n)*z for i, z in enumerate(cells)))
        energy.append((cells[0]+cells[-1])**2 + sum(z*z for z in cells[1:-1]))
    mean = sum((a+b)/(2*m) for a,b in zip(moment, moment[1:]))
    physical = sum(F(-2*(2*i+1-total), total**2)*z for i,z in enumerate(spins))
    if mean != physical or moment[0] != moment[-1]:
        raise ValueError("incorrect physical moment or endpoint")
    # Q is convex between grid knots. The largest Q gives the narrowest uniform law.
    half_width = (1 - max(energy)/n)/n
    return [x-mean for x in moment], half_width


def call_value(a, b, t):
    lo, hi = sorted((a, b))
    if t >= hi:
        return F(0)
    if t <= lo:
        return (lo+hi)/2 - t
    return (hi-t)**2/(2*(hi-lo))


def convex_order(values, radius):
    # On each interval of thresholds the difference of the stop-loss functions
    # is quadratic. Include an interior minimum whenever the quadratic has one.
    m = len(values)-1
    def difference(t):
        return call_value(-radius, radius, t) - sum(
            call_value(a, b, t) for a, b in zip(values, values[1:]))/m

    knots = sorted({-radius, radius, *values})
    endpoints = [difference(t) for t in knots]
    if min(endpoints) < 0:
        return False
    for i, (lo, hi) in enumerate(zip(knots, knots[1:])):
        a, b = endpoints[i:i+2]
        middle = difference((lo+hi)/2)
        # In the coordinate x=(t-lo)/(hi-lo) the polynomial is a+linear*x+curvature*x^2.
        curvature = 2*(a+b-2*middle)
        linear = b-a-curvature
        if curvature > 0 and -2*curvature < linear < 0 and 4*curvature*a < linear**2:
            return False
    return True


def main():
    tested = 0
    for n, m in ((2, 2), (2, 3), (2, 4), (3, 2), (4, 2), (2, 5), (5, 2)):
        for plus in combinations(range(n*m), n*m//2):
            positive = set(plus)
            spins = [1 if k in positive else -1 for k in range(n*m)]
            values, radius = grid_statistics(spins, n, m)
            if not convex_order(values, radius):
                raise ValueError((n, m, spins))
            tested += 1
    for spins in product((-1, 0, 1), repeat=6):
        if sum(spins) == 0:
            values, radius = grid_statistics(spins, 2, 3)
            if not convex_order(values, radius):
                raise ValueError(spins)
            tested += 1
    # One active alternating bin, with the two others constantly positive and negative.
    values, radius = grid_statistics([1, -1, 1, 1, -1, -1], 3, 2)
    if radius != F(1, 9) or convex_order(values, radius*F(999, 1000)):
        raise ValueError("the sharpness control failed")
    print(f"Checked all convex tests for {tested} balanced step profiles and all offsets.")
    print("Shrinking the sharp mixed-cell radius of 1/9 by a factor of 999/1000 failed.")


if __name__ == "__main__":
    main()
