#!/usr/bin/env python3
"""Integrate shift estimators directly on balanced rational step profiles."""

from fractions import Fraction as F
from itertools import combinations, product


def grid_statistics(spins, n, m):
    total = n*m
    if len(spins) != total or sum(spins) != 0:
        raise ValueError("unbalanced grid")
    moment, energy = [], []
    for cells in cut_rows(spins, n, m):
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


def cut_rows(spins, n, m):
    prefix = [F(0)]
    for spin in spins:
        prefix.append(prefix[-1] + spin)
    return [[(prefix[min(n*m, (i+1)*m-r)] - prefix[max(0, i*m-r)])/m
             for i in range(n+1)] for r in range(m+1)]


def check_additional_cases():
    n, m = 2, 3
    count = 0
    weights = (F(0), F(1), F(-1, 2))
    increments = [b-a for a, b in zip(weights, weights[1:])]
    for spins in product((-1, 0, 1), repeat=n*m):
        if sum(spins):
            continue
        count += 1
        rows = cut_rows(spins, n, m)
        means = rows[0][:n]
        values = [sum(w*z for w, z in zip(weights, row)) for row in rows]
        mean = sum((a+b)/(2*m) for a, b in zip(values, values[1:]))
        integral = F(0)
        for k, spin in enumerate(spins):
            i, j = divmod(k, m)
            t = F(2*j+1, 2*m)
            integral += spin*((1-t)*weights[i]+t*weights[i+1])/m
        drift = sum(e*b for e, b in zip(increments, means))
        width = abs(drift) + sum(abs(e)*(1-b*b)/2 for e, b in zip(increments, means))
        if mean != integral or values[-1]-values[0] != drift:
            raise ValueError("weighted estimator has wrong mean or drift")
        if not convex_order([v-mean for v in values], width/2):
            raise ValueError("weighted convex test failed")

        # Compute the zero-padded overlap at both signs of every fine knot up to Delta.
        density = [F(1+z, 2) for z in spins]
        def overlap(k):
            return F(2, n*m)*sum(p*(1-density[j+k]) for j, p in enumerate(density)
                                  if 0 <= j+k < n*m)
        disagreements = [overlap(j)+overlap(-j) for j in range(m+1)]
        central = F(0)
        for j, (a, b) in enumerate(zip(disagreements, disagreements[1:])):
            left, right = 1-F(j, m), 1-F(j+1, m)
            central += (left*a + (left+right)*(a+b) + right*b)/(6*m)
        if disagreements[-1] > 6*central:
            raise ValueError("one-bin disagreement exceeds its spacing bound")
        periodic = [[row[0]+row[-1], *row[1:-1]] for row in rows]
        energy = sum((a*a+a*b+b*b)/(3*m) for first, second in zip(periodic, periodic[1:])
                     for a, b in zip(first, second))
        d = 1-energy/n
        if not 2*central <= d <= 2*central + F(2, 3*n):
            raise ValueError("incorrect boundary correction")
        best = max(periodic, key=lambda row: sum(z*z for z in row))
        p = [(1+z)/2 for z in best]
        chosen = set(sorted(range(n), key=p.__getitem__, reverse=True)[:n//2])
        word = [int(i in chosen) for i in range(n)]
        error = F(2, n)*sum(abs(y-v) for y, v in zip(word, p))
        jumps = sum(y != word[(i+1) % n] for i, y in enumerate(word))
        if error > d or jumps > n*d + 3*n*central + 1:
            raise ValueError("balanced rounding or jump estimate failed")
    print(f"Checked interpolation, nonperiodic moments and balanced rounding on {count} cases.")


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
    print(f"Checked all convex tests in {tested} balanced step-profile cases and at all offsets.")
    check_additional_cases()
    print("Shrinking the sharp mixed-cell radius of 1/9 by a factor of 999/1000 failed.")


if __name__ == "__main__":
    main()
