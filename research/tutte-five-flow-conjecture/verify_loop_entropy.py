#!/usr/bin/env python3
"""Exact rational certificate for the girth-twelve matching bound.

The graph theorem is proved in FOURIER-LOOPS.md. This checks its finite
Hermite-interpolation calculation, including rigorous logarithm bounds.
Only Python's standard library is needed; no floating-point assertion is used.
"""

from fractions import Fraction as F


def add(a, b):
    return [
        (a[i] if i < len(a) else F(0))
        + (b[i] if i < len(b) else F(0))
        for i in range(max(len(a), len(b)))
    ]


def scale(a, c):
    return [c * x for x in a]


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def evaluate(a, x):
    value = F(0)
    for coefficient in reversed(a):
        value = value * x + coefficient
    return value


def derivative(a):
    return [i * a[i] for i in range(1, len(a))]


def unit_log_interval(x, terms=12):
    """Enclose log(x) for 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    lower = 2 * sum(
        (t ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), F(0)
    )
    error = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return lower, lower + error


def log_interval(x):
    assert x > 0
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x >= 2:
        x /= 2
        exponent += 1
    lo, hi = unit_log_interval(x)
    lo2, hi2 = unit_log_interval(F(2))
    if exponent >= 0:
        return lo + exponent * lo2, hi + exponent * hi2
    return lo + exponent * hi2, hi + exponent * lo2


def main():
    nodes = [F(1, 8), F(9, 8), F(45, 16), F(19, 4), F(13, 2), F(61, 8)]
    moments = []
    walks = {0: 1}
    for length in range(23):
        if length % 2 == 0:
            moments.append(walks.get(0, 0))
        following = {}
        for height, count in walks.items():
            following[height + 1] = following.get(height + 1, 0) + count * (
                3 if height == 0 else 2
            )
            if height:
                following[height - 1] = following.get(height - 1, 0) + count
        walks = following
    assert moments == [
        1, 3, 15, 87, 543, 3543, 23823, 163719,
        1143999, 8099511, 57959535, 418441191,
    ]

    def integral(poly):
        assert len(poly) <= len(moments)
        return sum((c * moments[i] for i, c in enumerate(poly)), F(0))

    upper = F(0)
    h_sum = [F(0)]
    for i, node in enumerate(nodes):
        lagrange = [F(1)]
        for j, other in enumerate(nodes):
            if i != j:
                lagrange = scale(mul(lagrange, [-other, F(1)]), 1 / (node - other))
        slope = evaluate(derivative(lagrange), node)
        square = mul(lagrange, lagrange)
        h = mul([1 + 2 * slope * node, -2 * slope], square)
        k = mul([-node, F(1)], square)
        for j, other in enumerate(nodes):
            assert evaluate(h, other) == (i == j)
            assert evaluate(derivative(h), other) == 0
            assert evaluate(k, other) == 0
            assert evaluate(derivative(k), other) == (i == j)
        h_sum = add(h_sum, h)
        weight = integral(h) / 2
        lo, hi = log_interval(node)
        upper += weight * (hi if weight >= 0 else lo) + integral(k) / (2 * node)
    assert h_sum == [F(1)] + [F(0)] * 11
    assert upper < F(11, 50)
    assert F(11, 50) < log_interval(F(5, 4))[0]
    assert 2 * 5**18 < 12**12
    assert 2 * 41**12 < 75**12
    print("Exact certificate: integral(H) < 11/50 < log(5/4).")
    print("Exact certificate: both mixed-loop activity factors are below one.")


if __name__ == "__main__":
    main()
