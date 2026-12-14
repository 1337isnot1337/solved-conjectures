#!/usr/bin/env python3
"""Check the exponent arithmetic and finite local rules, not the asymptotic theorem."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def check_exponents():
    h, d, g, r, u, group, support = [
        Fraction(t, 1000) for t in (540, 220, 560, 435, 322, 680, 228)
    ]
    assert 1 + d - g < group
    assert 1 + d - g - r < support
    assert 1 + g + 11 * (d - g) < 0
    errors = (h - g, h + support + d - g - r, 1 + d - g - 2 * r, u + d - g - r)
    assert max(errors) == Fraction(-7, 1000)
    assert u + d > h
    layers = [
        tuple(Fraction(t, 1000) for t in row)
        for row in ((325, 330, 330), (220, 230, 540))
    ]
    (g2, _, a2), (g3, _, a3) = layers
    costs = [g + max(group / 2, r, d, g2)]
    assert max(u, h - d) < g2
    assert h - a2 < g3 and h <= a3  # Layer 3 uses factor two.
    for groups, prime, repeat in layers:
        assert prime * 7 > 1
        assert 1 + 600 * (groups - prime) < 0
        costs.append(groups + max(groups + repeat, prime * 2, prime + repeat))
    assert max(costs) < 1
    print("Vertex exponents in thousandths", [int(x * 1000) for x in costs])


def check_paths():
    cases = 0
    for b in range(1, 17):
        for targeted in range(1, 1 << b):
            killed = targeted | (targeted << 1)
            assert b + 1 - killed.bit_count() <= b - targeted.bit_count()
            cases += 1
    print("Nonempty path attacks", cases)


def check_lists():
    cases = 0
    for m in range(1, 10):
        for g in range(1, 6):
            for middle in combinations_with_replacement(range(1, m + 2), g):
                valid = [x for x in middle if x <= m]
                if len(set(valid)) != len(valid):
                    continue
                data = (0, *middle, m + 1)
                for x in range(1, m + 1):
                    gaps = [i for i in range(g + 1) if data[i] < x < data[i + 1]]
                    assert len(gaps) == int(x not in middle)
                    cases += 1
    print("List and queried point pairs", cases)


def check_variants():
    # At a path vertex the two coordinates belong to different units.
    cases = 0
    for k in range(1, 7):
        for left, right in product(range(1 << k), repeat=2):
            surviving = sum(
                1 for x, y in product(range(k), repeat=2)
                if not (left >> x & 1) and not (right >> y & 1)
            )
            assert surviving == (k - left.bit_count()) * (k - right.bit_count())
            cases += 1
    print("Adjacent marking patterns", cases)


def check_packing():
    # All legal packings of up to two records on four points, at the support level.
    cases = 0
    points = set(range(4))
    subsets = [set(s) for n in range(1, 5) for s in combinations(points, n)]
    records = [(s, t) for s, t in product(subsets, repeat=2) if len(s & t) == 1]
    for length in (1, 2):
        for chosen in product(records, repeat=length):
            if length == 2 and set.union(*chosen[0]) & set.union(*chosen[1]):
                continue
            a, b = zip(*chosen)
            assert set.union(*a) & set.union(*b) == set.union(*(s & t for s, t in chosen))
            cases += 1
    print("Packing patterns", cases)


def check_iteration():
    most_layers = 0
    for numerator in range(5501, 6000):
        a = Fraction(numerator, 10000)
        eta = (3 - 5 * a) / 100
        d = (1 - a) / 2 - 6 * eta
        g = a + 3 * eta
        r = 1 - g - eta
        u = a - d + eta
        assert 1 + g + 11 * (d - g) < 0
        assert a + d + 2 * eta + d - g - r == -9 * eta
        assert max(a - g, 1 + d - g - 2 * r, u + d - g - r) < 0
        assert u + d > a
        assert g + max(r, (1 + d - g + eta) / 2, u + eta, d) < 1
        assert g + u + eta == 1 - 39 * eta
        assert d - (2 * a - 1) == 44 * eta
        layers = 1
        while d <= a:
            s = a - d + 2 * eta
            assert a - d < s
            d += (d - (2 * a - 1)) / 2
            assert 2 * s + eta + d <= 1 - 17 * eta
            assert d > eta and s >= 2 * eta
            layers += 1
            assert layers < 100
        most_layers = max(most_layers, layers)
    print("Iteration grid", 499, "exponents, maximum number of layers", most_layers)


if __name__ == "__main__":
    check_exponents()
    check_iteration()
    check_paths()
    check_lists()
    check_variants()
    check_packing()
