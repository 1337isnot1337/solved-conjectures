"""Exact controls for three-round switching. No external packages."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def probabilities():
    # Rank the maximum in the 32-edge union. Outside the intersection
    # the two winning bits are independent.
    same = Fraction(2, 32) * Fraction(1, 2)
    h = (1 - same) / 2
    p = Fraction(0)
    for _ in range(3):
        p = 1 - h * (1 + p * p) - same * p
    assert p == Fraction(1923997152033, 4398046511104) < Fraction(7, 16)
    assert Fraction(7, 16) + Fraction(5, 64) * Fraction(4, 45) == Fraction(4, 9)
    # Enumerate seven independent incoming sets as bit masks.
    weights = (31, 1, 1, 31)
    hits = 0
    for masks in product(range(4), repeat=7):
        selected = [bool(mask) for mask in masks]
        weight = 1
        for mask in masks:
            weight *= weights[mask]
        for i in (2, 1, 0):
            selected[i] = any(masks[i] & (1 << k) and not selected[2*i+1+k]
                              for k in (0, 1))
        hits += weight * selected[0]
    assert Fraction(hits, 64**7) == p
    print("three-round probability", p)


def check_layers(width, length, step):
    # Generate integers directly, then recover every pair-sum collision.
    row = [1 << (length + i * (length + 2)) for i in range(width)]
    points = row.copy()
    triples = set()
    for j in range(1, length + 1):
        new = []
        for i, a in enumerate(row):
            b = row[(i + pow(step, length - j, width)) % width]
            assert (a + b) % 2 == 0
            mid = (a + b) // 2
            triples.add(tuple(sorted((a, mid, b))))
            new.append(mid)
        points.extend(new)
        row = new
    assert len(points) == len(set(points))
    sums, found = {}, set()
    for a, b in combinations_with_replacement(points, 2):
        pair = (a, b)
        old = sums.setdefault(a + b, pair)
        if old != pair:
            collision = tuple(sorted(set(old + pair)))
            assert len(collision) == 3
            found.add(collision)
    assert len(triples) == width * length and found == triples
    assert all(len(set(a).intersection(b)) <= 1 for a, b in combinations(found, 2))
    print("integer model", len(points), "points,", len(found), "progressions")


if __name__ == "__main__":
    probabilities()
    check_layers(7, 6, 2)
    check_layers(15, 4, 4)
    check_layers(31, 5, 40)
    for group in ((0, -40), (0, -40, -1600, -1640)):
        windows = [{(i + j) % 4001 for j in range(-16, 16)} for i in group]
        assert len(set.union(*windows)) == 32 * len(windows)
    print("width 4001 windows disjoint")
