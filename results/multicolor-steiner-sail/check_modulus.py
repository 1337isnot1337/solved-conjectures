"""Finite checks for large-modulus.md using integer arithmetic and Python 3."""

from collections import defaultdict
from itertools import combinations, product


def band(r, p):
    """Return the interval, or -1 for a score in the gap around zero."""
    assert 0 <= r < p and p & (p - 1) == 0
    if 25 * min(r, p - r) < 3 * p:
        return -1
    # Denominator nine cannot occur among our dyadic fractions.
    for index, cut in enumerate((2, 4, 5, 7)):
        if 9 * r < cut * p:
            return index
        assert 9 * r != cut * p
    return 4


def hue(r, p):
    j = band(r, p)
    return -1 if j < 0 else (0, 1, 0, 2, 0)[j]


def check_arc(p):
    colors = [hue(x, p) for x in range(p)]
    for r, s in product(range(p), repeat=2):
        if colors[r] >= 0 and colors[r] == colors[s]:
            assert colors[(r + s) % p] != colors[r]
        i, j = band(2 * r % p, p), band(2 * s % p, p)
        if i == j and i >= 0 and 2 * r // p == 2 * s // p:
            assert band((r + s) % p, p) == i


def check_interpolation(d):
    p = 4 * d
    trials = 0
    for dist in range(d + 1):
        if not 12 * d <= 25 * dist <= 13 * d:
            continue
        for a, b in product(range(p), repeat=2):
            scores = [(2 * (a + b * t + dist * t**2)) % p for t in range(3)]
            assert any(band(r, p) >= 0 for r in scores)
            trials += 1
    return trials


def check_graph():
    d = 4
    p = 4 * d
    labels = [tuple(mask >> i & 1 for i in range(d)) for mask in (0, 3, 5, 6)]
    assert {sum(x != y for x, y in zip(a, b)) for a, b in combinations(labels, 2)} == {2}
    vertices = [(j, (x, y, 0, 0)) for j in range(4) for x in range(p) for y in range(4)]
    palette = {}
    buckets = defaultdict(list)
    for u, v in combinations(range(len(vertices)), 2):
        i, a = vertices[u]
        j, b = vertices[v]
        if i == j:
            continue
        for t in range(3):
            x = [(r + t * s) % p for r, s in zip(a, labels[i])]
            y = [(r + t * s) % p for r, s in zip(b, labels[j])]
            q = sum((r - s) ** 2 for r, s in zip(x, y)) % p
            bit, score = divmod(2 * q, p)
            if band(score, p) >= 0:
                palette[u, v] = palette[v, u] = t, hue(score, p)
                total = tuple((r + s) % p for r, s in zip(x, y))
                buckets[t, band(score, p), bit, (i + j) % 4, total].append((u, v))
                break
        else:
            raise AssertionError("uncovered pair")
    assert len(palette) // 2 == 6 * 64**2
    comparisons = 0
    for edges in buckets.values():
        endpoints = {x for edge in edges for x in edge}
        assert len(endpoints) == 2 * len(edges)
        for x, y in edges:
            for z in endpoints - {x, y}:
                assert not (palette.get((x, z)) == palette[x, y] == palette.get((y, z)))
                comparisons += 1
    assert comparisons
    return len(vertices), len(palette) // 2, len(buckets), max(map(len, buckets.values())), comparisons


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for k in range(2, 10):
        check_arc(2**k)
    print("arc and average checks through modulus", 2**k)
    print("interpolations", sum(check_interpolation(2**k) for k in range(1, 7)))
    print("points, pairs, matchings, largest, third points", check_graph())
