"""Cross-check global counts using projective coordinates for small prime fields."""

from itertools import product, combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_tallini import det, directions, sample_array, scale


def projective_points(q):
    for first in range(4):
        for rest in product(range(q), repeat=3-first):
            yield (0,) * first + (1,) + rest


def normalize(x, q):
    t = next(c for c in x if c)
    return scale(pow(t, -1, q), x, q)


def line(p, r, q):
    result = {r}
    for t in range(q):
        result.add(normalize(tuple((a + t*b) % q for a, b in zip(p, r)), q))
    assert len(result) == q + 1
    return frozenset(result)


def check(q, chosen):
    def orthogonal(x, y):
        return (det(x[:2], y[:2]) + det(x[2:], y[2:])) % q == 0

    points = set(projective_points(q))
    chosen = {normalize(v, q) for v in chosen}
    outside = points - chosen
    assert chosen <= points and len(points) == (q+1)*(q*q+1)
    assert not any(orthogonal(x, y) for x, y in combinations(chosen, 2))
    lines = {}
    for x, y in combinations(chosen, 2):
        u = line(x, y, q)
        if u not in lines:
            polar = {p for p in outside if orthogonal(p, x) and orthogonal(p, y)}
            assert len(polar) == q + 1 and not u & polar
            lines[u] = (len(chosen & u), polar)
    b = q*q + 1 - len(chosen)
    deficit = {}
    weights = {}
    through = {}
    ordinary = {}
    for z in outside:
        m = sum(orthogonal(z, p) for p in chosen)
        deficit[z] = d = q + 1 - m
        weights[z] = h = sum(comb(k-1, 2) for k, w in lines.values() if z in w)
        through[z] = g = sum(k-2 for u, (k, w) in lines.items() if z in u)
        ordinary[z] = sum(k == 2 and z in w for k, w in lines.values())
        assert ordinary[z] >= comb(m, 2) - 3*h
        assert g >= 2*h - b - d*d + 2*d
    second = sum(d*d for d in deficit.values())
    assert sum(deficit.values()) == (q+1)**2 * b
    assert second == (q+1) * b * (2*q + b)
    assert sum(through.values()) <= sum(weights.values())
    assert sum(ordinary[z]*weights[z] for z in outside) <= q*q*second
    costs = []
    for u, (k, w) in lines.items():
        if k == 2:
            group = (u - chosen) | w
            surplus = sum(comb(deficit[z], 2) - weights[z] for z in group)
            assert surplus >= 0
            costs.append(surplus)
    assert costs
    print("q, n, longest line, ordinary secants, H, minimum surplus",
          q, len(chosen), max(k for k, w in lines.values()),
          len(costs), sum(weights.values()), min(costs))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    for q, holes in [(3, 0), (5, 3)]:
        arr = sample_array(q, holes)
        points = [v + (0, 0) for v in directions(q)[:3]]
        points.extend(x + scale(k, y, q) for (x, y), k in arr.items())
        check(q, points)
    for q in [5, 7]:
        check(q, [(1, -t, 0, t) for t in range(q)]
              + [(1, 1, 1, t) for t in range(q)] + [(0, 1, 0, 0)])
