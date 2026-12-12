"""Exact local checks for the primitivity proof. No 99-vertex witness required."""

from collections import Counter
from itertools import combinations, product


def hamming(n):
    points = list(product(range(3), repeat=n))

    def distance(x, y):
        return sum(a != b for a, b in zip(x, y))

    neighbours = {x: {y for y in points if distance(x, y) == 1} for x in points}
    for x, y in combinations(points, 2):
        d = distance(x, y)
        assert len(neighbours[x] & neighbours[y]) == {1: 1, 2: 2, 3: 0}[d]
    return points, neighbours, distance


def grid():
    points, nbr, _ = hamming(2)
    zero = (0, 0)

    def add(x, d):
        return tuple((a + b) % 3 for a, b in zip(x, d))

    arcs = {(x, y) for x in points for y in nbr[x]}
    edges = set()
    for x, y in arcs:
        (z,) = nbr[x] & nbr[y]
        for u in nbr[x]:
            if u == y:
                v = z
            elif u == z:
                v = x
            else:
                (v,) = (nbr[u] & nbr[y]) - {x}
            edges.add(((x, u), (y, v)))
    assert len(edges) == 144
    assert all(((b, a), (d, c)) in edges for (a, b), (c, d) in edges)
    a = (1, 0)
    for b in nbr[zero] - {a}:
        c, d = nbr[zero] - {a, b}
        match = {a: b, b: a, c: d, d: c}
        lift = {(x, add(x, u)): (x, add(x, match[u])) for x in points for u in match}
        assert all((lift[v], lift[w]) in edges for v, w in edges)
        for arc in arcs:
            v = arc
            for _ in range(3):
                v = lift[v][::-1]
            if b == (2, 0):
                assert v == arc
            else:
                assert v[0] != arc[0]
                assert all(x != y for x, y in zip(arc[0], v[0]))
    print(len(arcs), "grid arcs, 3 invariant matchings")


def cube():
    points, nbr, distance = hamming(3)
    cross = sum(14 - len(nbr[x]) for x in points)
    assert cross == (99 - len(points)) * 3 == 216
    pairs = 0
    for x, y in combinations(points, 2):
        if distance(x, y) == 3:
            pairs += 1
            assert any(distance(y, z) == 2 for z in nbr[x])
            assert sum(distance(x, z) == distance(y, z) == 3 for z in points) == 1
    print(cross, "exterior incidences,", pairs, "distance-three pairs")


def projective():
    # Normalized action fixing zero and infinity.
    orders = Counter()
    for unit in range(2, 13):
        n = next(i for i in range(1, 13) if pow(unit, i, 13) == 1)
        assert all(all(x * pow(unit, i, 13) % 13 != x for i in range(1, n))
                   for x in range(1, 13))
        orders[n] += 1
    assert orders == {2: 1, 3: 2, 4: 2, 6: 2, 12: 4}
    print("nontrivial multiplier orders", sorted(orders.items()))


if __name__ == "__main__":
    assert __debug__
    grid()
    cube()
    projective()
