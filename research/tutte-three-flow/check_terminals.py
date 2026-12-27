"""Finite six-terminal and matching-lift checks, Python 3.10 or later."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from check_six import boundaries


def test_weights(labels, radii, width):
    near = []
    for i, (p, r) in enumerate(zip(labels, radii)):
        for q, s in list(zip(labels, radii))[i+1:]:
            assert (p ^ q).bit_count() >= r+s
        near.extend((p, j) for j in range(1, r+1))
    sets = [sum(1 << i for i, (p, j) in enumerate(near)
                if (x ^ p).bit_count() < j) for x in range(1 << width)]
    for x, y in combinations(range(1 << width), 2):
        assert (sets[x] ^ sets[y]).bit_count() <= (x ^ y).bit_count()
    return [s.bit_count() for s in sets]


def tests():
    test_weights([14, 9, 5, 3, 0], [2, 1, 1, 1, 1], 4)
    labels = [25, 7, 1, 20, 10, 0]
    u = test_weights(labels, [2, 2, 0, 1, 1, 1], 5)
    v = test_weights(labels, [1, 1, 1, 2, 2, 0], 5)
    assert all(a != b or a == b == 0 for a, b in zip(u, v))
    demand = boundaries(6, product(range(3), range(3, 6)))
    for b in product(range(3), repeat=3):
        assert b + tuple((-z) % 3 for z in b) in demand
    print("all label pairs and 27 opposite demand lists checked")


def terminal_graphs(extra):
    """All terminals have degree two. Free edge multiplicity is capped at four."""
    n = 6 + extra
    rem = [2] * 6
    edges = []

    def add(i):
        if i == 6:
            yield tuple(edges)
            if extra == 2:
                for j in range(1, 5):
                    yield tuple(edges) + ((6, 7),) * j
            return
        for js in combinations_with_replacement(range(i+1, n), rem[i]):
            if any(j < 6 and rem[j] < js.count(j) for j in js):
                continue
            for j in js:
                edges.append((i, j))
                if j < 6:
                    rem[j] -= 1
            yield from add(i + 1)
            for j in js:
                edges.pop()
                if j < 6:
                    rem[j] += 1

    yield from add(0)


def count(extra):
    n = 6 + extra
    # Coordinate i of a cut mask means vertex i lies in the chosen shore.
    crossing = {(i, j): [((s >> i) ^ (s >> j)) & 1 for s in range(1 << n)]
                for i, j in combinations(range(n), 2)}
    options = range(0, 1 << n, 64)
    counts = Counter()
    for graph in terminal_graphs(extra):
        rows = [crossing[e] for e in graph]

        def cut(s):
            return sum(row[s] for row in rows)

        def h(terminals):
            return min(cut(terminals | more) for more in options)

        if any(cut(x) < 4 for x in options if x):
            continue
        if any(h(1 << i) < 2 for i in range(6)):
            continue
        if h(7) >= 3:
            counts["triple"] += 1
            continue
        good = {(a, b) for a in range(3) for b in range(3, 6)
                if h((1 << a) | (1 << b)) >= 4}
        matchings = sum(all((i, p[i]) in good for i in range(3))
                        for p in permutations(range(3, 6)))
        assert matchings >= 1, graph
        counts[matchings] += 1
    print("extra", extra, "graphs", counts.total(), "cases", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    tests()
    for extra in range(3):
        count(extra)
