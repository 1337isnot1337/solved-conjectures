"""Finite local checks for the parallel-edge argument. No search for a graph."""
from itertools import combinations, product
from math import comb


def cells():
    points = list(product(range(2), repeat=2))
    edges = list(combinations(points, 2))
    for chosen in product(range(2), repeat=2):
        allowed = []
        for mask in product(range(2), repeat=6):
            selected = [e for e, flag in zip(edges, mask) if flag]
            if all(
                sum(v in e and e[0][i] != e[1][i] for e in selected) == chosen[i]
                for i in range(2) for v in points
            ):
                allowed.append(sorted(sum(a != b for a, b in zip(v, w))
                                      for v, w in selected))
        expected = {0: [[]], 1: [[1, 1]], 2: [[1, 1, 1, 1], [2, 2]]}
        assert sorted(allowed) == expected[sum(chosen)]
    print("All 256 cell and selection patterns checked.")


def isolated():
    possibilities = []
    for k in range(1, 8):
        s = 7 - k
        z = 1 + 2*s*s
        for t in range(comb(k, 2) + 1):
            pairs = k + 2*k*s + 2*(comb(k, 2) - t)
            if pairs == k*z:
                possibilities.append((k, t, pairs + 4*t))
    assert possibilities == [(5, 0, 45), (6, 15, 78), (7, 21, 91)]
    print("Selected axes, four-side cells, edge count:", possibilities)
    star = [set((1, i)) for i in range(2, 8)]
    overlap = [pair for pair in star if pair.isdisjoint({2, 3, 4})]
    assert all(sum(signs) != 0 for signs in product((-1, 1), repeat=len(overlap)))


def paths():
    counts = [(r, b) for r in range(1, 34) for b in range(r)
              if 2*(r - 1) == b*b and (99 - r) % 7 == 0]
    assert counts == [(1, 0)]
    print("Path count and center degree before the cycle test:", counts)


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def commutators():
    # Three named colors and a fourth for edges outside the chosen pair.
    edges = [(0, 1), (1, 2), (2, 0)]
    for labels in product(range(4), repeat=3):
        a, b = [[[0]*3 for _ in range(3)] for _ in range(2)]
        for z, matrix in enumerate((a, b)):
            for (u, v), color in zip(edges, labels):
                if z == color:
                    matrix[u][u] += 1
                    matrix[v][v] += 1
                    matrix[u][v] -= 1
                    matrix[v][u] -= 1
        ab, ba = multiply(a, b), multiply(b, a)
        values = [ab[u][v] - ba[u][v] for u, v in edges]
        expected = len(set(labels)) == 3 and {0, 1}.issubset(labels)
        assert len(set(values)) == 1 and abs(values[0]) == int(expected)
    print("All 64 colored triangle commutators checked.")


if __name__ == "__main__":
    cells()
    isolated()
    paths()
    commutators()
