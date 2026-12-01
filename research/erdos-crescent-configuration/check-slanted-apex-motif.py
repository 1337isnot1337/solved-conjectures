"""Verify the eight-point incidence motif from slanted-apex-return.md."""

from itertools import combinations, permutations
from math import prod

POINTS = [
    (0, -200), (0, 200), (9990, 0), (10010, 0),
    (10000, 3), (10000, 401), (-13, 202), (13, 202),
]


def orientation(a, b, c):
    (x, y), (u, v), (s, t) = a, b, c
    return (u - x) * (t - y) - (v - y) * (s - x)


def determinant(rows):
    total = 0
    for p in permutations(range(4)):
        parity = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        total += (-1) ** parity * prod(row[i] for row, i in zip(rows, p))
    return total


def squared_distance(i, j):
    return sum((a - b) ** 2 for a, b in zip(POINTS[i], POINTS[j]))


def main():
    assert all(orientation(*triple) for triple in combinations(POINTS, 3))
    for quad in combinations(POINTS, 4):
        assert determinant([(x*x + y*y, x, y, 1) for x, y in quad])
    for a, b, c, d in [(0, 1, 2, 3), (2, 3, 4, 5), (4, 5, 6, 7), (6, 7, 0, 1)]:
        assert squared_distance(a, c) == squared_distance(b, c)
        assert squared_distance(a, d) == squared_distance(b, d)
    print("56 line, 70 circle, and 8 distance identities verified")


if __name__ == "__main__":
    main()
