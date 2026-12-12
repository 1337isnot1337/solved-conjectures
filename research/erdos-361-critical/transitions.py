"""Small supports, endpoint calculations and the last polytope in TRANSITIONS.md."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement


def small():
    r, x = F(12, 67), F(220, 67)
    exceptions = set()
    for orders, minimum in [((8, 9), 3), ((11, 13), 4), ((16, 17), 5), ((18, 19), 6)]:
        for d in orders:
            for m in range(2, minimum + 1):
                bound = (m + 1) * F(1, 2) - d * r
                if 3 + 2 * bound > x:
                    exceptions.add((m, d))
                    if d in (9, 13, 18):
                        assert bound < F(1, 2)
                        assert 6 * (m - d * r) / m + (2 - F(6, m)) * bound < x
    assert exceptions == {(3, 8), (3, 9), (4, 11), (4, 13), (6, 18)}
    assert (3 - 8 * r) - F(1, 2) < F("1.068")
    assert 4 - 11 * r < F("2.03")
    assert F("1.5") * F("2.03") + F(".5") * F(".47") < x
    count = 0
    for letters in combinations(range(1, 11), 3):
        def words(j):
            return {sum(w) % 11 for w in combinations_with_replacement(letters, j)}

        required = (words(2) | words(3)) - {0, *letters}
        assert required <= words(3) | words(4)
        count += len(required)
    print("Order eleven, support and target pairs checked", count)


def endpoints():
    for d in range(8, 100):
        if 420 % d:
            assert 4 * (5 * d // 18) + 2 > d
            assert 5 * (3 * d // 10) + 2 > d
    for X, C, lower in [(F(56, 3), F(307, 55), F(5, 3)), (F(55, 3), F(67, 12), F(8, 5))]:
        assert X / 4 - 4 <= 1 and C - X / 4 <= 1
        assert 4 * C - 3 * lower <= X
        assert 5 * C - 6 * lower <= X
        for a in lower, X / 10:
            assert 1 - a / 3 >= 2 * (C - 2 * a) / 11
        if 5 * C - 5 * X / 10 < X:
            for a in C - X / 5, X / 10:
                assert 4 * C - 2 * a <= X
                assert 1 - a / 4 >= 5 * (C - 2 * a) / 18
        for a in F(2), X / 7:
            assert max(4 * C - 2 * a, 5 * C - 5 * a) <= X
            assert (3 - a) / 2 >= F("0.3") * (C - 2 * a)
        upper = (8 * X / 7 - 9) / 5
        assert (X + 7) / 11 >= 2 * X / 7 - 3
        for a in F(11, 5), F(9, 4), upper:
            D = (X - 4 * a) / 3
            assert D < C - a < 4
            assert D - a < 3 * (3 - a) / 2
            assert max(6 * a + 4 * D - 9, 6 * a + 2 * D - 3, 7 * a + 2 * D - 6) < X
            if a <= F(9, 4):
                assert 8 * a + 2 * D - 6 < X
            if a >= F(9, 4):
                assert 5 * a + 2 * D - 6 < X - C and 15 > X - 4
                assert D - a + C - X / 4 < 2
        K = (2 * X - 18) / 11
        for a in K, X / 10:
            D = (X - 4 * a) / 3
            assert C - a < 4 and D - a - 2 <= min(4 - D, 1 - a / 2)
            assert max(X / 10 - a, D / 2 - X / 10) <= 1 - a / 2
        for a in lower, K:
            v = 1 - a / 2
            assert C - 3 * a < 4 * v
            assert max(6 * a + 2 * C - 4, 6 * a + 2 * C - 6,
                       4 * C - 6 + a, 6 * C - 12 - 2 * a, 5 * a + 2 * C - 2) < X
            assert min(10 * a + 12 * v, 9 * a + 27 * v, 11 * a + 11 * v) >= X
        print("Endpoint checks passed for target", X)


def solve(rows):
    """Return the intersection of three independent planes."""
    a = [list(map(F, row)) for row in rows]
    for i in range(3):
        j = next((j for j in range(i, 3) if a[j][i]), None)
        if j is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(3):
            if j != i:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(row[3] for row in a)


def polytope():
    X, C = F(56, 3), F(307, 55)
    planes = [(-1, -2, 0, -2), (0, 1, -1, 0), (10, 2, 8, X), (-11, 2, -2, -X)]
    vertices = set()
    for rows in combinations(planes, 3):
        pt = solve(rows)
        if pt and all(sum(u * v for u, v in zip(pt, row)) <= row[3] for row in planes):
            vertices.add(pt)
    assert len(vertices) == 4
    for a, v, length in vertices:
        margin = 2 * (length - v)

        def interval(j, k):
            return ((X - j * (a + length) + margin) / k, (X - j * a - margin) / k)

        first = [interval(9, 1), interval(7, 2), interval(5, 3)]
        second = [interval(4, 3), interval(8, 1), interval(5, 2), interval(2, 3)]
        for chain in first, second:
            assert all(lo < hi for lo, hi in chain)
            for (l1, h1), (l2, h2) in zip(chain, chain[1:]):
                assert l2 < h1 and l1 < h2
        assert first[0][0] < C - 2 * a
        A1, A2, A3 = first[-1][1], second[0][0], second[-1][1]
        assert A1 >= F(33, 10) and A2 <= F(34, 9) and A3 >= F(76, 15)
        assert A2 - A1 <= F(2, 5) and C - A3 <= F(17, 33)
        assert v <= F(34, 195) and length - v <= F(1, 39)
        assert a + v >= F(24, 13)
    assert C + 3 * X / 10 - 6 * X / 11 == 1
    print("Last polytope, vertices checked", len(vertices))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small()
    endpoints()
    polytope()
