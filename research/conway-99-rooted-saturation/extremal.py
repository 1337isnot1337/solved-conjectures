"""Finite arithmetic in the order and degree classification."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def check_orders():
    # The diagonal test gives n-1 <= k^2 / (k-12) <= 75 for k in 15..24.
    assert max(Q(k*k, k-12) for k in range(15, 25)) == 75
    assert 2 * Q(198, 84) - 2 < 3
    assert 14*14 // 2 + 1 == 99
    assert (4*169-13) % 7 != 0
    assert [n for n in range(86, 92) if n % (2*n-170) == 0] == [86, 90]
    assert isqrt(41)**2 != 41 and 13 - 42//2 < 0
    assert [q for q in range(14) if abs(3*q-3) <= 4] == [0, 1, 2]
    assert [q for q in range(14) if abs(6*q-9) <= 8] == [1, 2]
    assert 2*Q(170, 84) - 1 < 4
    assert (3 - 4) + 9*Q(1, 42) < 0
    assert [n for n in range(85, 109) if n*(434-2*n) <= 22500] == [85]
    assert Q(22500, 85) - (434-170) == Q(12, 17)
    alpha = Q(26*(4*26-49), 4*85)
    assert [m for m in range(25) if abs(alpha - m) <= Q(12, 17)] == [4]
    assert [m for m in range(25) if abs(alpha + Q(33, 4) - m) <= Q(12, 17)] == [12, 13]
    assert 24*23 - 60*4 == 24*13
    assert isqrt(161)**2 != 161
    print("degree, order, and spectral inequalities passed")


def quotient():
    # Recover every graph on nine points after fixing one neighborhood and
    # listing the four forced transversal pairs in lexicographic order.
    pairs = [(a, b) for a in [1, 2] for b in [3, 4]]
    edges = {(0, v) for v in range(1, 5)} | {(1, 2), (3, 4)}
    edges.update((v, i) for i, p in enumerate(pairs, 5) for v in p)
    solutions = []
    for extra in combinations(combinations(range(5, 9), 2), 4):
        E = edges | set(extra)
        n = [{j for j in range(9) if tuple(sorted((i, j))) in E} for i in range(9)]
        if not all(len(row) == 4 for row in n):
            continue
        if not all(len(n[i] & n[j]) == 2 - (j in n[i]) for i, j in combinations(range(9), 2)):
            continue
        solutions.append(E)
        rows = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)] + [(a, b-2) for a, b in pairs]
        for i, j in combinations(range(9), 2):
            assert ((i, j) in E) == any(x == y for x, y in zip(rows[i], rows[j]))
        R = [[int(j in n[i]) for j in range(9)] for i in range(9)]
        U = [[2-R[i][j]-int(i == j) for j in range(9)] for i in range(9)]
        for i in range(9):
            assert sum(U[i]) == 13
            for j in range(9):
                assert U[i][j]+sum(a*b for a, b in zip(U[i], U[j])) == 20+2*(i == j)
        for i, j in combinations(range(9), 2):
            cap = sum(min(U[i][h], U[j][h]) for h in range(9) if h not in {i, j})
            assert cap == 8+R[i][j]
            assert 20+R[i][j]-cap == 12
        # Four independent zero-sum rectangles in the grid quotient.
        rect = [[(int(x == a)-int(x == 2))*(int(y == b)-int(y == 2))
                 for x, y in rows] for a in range(2) for b in range(2)]
        assert len(set(zip(*rect))) == 9
        assert all(sum(a*b for a, b in zip(U[i], v)) == v[i]
                   for i in range(9) for v in rect)
    assert len(solutions) == 1
    print("nine-point quotient, matching capacities and kernel coordinates verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_orders()
    quotient()
