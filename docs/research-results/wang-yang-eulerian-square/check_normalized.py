"""Exact checks for normalized.md. No external dependencies."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial


def determinant(a):
    if not a:
        return Q(1)
    return sum(
        (-1)**j * x * determinant([r[:j] + r[j+1:] for r in a[1:]])
        for j, x in enumerate(a[0])
    )


def minor(a, rows, cols):
    if -1 in rows or -1 in cols:
        return Q(0)
    return determinant([[a[i][j] for j in cols] for i in rows])


def blocks(n):
    for r in range(1, n + 1):
        choices = list(combinations(range(n), r))
        for rows in choices:
            for cols in choices:
                yield rows, cols


def lowered(xs, k):
    return tuple(x - (x == k) for x in xs)


def counts(alpha, beta, n):
    f = [[0] * n for _ in range(n)]
    f[0][0] = 1
    for i in range(n):
        for j in range(n):
            if i:
                f[i][j] += (j + beta) * f[i-1][j]
            if j:
                f[i][j] += (i + alpha) * f[i][j-1]
    return f


def check_block(alpha, beta, n=6):
    f = counts(alpha, beta, n)
    a = [[Q(f[i][j], factorial(i+j+alpha+beta))
          for j in range(n)] for i in range(n)]
    u = [Q(1, i+alpha) for i in range(n)]
    v = [Q(1, j+beta) for j in range(n)]
    c = (u[0] + v[0]) * a[0][0]
    total = 0
    for rows, cols in blocks(n):
        d = minor(a, rows, cols)
        assert d > 0
        lhs = d * (sum(u[i] for i in rows) + sum(v[j] for j in cols))
        rhs = sum(u[i] * minor(a, lowered(rows, i), cols) for i in rows)
        rhs += sum(v[j] * minor(a, rows, lowered(cols, j)) for j in cols)
        if rows[0] == cols[0] == 0:
            rhs += c * minor(a, rows[1:], cols[1:])
        assert lhs == rhs
        total += 1
    return total


def main():
    f = counts(1, 1, 8)
    for n in range(1, 9):
        direct = [0] * n
        for p in permutations(range(n)):
            direct[sum(a > b for a, b in zip(p, p[1:]))] += 1
        assert direct == [f[n-1-j][j] for j in range(n)]

    m = [[11, 10, 1], [10, 10, 10], [999, 1000, 1100]]
    assert all(minor(m, i, j) > 0 for i, j in blocks(3))
    assert determinant(m) == 910
    assert determinant([[x * factorial(i+j+2) for j, x in enumerate(row)]
                        for i, row in enumerate(m)]) == -76469760
    total = sum(check_block(*p) for p in [(1, 1), (2, 3), (4, 1)])
    print(f"Permutations through length 8, {total} normalized minors,"
          " cofactor recursion and factorial obstruction passed")


if __name__ == "__main__":
    main()
