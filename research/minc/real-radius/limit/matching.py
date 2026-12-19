"""Exact small checks for the matching reduction and the radial obstruction."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, perm, prod


def subsets(vertices):
    return (s for n in range(len(vertices) + 1) for s in combinations(vertices, n))


def matchings(a, left, right):
    for rows in subsets(left):
        for cols in permutations(right, len(rows)):
            yield (prod(a[i][j] for i, j in zip(rows, cols)),
                   left.difference(rows), right.difference(cols))


def sums(a):
    return list(map(sum, a)), list(map(sum, zip(*a))), sum(map(sum, a))


def z(a, rows=(), cols=()):
    u, v, _ = sums(a)
    left = set(range(len(u))).difference(rows)
    right = set(range(len(v))).difference(cols)
    return sum(w * prod(1 - u[i] for i in s) * prod(1 - v[j] for j in t)
               for w, s, t in matchings(a, left, right))


def scale(a, t):
    return [[t * x for x in row] for row in a]


def pad(a, m):
    u, v, h = sums(a)
    return ([row + [-x / m] * m for row, x in zip(a, u)] +
            [[-y / m for y in v] + [h / m**2] * m for _ in range(m)])


def rook(a):
    return sum(w for w, _, _ in matchings(a, set(range(len(a))),
                                         set(range(len(a[0])))))


def expansion(a, m):
    u, v, h = sums(a)
    coeff = [Q(0)] * (min(len(u), len(v)) + m + 1)
    for w, rows, cols in matchings(a, set(range(len(u))), set(range(len(v)))):
        for s, t in product(subsets(rows), subsets(cols)):
            c = w * prod(-u[i] for i in s) * prod(-v[j] for j in t)
            d = len(u) - len(rows) + len(s) + len(t)
            for k in range(m - max(len(s), len(t)) + 1):
                p, q = k + len(s), k + len(t)
                coeff[d + k] += c * h**k * Q(perm(m, p) * perm(m, q),
                                              factorial(k) * m**(p + q))
    return coeff


def check_vertex(a):
    total = z(a)
    assert total > 0
    u, v, _ = sums(a)
    for i in range(len(u)):
        zi = z(a, [i])
        assert total >= zi > 0
        edge_sum, rhs, lower = 0, total - zi, Q(1)
        for j in range(len(v)):
            c = -a[i][j]
            zj, zij = z(a, [], [j]), z(a, [i], [j])
            assert zi >= (1 + c) * zij > 0
            lower += c**2 / (1 + c)
            # Vary just this c. The unnormalized polynomial is quadratic.
            b = [row[:] for row in a]
            b[i][j] -= 1
            zp = z(b)
            b[i][j] += 2
            assert (zp - z(b)) / 2 == zi + zj - zij
            edge_sum += c * (-total + zi + zj - zij)
            rhs -= c * (total - zj)
        assert edge_sum == rhs and total >= zi * lower


def main():
    count = 0
    for entries in product([Q(0), -Q(1, 3), -Q(1, 2)], repeat=4):
        a = [list(entries[:2]), list(entries[2:])]
        check_vertex(a)
        check_vertex(list(map(list, zip(*a))))
        count += 1
    print("Deletion and derivative checks on both sides:", count)

    b = [[-Q(2, 5), Q(1, 2)], [Q(1, 2), Q(11, 20)]]
    count = 0
    for a in (b, [b[0]], [[Q(1, 3)], [-Q(3, 4)]]):
        for m in (1, 2, 3):
            terms = expansion(a, m)
            for t in range(len(terms)):
                assert rook(scale(pad(a, m), t)) == sum(x * t**i for i, x in enumerate(terms))
                count += 1
    print("Direct checks of the padding formula:", count)

    c = [1, -Q(23, 20), Q(457, 400), -Q(143, 250), Q(441, 40000)]
    for t in range(5):
        assert sum(x * t**i for i, x in enumerate(c)) == z(scale(b, t))
    assert sum((i + sums(b)[2]) * x for i, x in enumerate(c)) == -Q(32517, 800000)
    a = pad(b, 80)
    assert not any(sums(a)[0] + sums(a)[1])
    assert sum(x**2 for row in a for x in row) < 1
    coeff = expansion(b, 80)
    derivative = sum(i * x for i, x in enumerate(coeff))
    assert -Q(26, 1000) < derivative < -Q(25, 1000)
    assert sum(coeff) > 1
    print("Negative radial derivatives verified for the core and centered order 82.")


if __name__ == "__main__":
    main()
