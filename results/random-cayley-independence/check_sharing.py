"""Exact finite checks for the OR coupling and two polynomial identities."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def mass(x, n, p):
    k = x.bit_count()
    return p ** k * (1 - p) ** (n - k)


def centered(x, mask, p):
    return prod(((x >> i) & 1) - p for i in range(mask.bit_length()) if mask >> i & 1)


def check_coupling(p, theta):
    q = theta * p
    r = (p - q) / (1 - q)
    for x, y in product(range(2), repeat=2):
        joint = sum(mass(u, 1, r) * mass(v, 1, q) * mass(w, 1, q)
                    for u, v, w in product(range(2), repeat=3)
                    if u | v == x and u | w == y)
        assert joint == mass(x, 1, p) * ((1 - theta) * (x == y) + theta * mass(y, 1, p))
    if theta == 1:
        return 0
    n = 4
    space = range(1 << n)
    joint = [[F(0) for x in space] for u in space]
    for u, v in product(space, repeat=2):
        joint[u][u | v] += mass(u, n, r) * mass(v, n, q)
    for mask in space:
        k = mask.bit_count()
        g = [centered(x, mask, p) for x in space]
        h = [(p / r) ** k * centered(u, mask, r) for u in space]
        for x in space:
            assert sum(joint[u][x] * h[u] for u in space) == mass(x, n, p) * g[x]
        assert (1 - theta) ** k * sum(mass(u, n, r) * h[u] ** 2 for u in space) == (
            sum(mass(x, n, p) * g[x] ** 2 for x in space))
    return len(space) ** 2


def check_projection(n, degree, p):
    space = range(1 << n)
    h = [sum(mass(0, n, p) * centered(0, mask, p) * centered(x, mask, p)
             / (p * (1 - p)) ** mask.bit_count()
             for mask in space if mask.bit_count() <= degree)
         for x in space]
    assert h[0] == sum(comb(n, j) * p ** j * (1 - p) ** (n - j)
                       for j in range(degree + 1))
    assert sum(mass(x, n, p) * h[x] ** 2 for x in space) == mass(0, n, p) * h[0]


if __name__ == "__main__":
    probabilities = (F(1, 7), F(1, 3), F(1, 2), F(4, 5))
    trials = [check_coupling(p, t) for p in probabilities for t in (*probabilities, F(1))]
    print("Joint laws, mask and input checks:", len(trials), sum(trials))
    count = 0
    for n in (3, 5):
        for p, degree in product(probabilities, range(n + 1)):
            check_projection(n, degree, p)
            count += 1
    print("Projection checks:", count)
