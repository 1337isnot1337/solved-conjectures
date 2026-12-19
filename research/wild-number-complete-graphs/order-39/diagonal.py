"""Diagonal terms of the degree-one energy at nine points."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial

from angles import weight

TRIPLES = ((2, 4, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3))
PAIRS = tuple(combinations(range(1, 40), 2))
ALL = tuple(combinations(range(1, 40), 3))


def signature(*marks):
    blocks = [{0}, *map(set, marks)]
    groups = []
    while blocks:
        block = blocks.pop()
        again = True
        while again:
            again = False
            for other in blocks:
                if any((v ^ 1) in other for v in block):
                    block.update(other)
                    blocks.remove(other)
                    again = True
                    break
        groups.append(sum((v ^ 1) not in block for v in block))
    return 39 - 3 * len(marks), tuple(sorted(groups))


@cache
def kernel(pattern):
    n, groups = pattern
    free = (n - sum(groups)) // 2
    assert 2 * free + sum(groups) == n
    count = Counter({(0, 0, 0, 0): 1})
    for length in (*groups, *([2] * free)):
        new = Counter()
        for cells, multiplicity in count.items():
            for i in range(4):
                new[cells[:i] + (cells[i] + length,) + cells[i + 1 :]] += multiplicity
        count = new
    num = sum(weight(9, n, cells) * v for cells, v in count.items())
    return F(num, factorial(n) * 3 * 6 * 84)


def role(T, xy):
    def kind(a):
        return 2 * (a in T) + ((a ^ 1) in T) + 4 * (a == 1)

    x, y = xy
    return min(kind(x), kind(y)), max(kind(x), kind(y)), int((x ^ 1) == y)


def data(T):
    return {D: (F(0) if set(T).intersection(D) else kernel(signature(T, D))) for D in ALL}


def diagonal(prices):
    scale = 10**14
    u = []
    for T, vector in zip(TRIPLES, prices, strict=True):
        names = sorted({role(T, e) for e in PAIRS})
        q = dict(zip(names, vector, strict=True))
        price = {e: F(q[role(T, e)], scale) for e in PAIRS}
        for d, k in data(T).items():
            assert sum(price[e] for e in combinations(d, 2)) >= k
        u.append(3 * sum(price.values()))
    base = 39 * kernel(signature())
    ans = []
    for g in (1, 2, 3):
        types = (33 + g, 3 - g, 3 - g, g)
        cost = sum(
            v * (-kernel(signature(T)) + F(9, 2 * 7140 * g) * upper)
            for v, T, upper in zip(types, TRIPLES, u, strict=True)
        )
        ans.append(g * base + F(7410, 9139) * cost)
    a, b, c = ans
    return a, -3 * a + 3 * b - c, a - 2 * b + c
