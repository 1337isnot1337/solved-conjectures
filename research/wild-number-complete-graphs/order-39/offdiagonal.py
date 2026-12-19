"""Pair prices certify an affine bound for every off-diagonal cycle type."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import lcm

from angles import SCALE

ROOT = F(65, 10000)
DELTA = F(1415, 100000)
RHO = -F(9, 10000)
UNIT = lcm(37 * 4760 * 6, 741)
CHARGE = [int(SCALE * x) * (UNIT // 741) for x in (0, 0, DELTA + RHO, 2 * DELTA + 3 * RHO)]


@cache
def image(n, mask):
    if not mask:
        return 0
    points = [i for i in range(n) if mask >> i & 1]
    return min(sum(1 << ((j - i if j % 2 else j + i) % n) for i in points) for j in range(n))


def representative(p, mask):
    offset = 2 * p[0]
    rep = mask % (1 << offset)
    block = []
    for i, k in enumerate(p[1:], 1):
        n = 2 * k
        block.append(image(n, (mask >> offset) % (1 << n)))
        offset += n
        if i + 1 == len(p) or p[i + 1] != k:
            for j, u in enumerate(sorted(block)):
                rep += u << (offset - n * (len(block) - j))
            block.clear()
    return rep


def compulsory(p):
    count = Counter()
    start = 0
    for k in p:
        for j in range(0, 2 * k, 2):
            if start + j:
                count[2 | (3 << (start + j))] += 1
            if start or j + 2 < 2 * k:
                count[
                    (1 << (2 * p[0] - 1))
                    | (1 << (start + j + 1))
                    | (1 << (start + (j + 2) % (2 * k)))
                ] += 1
        start += 2 * k
    return count


def read_types(stream, types):
    for p in types:
        r, *q, z = map(int, next(stream).split())
        assert r == len(p) and tuple(q) == p
        n = int(next(stream))
        rows = [tuple(map(int, next(stream).split())) for _ in range(n)]
        assert sum(row[3] for row in rows) == 9139
        yield p, z, rows
    assert not stream.read().strip()


def upper(p, z, rows, prices):
    """Return the bound minus the allowance for a square through the root."""
    names = {representative(p, (1 << x) | (1 << y)) for x, y in combinations(range(1, 40), 2)}
    price = dict(zip(sorted(names), prices, strict=True))
    forced = compulsory(p)
    base = UNIT * 1482 * z
    tally = 0
    for mask, k, h, size, lower in rows:
        t = mask
        s = 0
        while t:
            v = t & -t
            t -= v
            s += price[representative(p, mask ^ v)]
        tally += forced[mask] * size

        def value(g):
            if not g:
                return 0
            row = (579 - g) * (2 * k - z) + h
            y = (UNIT // (37 * 4760 * g)) * 180 * (g * g * row - (g * g - 1) * lower)
            return y - (UNIT // 37) * 60 * k - CHARGE[g] - g * s * UNIT

        base += size * ((UNIT // 37) * 3 * s + max(value(g) for g in range(forced[mask], 4)))
    assert tally == 38
    return F(base, SCALE * UNIT) - ROOT * (p[0] == 2)
