#!/usr/bin/env python3
"""Exact census for the simultaneous two-sided marked graph. Requires python-flint."""
from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path

from flint import fmpz_mat

from circuits import bits, cycles, encode, reps


N = range(33)
C, R = range(3, 6), range(6, 9)
SA, SB, UA, UB = [tuple(range(i, i + 6)) for i in (9, 15, 21, 27)]


def core(t):
    pi, a, b, c, d = t
    rows = [0] * 33

    def link(i, j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i

    for i, j in combinations(range(3), 2):
        link(i, j)
    for i in SA + UA:
        link(0, i)
    for i in SB + UB:
        link(1, i)
    for i in C:
        for j in R:
            if j - i != 3:
                link(i, j)
    for i, j in enumerate(pi):
        link(SA[i], UA[i])
        link(UA[i], SB[i])
        link(SB[i], UB[i])
        link(UB[i], SA[j])
        link(SA[i], C[a[i]])
        link(UA[i], R[b[i]])
        link(SB[i], C[c[i]])
        link(UB[i], R[d[i]])
    return rows


def potential_columns():
    for g in range(2):
        for c in range(3):
            for r in range(3):
                if (c == 2 and r != g) or (r == 2 and c != g):
                    continue
                for f in combinations(SA + UA, 2 - g):
                    for h in combinations(SB + UB, 2 - g):
                        if sum(i in SA + SB for i in f + h) != 2 - g + c - r:
                            continue
                        for s in combinations(C, c):
                            for u in combinations(R, r):
                                yield (g << 2) | sum(1 << i for i in f + h + s + u)


def gram(rows):
    return [[2 + 12 * (i == j) - ((x >> j) & 1) - (x & y).bit_count()
             for j, y in enumerate(rows)] for i, x in enumerate(rows)]


def kernel(matrix):
    v, rank = fmpz_mat(matrix).nullspace()
    for j in range(rank):
        x = [int(v[i, j]) for i in N]
        d = gcd(*x)
        yield tuple(y // d for y in x)


def allowed(rows, G, labels):
    null = list(kernel(G))
    forbidden = [sum(1 << j for j in N if G[i][j] == 0) for i in N]
    stars = [row | (1 << i) for i, row in enumerate(rows)]
    for x, support in labels:
        if any(forbidden[i] & x for i in support):
            continue
        if any((s & x).bit_count() > 2 for s in stars):
            continue
        if any(sum(v[i] for i in support) for v in null):
            continue
        yield x


def principal_rank(rows, diagonal, sign, offset):
    # Omit the two saturated vertices. Their projected columns are redundant.
    m = fmpz_mat([[diagonal * (i == j) + sign * ((rows[i] >> j) & 1) + offset
                   for j in range(2, 33)] for i in range(2, 33)])
    poly = m.charpoly()
    coeffs = [(-1)**i * poly[31 - i] for i in range(32)]
    if min(coeffs) < 0:
        return None
    return max(i for i, x in enumerate(coeffs) if x)


def field(rows):
    # The two sign centres are 0 and 1. Choose two tips on each side,
    # and two matched pairs on each side to complete the seven sites.
    for h, k in combinations(range(3), 2):
        for u, v in ((h, k), (k, h)):
            plus = (0, C[u], R[v])
            minus = (1, C[v], R[u])
            pos = plus + tuple(j for j in SA + UA
                               if any(rows[j] >> i & 1 for i in plus[1:]))
            neg = minus + tuple(j for j in SB + UB
                                if any(rows[j] >> i & 1 for i in minus[1:]))
            x = [int(i in pos) - int(i in neg) for i in N]
            if all(sum(x[j] for j in bits(rows[i])) == 3 * x[i] for i in N):
                assert sum(t * t for t in x) == 14
                return pos, neg
    raise AssertionError('no norm-14 field')


def score(x, coeffs):
    return sum(w for i, j, w in coeffs if x >> i & x >> j & 1)


def census():
    inequalities = json.loads(Path(__file__).with_name('inequalities.json').read_text())
    labels = [(x, tuple(bits(x))) for x in potential_columns()]
    assert len(labels) == len(set(labels)) == 26874
    totals = Counter()
    for pi in cycles():
        for t in reps(pi):
            h = core(t)
            r = principal_rank(h, 27, -9, 1)
            if r is None:
                totals['indefinite'] += 1
                continue
            assert principal_rank(h, 44, 11, -2) == 30
            if r == 31:
                totals['rank 31'] += 1
                continue
            g = gram(h)
            assert min(map(min, g)) >= 0
            x = list(allowed(h, g, labels))
            if any(g[i][j] > 0 and not any(y >> i & y >> j & 1 for y in x)
                   for i in N for j in range(i, 33)):
                totals['missing pair'] += 1
                continue
            name = encode(t)
            if name in inequalities:
                coeffs = inequalities.pop(name)
                lhs = sum(w * g[i][j] for i, j, w in coeffs)
                assert lhs > 66 * max(score(y, coeffs) for y in x)
                totals['linear exclusion'] += 1
                continue
            assert r == 30
            totals['rank 30'] += 1
            print(name, field(h), len(x), flush=True)
    assert not inequalities
    print(dict(totals), 'total', sum(totals.values()))
    assert totals == {'rank 31': 27401, 'indefinite': 4, 'missing pair': 58,
                      'linear exclusion': 14, 'rank 30': 6}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    census()
