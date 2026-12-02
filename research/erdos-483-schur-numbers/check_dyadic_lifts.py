"""Compare the binary lift equations with all small three-colour assignments."""

from itertools import product
from collections import defaultdict


def direct(c):
    n = len(c)
    return all(
        c[a] != c[b] or c[a] != c[(a + b) % n] for a in range(1, n) for b in range(1, n)
    )


def xor_consistent(rows):
    pivots = {}
    for mask, rhs in rows:
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = mask, rhs
                break
            v, r = pivots[p]
            mask ^= v
            rhs ^= r
        else:
            if rhs:
                return False
    return True


def lifts(pal):
    h = len(pal)
    thin = {(x, c) for x, P in enumerate(pal) for c in P if x == 0 or len(P) == 2}
    bits = {key: 1 << i for i, key in enumerate(sorted(thin))}
    rows = [(bits[0, pal[0][0]], 1)]
    for x, P in enumerate(pal):
        if len(P) == 2:
            rows.append((bits[x, P[0]] ^ bits[x, P[1]], 1))
    for x, y in product(range(h), repeat=2):
        z = (x + y) % h
        for c in set(pal[x]) & set(pal[y]) & set(pal[z]):
            if any((u, c) not in thin for u in (x, y, z)):
                return False
            rows.append((bits[x, c] ^ bits[y, c] ^ bits[z, c], 1 ^ ((x + y) // h)))
    return xor_consistent(rows)


for n in (4, 8):
    h = n // 2
    actual = defaultdict(bool)
    for assignment in product(range(3), repeat=n - 1):
        c = (-1,) + assignment
        pal = ((c[h],),) + tuple(tuple(sorted({c[x], c[x + h]})) for x in range(1, h))
        actual[pal] |= direct(c)
    assert all(a == lifts(p) for p, a in actual.items())
    print(n, len(actual), sum(actual.values()))
for n in (4, 8, 16):
    h = n // 2
    best = 0
    for mask in range(1 << (n - 1)):
        A = {x for x in range(1, n) if mask >> (x - 1) & 1}
        if any((x + y) % n in A for x in A for y in A):
            continue
        S = {x % h for x in A}
        assert len(A) == len(S) or 2 * len(S) <= h
        best = max(best, len(S))
    assert best == (n + 1) // 3
    print(n, best)
