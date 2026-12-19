"""Finite checks for the quadratic phase and weighted incidence arguments."""

from collections import Counter
from itertools import combinations, product


def span(vectors):
    current = {0}
    for u in vectors:
        current.update([x ^ u for x in current])
    return current


def quadratic(d):
    n = 1 << d
    pairs = list(combinations(range(d), 2))
    tested = 0
    for edges in range(1 << len(pairs)):
        rows = [0] * d
        for i, (j, k) in enumerate(pairs):
            if edges >> i & 1:
                rows[j] ^= 1 << k
                rows[k] ^= 1 << j
        values = [(sum((x >> j & 1) * ((x & rows[j] & ((1 << j) - 1)).bit_count())
                       for j in range(d))) % 2 for x in range(n)]
        radical = [y for y in range(n)
                   if all((x & y).bit_count() % 2 == 0 for x in rows)]
        for a in range(n):
            sign = [(-1) ** (values[x] ^ ((a & x).bit_count() % 2)) for x in range(n)]
            fourier = sign.copy()
            for j in range(d):
                for u in range(n):
                    if not u >> j & 1:
                        v = u ^ (1 << j)
                        fourier[u], fourier[v] = fourier[u] + fourier[v], fourier[u] - fourier[v]
            predicted = {i for i in range(n) if all(
                ((i ^ a) & y).bit_count() % 2 == values[y] for y in radical)}
            assert {i for i, b in enumerate(fourier) if b} == predicted
            assert {b * b for b in fourier if b} == {n * len(radical)}
            assert len(span(predicted)) <= 2 * len(span(rows))
            tested += 1
    return tested


def flat_pairs(d):
    n = 1 << d
    subspaces = {frozenset({0})}
    for x in range(1, n):
        subspaces |= {s.union(x ^ u for u in s) for s in subspaces}
    flats = {}
    for s in subspaces:
        perp = {u for u in range(n) if all((u & v).bit_count() % 2 == 0 for v in s)}
        for a in range(n):
            flats[frozenset(x ^ a for x in s)] = perp
    forced = 0
    for a, b in product(flats, repeat=2):
        overlap = a & b
        if overlap:
            directions = {u ^ v for u in flats[a] for v in flats[b]}
            for i in range(d):
                constant = len({x >> i & 1 for x in overlap}) == 1
                assert constant == ((1 << i) in directions)
                if constant and next(iter(overlap)) >> i & 1:
                    forced += 1
    return len(flats), forced


def curve(d):
    # Check every multilinear monomial and binary offset, expanding the product.
    count = 0
    for mask, z in product(range(1 << d), repeat=2):
        coefficients = Counter({0: 1})
        for j in range(d):
            if mask >> j & 1:
                shifted = Counter({k + d + j: b for k, b in coefficients.items()})
                coefficients = shifted + coefficients if z >> j & 1 else shifted
        for i in range(d):
            rest = mask ^ (1 << i)
            derivative = bool(mask >> i & 1) and rest & z == rest
            assert coefficients[d + i] % 2 == derivative
            count += 1
    return count


if __name__ == "__main__":
    print("Quadratics modulo constants:", quadratic(5))
    print("Flats and forced one coordinates:", flat_pairs(4))
    print("Curve coefficients:", curve(6))
