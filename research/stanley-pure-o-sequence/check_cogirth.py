"""Finite checks for the small-flat and large-cogirth theorem. Standard library."""

from itertools import combinations, combinations_with_replacement, product
from math import comb


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def quotient_size(rows, dimension, p):
    """Column dimension minus the rank of the relations over the prime field."""
    pivots = {}
    for row in rows:
        while row:
            lead = min(row)
            if lead not in pivots:
                scale = pow(row[lead], -1, p)
                pivots[lead] = {i: x * scale % p for i, x in row.items()}
                break
            scale = row[lead]
            for i, x in pivots[lead].items():
                val = (row.get(i, 0) - scale * x) % p
                if val:
                    row[i] = val
                else:
                    row.pop(i, None)
    return dimension - len(pivots)


def roots(n, p):
    for x in range(2, p):
        if pow(x, n, p) == 1 and all(pow(x, i, p) != 1 for i in range(1, n)):
            return [pow(x, i, p) for i in range(n)]
    raise ArithmeticError(n, p)


def check_small(n, r, forbidden, expected, support=None, control=False):
    p = 2521
    require(all(p % a for a in range(2, 51)))
    letters = range(n)
    blocked = list(map(frozenset, forbidden))

    def ok(word):
        return not any(c.issubset(word) for c in blocked)

    faces = [[w for w in combinations(letters, s) if ok(w)] for s in range(r + 1)]
    # Check augmentation rather than assuming that the input defines a matroid.
    for a in range(r):
        for i in faces[a]:
            ext = {x for x in letters if x not in i and ok(i + (x,))}
            require(all(ext.intersection(j) for j in faces[a + 1]), n, i)
    h = [sum((-1)**(i-j) * comb(r-j, i-j) * len(faces[j])
             for j in range(i+1)) for i in range(r+1)]
    require(h == expected, n, h, expected)
    g = [1] + [h[j] - h[j-1] for j in range(1, r+1)]
    hyperplanes = {frozenset(x for x in letters if x in i or not ok(i + (x,)))
                   for i in faces[r - 1]}
    if support is None:
        criterion = 2*r*(max(map(len, hyperplanes)) - r + 1) < n
        points = roots(n, p)
        multipliers = [1] * n
    else:
        criterion = 2*r*max(len(f & set(range(support))) for f in hyperplanes) < support
        points = roots(support, p)
        points.extend([x for x in range(2, 3*n+1) if x not in points][:n-support])
        multipliers = [1 if i < support else 17 for i in letters]
    require(criterion != control, n)
    sizes = []
    mono = [()]
    for s in range(1, r+1):
        old = mono
        mono = [w for w in combinations_with_replacement(letters, s) if ok(w)]
        index = {w: j for j, w in enumerate(mono)}
        exterior = {w: j for j, w in enumerate(faces[s])}

        def rows(words, lookup, cols, alternating):
            for w, b in product(words, range(cols)):
                row = {}
                for i in letters:
                    if alternating and i in w:
                        continue
                    key = tuple(sorted(w + (i,)))
                    if key not in lookup:
                        continue
                    value = multipliers[i] * pow(points[i], b, p)
                    if alternating and key.index(i) % 2:
                        value = -value
                    row[lookup[key]] = value % p
                yield row

        hq = quotient_size(rows(old, index, r+1, False), len(index), p)
        he = quotient_size(rows(faces[s-1], exterior, r+2-s, True), len(exterior), p)
        require(g[s] <= hq <= he, n, s, g[s], hq, he)
        sizes.append((hq, he))
    if control:
        require(sizes[-1][0] > g[-1], n, sizes)
        return
    require([1] + [u for u, _ in sizes] == g, n, sizes, g)
    require(sizes[-1][1] == g[-1], n, sizes, g)
    ideal = set()
    for i, count in enumerate(g):
        layer = sorted(combinations_with_replacement(range(g[1]), i),
                       key=lambda a: a[::-1])
        require(len(layer) >= count)
        for w in layer[:count]:
            ideal.update(w + (g[1],)*a for a in range(r+1-i))
    require([sum(len(w) == i for w in ideal) for i in range(r+1)] == h)
    for w in ideal:
        require(all(w[:i] + w[i+1:] in ideal for i in range(len(w))))
        require(len(w) == r or w + (g[1],) in ideal)


def large_products():
    # A direct sum of r parallel classes has H(t) = product of 1+(a_i-1)t.
    for r in range(2, 17):
        k = (r+2)**2 // 4
        c = 4*r**4*k**r
        for counts in ([c]*r, [c*(j+1)**3 for j in range(r)]):
            h = [1]
            for size in counts:
                h = [a + (size-1)*b for a, b in zip(h + [0], [0] + h)]
            g = [1] + [h[j] - h[j-1] for j in range(1, r+1)]
            for j in range(1, r):
                lo, hi = 0, sum(counts)
                while hi > lo + 1:
                    u = (hi+lo)//2
                    if comb(u+j-1, j) <= g[j]:
                        lo = u
                    else:
                        hi = u
                require(0 < g[j+1] <= comb(lo+j, j+1), r, j, counts)


if __name__ == "__main__":
    fano = [(i, j, k) for i, j, k in combinations(range(7), 3)
            if (i+1) ^ (j+1) ^ (k+1) == 0]
    vamos = [(2*i, 2*i+1, 2*j, 2*j+1) for i, j in combinations(range(4), 2)
             if (i, j) != (2, 3)]
    check_small(7, 3, fano, [1, 4, 10, 13])
    check_small(9, 4, vamos, [1, 5, 15, 35, 65])
    check_small(8, 2, list(combinations(range(4, 8), 2)), [1, 6, 15], support=5)
    check_small(6, 2, [(i, j) for i, j in combinations(range(6), 2)
                        if i//3 == j//3], [1, 4, 4], control=True)
    large_products()
    print("Fano, free extension of Vamos, weighted restriction, control and 30 large products passed.")
