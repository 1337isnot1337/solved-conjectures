"""Finite consistency checks for the independent product obstruction."""

from itertools import product
from math import prod


def add(x, y, q):
    return x ^ y if q == 4 else (x + y) % q


def multiply(x, y, q):
    if q == 4:
        # Polynomial basis with t^2 = t+1.
        return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[x][y]
    return x * y % q


def differences(r, fields):
    moduli = (r,) + fields
    points = list(product(*(range(q) for q in moduli)))
    zero = points[0]

    def sub(x, y):
        return tuple(add(i, j if q == 4 else -j, q)
                     for i, j, q in zip(x, y, moduli))

    def form(x, u):
        return (0,) + tuple(multiply(i, j, q)
                            for i, j, q in zip(x[1:], u[1:], fields))

    edges = [((x, y), (u, sub(form(x, u), y)))
             for x, y, u in product(points, repeat=3)]
    vertices = list(product(points, repeat=2))
    delta = {(p, s): (sub(p[0], s[0]), sub(p[1], s[1]))
             for p, s in product(vertices, repeat=2)}
    seen = {(delta[x, xp], delta[y, yp])
            for x, y in edges for xp, yp in edges}
    common = {p for p, s in seen if s == (zero, zero)}
    assert common == {(x, y) for x, y in vertices if not y[0] and
                      all(i or not j for i, j in zip(x, y))}
    assert len(common) == r * prod(q * q - q + 1 for q in fields)
    labels = {(x, y): {sub(y, form(x, u)) for u in points} for x, y in vertices}
    for p, s in product(vertices, repeat=2):
        negative = delta[(zero, zero), s]
        assert ((p, s) in seen) == bool(labels[p] & labels[negative])
    return len(seen)


def binary_charts():
    # All pairs of charts in dimension four with independent y coordinates.
    # Their two input blocks are x = A y + B v and u = C y + D v.
    maps = [(0, i, j, i ^ j) for i, j in product(range(4), repeat=2)]
    units = [f for f in maps if len(set(f)) == 4]
    # Each field block is specified by its bit mask.
    types = [(), (1,), (1, 2), (3,)]
    orders = {t: 4 >> sum(t).bit_count() for t in types}
    # Radical bits are the unused positions.
    def member(x, y, t):
        return not (y & ~sum(t)) and all(not (y & k) or x & k for k in t)

    def acyclic(vertices, functions):
        while vertices:
            incoming = {b for a in vertices for b in vertices
                        if any(functions[b[0]][a[0]][c] & b[1]
                               for c in (1, 2) if c & a[1])}
            if incoming == vertices:
                return False
            vertices = incoming
        return True

    count = possible = 0
    for A, B, C, D in product(maps, units, units, maps):
        functions = ((A, B), (C, D))
        data = [(A[y] ^ B[v], y, C[y] ^ D[v], v)
                for y, v in product(range(4), repeat=2) if y or v]
        for i, j in product(types, repeat=2):
            count += 1
            disjoint = not any(member(x, y, i) and member(u, v, j)
                               for x, y, u, v in data)
            vertices = {(s, k) for s, t in enumerate((i, j)) for k in t}
            assert acyclic(vertices, functions) == disjoint
            if not disjoint:
                continue
            possible += 1
            assert all(1 << k.bit_count() <= orders[i] * orders[j] for k in i + j)
            if orders[i] == 1:
                assert any(all(not (x & k) for x, y, u, v in data
                               if not (v & ~sum(j))) for k in i)
    return count, possible


def two_levels(p):
    # R = F_p[t]/(t^2). In each chart Y + V = t X U is one
    # ordinary field product with one zero coordinate.
    points = list(product(range(p), repeat=4))
    for point in points:
        a, b, c, d = point
        covered = 0
        for k in range(p + 1):
            if k == p:
                x, y0, y1 = c, a, b
            else:
                x, y0, y1 = a, (c - k * a) % p, (d - k * b) % p
            covered += int(y0 == 0 and (x != 0 or y1 == 0))
        assert covered == (p + 1 if not any(point) else 1)


if __name__ == "__main__":
    for spec in [(3, ()), (1, (2, 2)), (1, (2, 3)), (2, (3,)),
                 (1, (2, 2, 2)), (2, (4,))]:
        print(spec, "joint difference pairs", differences(*spec))
    print("binary chart pairs (tested, disjoint)", binary_charts())
    for p in [2, 3, 5, 7, 11]:
        two_levels(p)
    print("checked all differences in five length-two examples")
