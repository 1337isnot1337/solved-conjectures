"""Independent finite checks for additive direction lifts over F_64. Python 3.10+."""

from functools import reduce
from operator import xor
from random import Random

F = range(64)
NONZERO = range(1, 64)


def times(a, b):
    """Polynomial basis with x^6 + x + 1."""
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 64:
            a ^= 0b1000011
        b >>= 1
    return value


M = [[times(a, b) for b in F] for a in F]
assert all(set(M[a]) == set(F) for a in NONZERO)
INV = [0] + [M[a].index(1) for a in NONZERO]
SQUARE = [M[a][a] for a in F]


def power(x, n):
    v = 1
    for _ in range(n):
        v = M[v][x]
    return v


def field_sum(values):
    return reduce(xor, values, 0)


def group_product(g, h):
    u, v, w, z = g
    a, b, c, t = h
    return u ^ a, v ^ b, w ^ c, z ^ t ^ M[v][b] ^ M[u][c]


def chart(r, g):
    u, v, w, z = g
    t = w ^ M[SQUARE[r]][u]
    return t, v ^ M[r][u], u, z ^ M[r][M[u][v]] ^ M[u][t]


def check_charts(rng):
    for r in F:
        for _ in range(128):
            g = tuple(rng.choice(F) for _ in range(4))
            h = tuple(rng.choice(F) for _ in range(4))
            assert chart(r, group_product(g, h)) == group_product(chart(r, g), chart(r, h))
    print(64 * 128, "chart multiplication identities checked")


def check_planarity():
    # Find a nonlinear example independently by testing all differences.
    for a in NONZERO:
        f = [M[a][power(x, 9)] for x in F]
        if all(len({f[x] ^ f[x ^ d] ^ M[d][x] for x in F}) == 64 for d in NONZERO):
            break
    else:
        raise AssertionError("no test example")
    assert any(f[x] ^ f[1] != f[x ^ 1] for x in F)
    for r in F:
        assert field_sum(f[x ^ r] for x in NONZERO) == f[r]
        for i in range(6):
            assert field_sum(M[power(x, 2**i)][f[x ^ r]] for x in F) == 0
    print("nonlinear planar example with coefficient", a, "checked at all 64 translations")


def check_extraction():
    # Test Hasse coefficient extraction separately from the Gaussian sum argument.
    for j in range(6):
        s = 2 ** ((j+1) % 6)
        for i in range(6):
            if s == 2**i:
                continue
            k = s + 2**i
            for exponent in F:
                expected = (exponent & k) == k
                # Evaluate at r=1, where a surviving monomial has coefficient one.
                actual = field_sum(M[power(INV[t], k)][power(1 ^ t, exponent)] for t in NONZERO)
                assert actual == int(expected)
    print(6 * 5 * 64, "binary coefficient tests passed")


def check_one_family(L):
    # Search for a repeated product in the original group, using each chart
    # only to enumerate pairs with an identical projection.
    def step(y, b):
        return b, M[b][y], M[b][SQUARE[y]], L[y][b]

    for r in [None, *F]:
        for b in NONZERO:
            labels = {}
            for x in F:
                if r is None:
                    y, a = x, b
                elif x:
                    y, a = r ^ INV[x], M[b][SQUARE[x]]
                    image = chart(r, step(y, a))
                    assert image[:3] == (b, M[b][x], M[b][SQUARE[x]])
                    correction = M[SQUARE[r]][power(x, 4)] ^ M[r][power(x, 3)] ^ SQUARE[x]
                    assert image[3] == L[y][a] ^ M[SQUARE[b]][correction]
                else:
                    continue
                labels[x] = (y, a)
            for d in NONZERO:
                found = {}
                for x, first in labels.items():
                    if x ^ d not in labels:
                        continue
                    second = labels[x ^ d]
                    pair = (first, second)
                    g = group_product(step(*first), step(*second))
                    if g in found:
                        word = pair + tuple(reversed(found[g]))
                        assert len({y for y, _ in word}) == 4
                        result = (0, 0, 0, 0)
                        points = set()
                        for y, a in word:
                            points.add(result)
                            result = group_product(result, step(y, a))
                        assert len(points) == 4 and result == (0, 0, 0, 0)
                        return word
                    found[g] = pair
    raise AssertionError("no eight-cycle found")


def main():
    rng = Random(572)
    check_charts(rng)
    check_planarity()
    check_extraction()
    base = [[0] * 64 for _ in F]
    print("zero lift, explicit cycle", check_one_family(base))
    for _ in range(32):
        coeffs = [[rng.choice(F) for _ in range(6)] for _ in F]
        L = [[field_sum(coeffs[y][i] for i in range(6) if b & (1 << i)) for b in F]
             for y in F]
        check_one_family(L)
    print("found and replayed eight-cycles for 32 sampled additive families")


if __name__ == "__main__":
    main()
