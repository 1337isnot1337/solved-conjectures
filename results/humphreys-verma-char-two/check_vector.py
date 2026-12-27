"""Vector central character of D4 in characteristic two, exact calculations.

For the multiplicity table only integer weights and the Weyl denominator
are used. The remaining checks work over F2. A vector is a bit mask.
"""

from itertools import combinations, permutations, product


def orbit(w):
    return {tuple(a * b for a, b in zip(t, signs))
            for t in permutations(w) for signs in product([-1, 1], repeat=4)}


def check_table():
    delta = (3, 2, 1, 0)
    orbits = [orbit(w) for w in [(1, 0, 0, 0), (1, 1, 1, 0), (2, 1, 0, 0),
                                  (2, 1, 1, 1), (2, 2, 1, 0)]]
    multiplicities = [(1,), (2, 1), (6, 2, 1), (14, 8, 4, 2, 1)]
    modules = [{w: m for m, group in zip(row, orbits) for w in group}
               for row in multiplicities]
    assert [sum(x.values()) for x in modules] == [8, 48, 160, 784]
    den = {}
    for p in permutations(range(4)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i))
        for s in product([-1, 1], repeat=4):
            if s.count(-1) % 2 == 0:
                den[tuple(2 * delta[i] - s[i] * delta[p[i]]
                          for i in range(4))] = sign
    assert len(den) == 192

    def mult(x, y):
        return sum(n * m * y.get(tuple(a - b for a, b in zip(w, u)), 0)
                   for w, n in den.items() for u, m in x.items())

    table = [[mult(x, y) for y in modules] for x in modules[:3]]
    assert table == [[0, 0, 0, 1], [0, 0, 1, 2], [0, 1, 2, 4]]
    print("Steinberg multiplicities", table)


def bits(v):
    while v:
        bit = v & -v
        yield bit.bit_length() - 1
        v ^= bit


def xor(terms):
    result = 0
    for x in terms:
        result ^= x
    return result


def act(matrix, v):
    return xor(matrix[i] for i in bits(v))


def independent(columns):
    pivots = {}
    for v in columns:
        r = v
        while r:
            k = r.bit_length() - 1
            if k not in pivots:
                pivots[k] = r
                yield v
                break
            r ^= pivots[k]


def wt(t):
    return tuple((2 * j in t) - (2 * j + 1 in t) for j in range(4))


V = list(range(8))  # e1, f1, e2, f2, ...
roots = [(i, j) for i, j in combinations(V, 2) if i ^ j != 1]
A = [[t] for t in roots] + [[(0, 1), (2, 3)], [(2, 3), (4, 5)]]
dual = [roots.index(tuple(sorted((i ^ 1, j ^ 1)))) for i, j in roots] + [25, 24]
triples = list(combinations(V, 3))
td = [triples.index(tuple(sorted(i ^ 1 for i in t))) for t in triples]
vd = [(i ^ 1) * 26 + dual[j] for i in V for j in range(26)]


def wedge(t):
    return 0 if len(set(t)) < 3 else 1 << triples.index(tuple(sorted(t)))


def vector(i, j):
    return xor(1 << k for x, y in A[i]
               for b, k in [(x, y), (y, x)] if b ^ j == 1)


def project_triple(t):
    if len(set(t)) < 3:
        return 0
    for j in t:
        if j ^ 1 in t:
            a, = set(t) - {j, j ^ 1}
            return wedge(t) ^ xor(wedge((a, i, i + 1)) for i in range(0, 8, 2))
    return wedge(t)


def bivector(i, j):
    if i ^ j == 1:
        # Coefficients modulo omega, used only on primitive sums.
        return [1 << 24, 0, 1 << 25, (1 << 24) ^ (1 << 25)][i // 2]
    return 1 << roots.index(tuple(sorted((i, j))))


def q(v):
    return xor(bivector(*sorted(set(triples[t]) - {j})) << (26 * j)
               for t in bits(v) for j in triples[t])


p = [xor(project_triple((i, j, k)) for j, k in a) for i in V for a in A]
Y = list(independent(project_triple(t) for t in triples))
assert len(Y) == 48 and all(act(p, q(v)) == v for v in Y)


def action3(i, v):
    def cols():
        for t in bits(v):
            for j in triples[t]:
                rest = tuple(set(triples[t]) - {j})
                for k in bits(vector(i, j)):
                    yield wedge(rest + (k,))
    return xor(cols())


def to_y(i, v):
    return xor(p[26 * j + i] for j in bits(v))


def to_u(i, v):
    t = xor(1 << (26 * a + k % 26) for k in bits(q(v))
            for a in bits(vector(i, k // 26)))
    return t ^ q(act(p, t))


def gram(B, basis, pairing):
    rows = [[B(i, v) for v in basis] for i in range(26)]
    cov = [[xor(1 << pairing[j] for j in bits(v)) for v in row] for row in rows]

    def product_matrix(i, j):
        return xor(1 << (u * len(basis) + v)
                   for u, a in enumerate(cov[i]) for v, b in enumerate(rows[j])
                   if (a & b).bit_count() % 2)

    check = [0] * 26
    for i in range(26):
        assert product_matrix(i, i) == 0
        for j in range(i):
            col = product_matrix(i, j)
            assert product_matrix(j, i) == col
            bracket = xor(bivector(z, y) if z != y else 0
                          for r, s in A[dual[j]] for x, y in [(r, s), (s, r)]
                          for z in bits(vector(dual[i], x)))
            for k in bits(bracket):
                check[k] ^= col
    assert not any(check)


def top(B, action, v):
    return B(24, v) ^ B(25, v) ^ xor(
        B(dual[i], action(i, v)) for i, r in enumerate(roots) if wt(r) > (0,) * 4
    )


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    check_table()
    gram(to_y, [1 << i for i in V], td)
    gram(to_u, Y, vd)
    print("Both alternating identities and both bracket contractions vanish")
    f1 = 1 << 1
    a = top(to_y, lambda i, v: xor(vector(i, j) for j in bits(v)), f1)
    assert a == wedge((1, 2, 3)) ^ wedge((1, 6, 7))
    t = wedge((1, 3, 5))
    c = [wedge((1, 2 * i, 2 * i + 1)) for i in (1, 2, 3)]
    b = top(to_u, action3, t)
    d = [top(to_u, action3, x ^ c[1]) for x in (c[0], c[2])]
    assert b and len(list(independent(d))) == 2
    assert all(act(p, v) == 0 for v in [b] + d)
    print("Endpoint ranks 1 for V, 1 and 2 for Y")


if __name__ == "__main__":
    main()
