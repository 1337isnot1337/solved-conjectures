"""Verify the two maps into the stabilized D4 vector module in characteristic 2.

Use Python 3.10 or later, with assertions enabled and with the three
other check scripts in this directory. Tensor coordinates and vectors
are over F2. Polynomial coefficients are tested before specialization.
"""

from collections import defaultdict
from functools import cache
from itertools import product

import check_contraction as cc
import check_vector as cv
from check_short import add, ad, apply, awt, bits, dual, independent, rank, weight, xor, zero

delta = (3, 2, 1, 0)
spin = (1, 1, 1, 1)
simple = [awt.index(t) for t in ((1, -1, 0, 0), (0, 1, -1, 0),
                                 (0, 0, 1, -1), (0, 0, 1, 1))]
vect = [[cv.vector(i, j) for j in cv.V] for i in range(26)]


def identity(n):
    return [1 << j for j in range(n)]


def tensor(v, w, n):
    return xor(w << (i * n) for i in bits(v))


def derivations(l, r):
    n = len(r[0])
    return [[tensor(a, 1 << j, n) ^ (b << (n * i))
             for i, a in enumerate(x) for j, b in enumerate(y)]
            for x, y in zip(l, r, strict=True)]


def coeffs(x, y):
    n = len(y[0])
    return [[xor(tensor(a[i], y[d - j][k], n) for j, a in enumerate(x)
                 if 0 <= d - j < len(y))
             for i in range(len(x[0])) for k in range(n)]
            for d in range(len(x) + len(y) - 1)]


def exterior(x):
    y = [[0] * 56 for _ in range(3 * (len(x) - 1) + 1)]
    terms = [[(i, k) for i, a in enumerate(x) for k in bits(a[j])] for j in cv.V]
    for h, (a, b, c) in enumerate(cv.triples):
        for (i, r), (j, s), (k, t) in product(terms[a], terms[b], terms[c]):
            y[i + j + k][h] ^= cv.wedge((r, s, t))
    return y


class Module:
    def __init__(self, subspace, pairing, operators, weights, dimension):
        # Choose hyperbolic pairs in the quotient by the radical.
        self.space = list(subspace)
        assert rank(self.space) == len(self.space)
        todo = self.space[:]
        reps = []

        def cov(v):
            return xor(1 << pairing[i] for i in bits(v))

        while todo:
            x = todo.pop(0)
            a = cov(x)
            j = next((j for j, z in enumerate(todo) if (a & z).bit_count() % 2), None)
            if j is None:
                continue
            y = todo.pop(j)
            b = cov(y)
            reps.extend((x, y))
            for i, z in enumerate(todo):
                if (z & a).bit_count() % 2:
                    todo[i] ^= y
                if (z & b).bit_count() % 2:
                    todo[i] ^= x
        assert len(reps) == dimension
        self.reps = reps
        self.dim = dimension
        rows = [cov(reps[i ^ 1]) for i in range(dimension)]
        self.proj = [xor(1 << i for i, v in enumerate(rows) if (v >> j) & 1)
                     for j in range(len(weights))]
        assert [apply(self.proj, x) for x in reps] == identity(dimension)
        for x in self.space:
            r = cov(x ^ apply(reps, apply(self.proj, x)))
            assert all((r & y).bit_count() % 2 == 0 for y in self.space)
        self.w = []
        for v in reps:
            w, = {weights[i] for i in bits(v)}
            self.w.append(w)
        assert all(add(w, self.w[j ^ 1]) == zero for j, w in enumerate(self.w))
        self.act = self.descend(operators)

    def descend(self, operators):
        result = []
        for f in operators:
            m = [apply(self.proj, apply(f, v)) for v in self.reps]
            images = [apply(f, v) for v in self.space]
            assert rank(self.space + images) == len(self.space)
            assert all(apply(m, apply(self.proj, v)) == apply(self.proj, y)
                       for v, y in zip(self.space, images))
            result.append(m)
        return result


def models():
    global V, Y, U, Z, groups
    V = Module(identity(8), [i ^ 1 for i in cv.V], vect, list(map(weight, cv.V)), 8)
    assert V.reps == identity(8)
    Y = Module(cv.Y, cv.td, [[cv.action3(i, 1 << j) for j in range(56)] for i in range(26)],
               [cv.wt(t) for t in cv.triples], 48)
    u = independent((1 << i) ^ cv.q(v) for i, v in enumerate(cv.p))
    U = Module(u, cv.vd, derivations(vect, ad), [add(x, y) for x in V.w for y in awt], 160)
    wz = [add(x, y) for x in awt for y in Y.w]
    matrices = derivations(ad, Y.act)
    z = []

    def closure():
        yield 1 << wz.index((2, 2, 1, 0))
        for v in z:
            for i in simple + [dual[j] for j in simple]:
                yield apply(matrices[i], v)

    for v in independent(closure()):
        z.append(v)
    assert len(z) == 792
    Z = Module(z, [48 * i + (j ^ 1) for i in dual for j in range(48)], matrices, wz, 784)
    print("Dimensions", V.dim, Y.dim, U.dim, len(z), Z.dim)
    groups = []
    for i in simple[:3] + [-1, -2]:
        if i >= 0:
            g = [identity(8), vect[i]]
            h = [identity(26), ad[i], [1 << i if j == dual[i] else 0 for j in range(26)]]
        elif i == -1:
            g = [identity(8), [1 << 6 if j == 7 else 0 for j in cv.V]]
            h = [identity(26), [1 << awt.index(r) if r in awt else 0
                                for r in [add(w, (0, 0, 0, 2)) for w in awt]]]
        else:
            g = [[1 << (j ^ 1) for j in cv.V]]
            h = [[1 << cc.bar(j) for j in range(26)]]
        y = Y.descend(exterior(g))
        row = {V: g, Y: y, U: U.descend(coeffs(g, h)), Z: Z.descend(coeffs(h, y))}
        if i == -2:
            for m, a in row.items():
                m.opp = a[0]
                assert [apply(m.opp, v) for v in m.opp] == identity(m.dim)
        else:
            if i >= 0:
                assert all(a[1] == m.act[i] for m, a in row.items())
            groups.append((row, 1 if i == -1 else 2))


def step(m, l, d, terms):
    out = set()
    for i, j in terms:
        out.symmetric_difference_update((a, j) for a in bits(m.act[d][i]))
        out.symmetric_difference_update((i, b) for b in bits(l.act[d][j]))
    return out


@cache
def basis(m, l, nu):
    index = defaultdict(list)
    for j, v in enumerate(l.w):
        index[v].append(j)
    return [(i, j) for i, w in enumerate(m.w)
            for j in index[tuple(x - y for x, y in zip(nu, w))]]


@cache
def highest(m, l, nu):
    ts = basis(m, l, nu)
    pivots = {}
    result = []
    for j, t in enumerate(ts):
        v = {(d, a, b) for d in cc.positive for a, b in step(m, l, d, {t})}
        h = {t}
        while v:
            k = max(v)
            if k not in pivots:
                pivots[k] = v, h
                break
            c, r = pivots[k]
            v ^= c
            h ^= r
        if not v:
            result.append(h)
    return result


def multiplicities():
    # All possible dominant shifts for Z times Z. The other rows
    # have no nonzero shifts as proved in the vector-sector argument.
    for l, row in zip([V, Y, U, Z], [[0, 0, 0, 1], [0, 0, 1, 2],
                                     [0, 1, 2, 4], [1, 2, 4, 4]]):
        assert [len(highest(m, l, delta)) for m in (V, Y, U, Z)] == row
    for last in (-1, 1):
        assert len(highest(Z, Z, add(delta, (1, 1, 1, last)))) == 2
    print("Trivial and spin multiplicities in the Z row", [1, 2, 4, 4], 2, 2)


def parameter(l, t, nu, v):
    ts = basis(l, t, nu)
    assert 0 < v < (1 << len(ts))
    y = {ts[j] for j in bits(v)}
    for g, stride in groups:
        res = defaultdict(set)
        for i, j in y:
            for a, x in enumerate(g[l]):
                for b, z in enumerate(g[t]):
                    if a + b and (a + b) % stride == 0:
                        res[a + b].symmetric_difference_update(product(bits(x[i]), bits(z[j])))
        assert all(not r for r in res.values())
    return y


def socle(m, t, v, y):
    # Evaluate the whole tensor at the lower endpoint.
    z = set()
    for a, i in v:
        z.symmetric_difference_update((a, k) for j, k in y if i ^ j == 1)
    for d in cc.negative:
        z = step(m, t, d, z)
    return z


def injective(r, h, ds):
    top, = highest(Z, V, delta)
    assert socle(Z, Z, top, r)
    for m, expected in zip((Y, U, Z), (1, 2, 4)):
        rows = []
        for v in highest(m, U, delta):
            output = [(Z, h)] + [(V, d) for d in ds]
            rows.append(xor(1 << (a * 816 + (784 + 8 * (j - 1) if j else 0) + b)
                            for j, (t, params) in enumerate(output)
                            for a, b in socle(m, t, v, params)))
        assert len(rows) == rank(rows) == expected
    print("Unit-parameter ranks 1, 2, 4 and nonzero spin parameter")


def table(l, t, y):
    words = [y]
    for d in cc.positive:
        words.extend([step(l, t, d, v) if v else set() for v in words])
    return l, t, words


def pairing(left, right):
    l, t, a = left
    m, u, b = right
    assert t == u
    total = 0
    for h, x in enumerate(a):
        if not x:
            continue
        y = cc.xor_sets(b[k] for k in bits(cc.gram[h]))
        by_output = defaultdict(int)
        for i, j in y:
            by_output[j ^ 1] ^= 1 << i
        for i, j in x:
            val = xor(by_output[k] for k in bits(t.opp[j]))
            total ^= tensor(l.opp[i], val, m.dim)
    return total


def verify(data):
    r = parameter(V, Z, spin, data[0])
    h = parameter(U, Z, zero, data[1])
    ds = [parameter(U, V, zero, v) for v in data[2:]]
    print("Parameter supports", list(map(len, [r, h, *ds])))
    injective(r, h, ds)
    return table(V, Z, r), table(U, Z, h), [table(U, V, d) for d in ds]


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    models()
    multiplicities()
    cc.setup()
    r, h, ds = verify(left)
    s, k, es = verify(right)
    assert not pairing(r, s)
    assert not pairing(r, k)
    assert not pairing(h, s)
    a = pairing(h, k)
    b = [pairing(d, e) for d, e in zip(ds, es, strict=True)]
    assert a == xor(b)
    print("Three spin pairings vanish")
    print("Unit pairing supports", a.bit_count(), [v.bit_count() for v in b], "sum zero")


left = [
    0xdb945ade34,
    0xcccc2a912ee45e009faa003d5f9a16d5774656cb9d6eec4b7101010700fa202b477ae8f6e7eef68b710083478bc627ea51060ead019c00caeea87b3a5a53b3c374f12ee0cccd5747c14ddf0528a050e59a639095dfdc544d7fdd421489249ff07fc14ca14c328a02a8225eb866bc58d2ea224d3e79d46029f2e4e375e9f1e7febf0373057722c04915bbbdb5eebaadc351bc1c4c36b54b300955092fc8c78ea041412a45a1513834f323d2d7,
    0x15356a7c9f6c,
    0x15051ad5f057,
    0x652a1a6fb2,
    0x155a7bdad5,
]

right = [
    0x87682f7526,
    0x4ff84774e11e0c01906a1adaed9f8fec17ef7a7d976b0140438202029bb2253e5fe8bfe4dcc8fe5879a8a16cc0016345098c36ff4b3d4967e595f5d58aba11413fd5ca33bccb12da7d4cf0016daa55fa914354ec7d115dee02ca5c1bfc47acffe6ceda866529d8003f931080208079a00800ea740e05e62b9857cf2d2fa703d703dc9ae8f46348cacec63b7bf70ad376429c98c2a487035559cf43e12510b8a575659ddb48142418f42ad555,
    0x5f4500c9b531,
    0x1524055020cd,
    0x15040f831acd,
    0x156435028fb6,
]


if __name__ == "__main__":
    main()
