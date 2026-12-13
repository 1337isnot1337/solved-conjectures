"""Exact tests and decoder for INDUCED.md and TEN.md. No third-party dependencies."""
from itertools import combinations
import json
import sys

from complete import check, dot, golay, rational_block


def psd_bound(m, bound):
    """Fraction-free symmetric elimination with a rank cap."""
    n = len(m)
    last = 1
    for k in range(n):
        if any(m[j][j] < 0 for j in range(k, n)):
            return False
        p = next((j for j in range(k, n) if m[j][j]), None)
        if p is None:
            return not any(any(row[k:]) for row in m[k:])
        if k == bound:
            return False
        if p != k:
            m[k], m[p] = m[p], m[k]
            for row in m:
                row[k], row[p] = row[p], row[k]
        top = m[k]
        for i in range(k+1, n):
            row = m[i]
            for j in range(i, n):
                a, r = divmod(row[j]*top[k]-row[k]*top[j], last)
                assert not r
                row[j] = m[j][i] = a
        last = top[k]
    return True


def real_tests(a, n, k, theta):
    tau = -theta-1
    rank, rem = divmod(theta*(n-1)+k, theta-tau)
    assert not rem
    for sign, t, limit in ((1, theta, rank), (-1, tau, n-1-rank)):
        m = [[sign*(n*(t*(i == j)-v)+k-t) for j, v in enumerate(row)]
             for i, row in enumerate(a)]
        if not psd_bound(m, limit):
            raise ValueError("Gram test failed")


def binary_rank(rows):
    basis = {}
    for row in rows:
        x = sum((a & 1) << i for i, a in enumerate(row))
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def pair_rows(delta, d):
    """Recover one column from a triangle, then cross a spanning tree."""
    if d == 8 and binary_rank(delta) > 6:
        raise ValueError("binary test failed")
    pairs = [i for i, row in enumerate(delta) if row[i] == 2]
    for i, j, k in combinations(pairs, 3):
        if delta[i][j] == delta[j][k] == delta[k][i] == 1:
            col = [x+y-z for x, y, z in zip(delta[i], delta[j], delta[k])]
            if all(v in (0, 2) for v in col):
                cols = [[v//2 for v in col]]
                break
    else:
        raise ValueError("no triangle")
    while len(cols) < d:
        i = next((i for i in pairs if sum(c[i] for c in cols) == 1), None)
        if i is None:
            raise ValueError("disconnected label graph")
        old = next(c for c in cols if c[i])
        new = [x-y for x, y in zip(delta[i], old)]
        if set(new) - {0, 1} or new in cols:
            raise ValueError("inconsistent pair columns")
        cols.append(new)
    b = list(map(list, zip(*cols)))
    if [[dot(x, y) for y in b] for x in b] != delta:
        raise ValueError("pair incidences do not realize the Gram matrix")
    return b


def entries(a, n, k, i):
    neighbors = [j for j, v in enumerate(a[i]) if v]
    return [2+(k-2)*(i == j)-row[i]-sum(row[t] for t in neighbors)
            for j, row in enumerate(a)]


def decode(a, n=99, k=14, theta=3):
    m = len(a)
    if not n-10 <= m <= n or any(len(row) != m for row in a):
        raise ValueError("unexpected dimensions")
    if any(type(v) is not int or v not in (0, 1) or v != a[j][i] or (i == j and v)
           for i, row in enumerate(a) for j, v in enumerate(row)):
        raise ValueError("expected a simple undirected graph")
    real_tests(a, n, k, theta)
    while len(a) < n:
        single = next((i for i, row in enumerate(a) if sum(row) == k-1), None)
        if single is not None:
            x = entries(a, n, k, single)
            a = [row+[v] for row, v in zip(a, x, strict=True)] + [x+[0]]
            continue
        if n != 99 or n-len(a) not in (8, 9, 10):
            raise ValueError("no single missing neighbor")
        delta = [entries(a, n, k, i) for i in range(len(a))]
        b = pair_rows(delta, n-len(a))
        rows = [row+x for row, x in zip(a, b, strict=True)]
        check(rows, n, k)
        c = rational_block(rows, k, theta)
        if any(v.denominator != 1 for row in c for v in row):
            raise ValueError("nonintegral block")
        a = rows + [list(x)+list(map(int, y))
                    for x, y in zip(zip(*b), c, strict=True)]
    check(a, n, k)
    return a


def control():
    for matching in (False, True):
        b = []
        for i, j in combinations(range(8), 2):
            row = [int(k in (i, j)) for k in range(8)]
            b += [row]*(2-int(matching and i//2 == j//2))
        b += [[0]*8 for _ in range(91-len(b))]
        delta = [[dot(x, y) for y in b] for x in b]
        assert binary_rank(delta) == 6
        got = pair_rows(delta, 8)
        assert sorted(zip(*got)) == sorted(zip(*b))
        print("Recovered 28 pairs with", sum(map(sum, b))//2, "nonzero rows")
    for d in (9, 10):
        # Early triples at a common site precede a triangle. Include a tail
        # away from the triangle, repeated labels and some larger supports.
        pairs = [(0, 1), (0, 2), (0, 3), (1, 2)] + [(i-1, i) for i in range(4, d)]
        b = [[int(i in label) for i in range(d)]
             for label in pairs*2 + [(3, 4, 5), (1, 2, 6, 7), ()]]
        delta = [[dot(x, y) for y in b] for x in b]
        assert sorted(zip(*pair_rows(delta, d))) == sorted(zip(*b))
        print("Recovered", d, "columns by triangle propagation")
    # Switch the eight edges of an eight-cycle, using doubled coordinates.
    switched = []
    for i, j in combinations(range(8), 2):
        x = [2*int(k in (i, j)) for k in range(8)]
        switched += [[1-v for v in x] if j-i in (1, 7) else x]*2
    delta = [[dot(x, y)//4 for y in switched] for x in switched]
    assert all(0 <= v <= 2 for row in delta for v in row)
    assert binary_rank(delta) == 8
    assert all(dot(x, y) == 8+48*(i == j)
               for i, x in enumerate(zip(*switched)) for j, y in enumerate(zip(*switched)))
    print("Binary rank eight on switched integral Gram matrix")
    cells = [(i, j) for i in range(3) for j in range(3)]
    rook = [[int((i == u) != (j == v)) for u, v in cells] for i, j in cells]
    for a, d, k, t in ((rook, 2, 4, 1), (golay(), 7, 22, 4)):
        n = len(a)
        recovered = decode([row[:-d] for row in a[:-d]], n, k, t)
        left = [row[:n-d] for row in a]
        pi = [left.index(row[:n-d]) for row in recovered]
        assert sorted(pi) == list(range(n))
        assert recovered == [[a[i][j] for j in pi] for i in pi]
        print("Recovered", n, "vertices from", n-d)
    assert not psd_bound([[0, 1], [1, 0]], 2)
    assert not psd_bound([[1, 0], [0, 1]], 1)
    assert psd_bound([[0, 0], [0, 1]], 1)


if __name__ == "__main__":
    if sys.argv[1:] == ["--control"]:
        control()
    else:
        print(json.dumps(decode(json.load(sys.stdin))))
