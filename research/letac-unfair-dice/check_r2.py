"""Cross-check the written proof. Standard Python 3.12+, without -O."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def algebra():
    # Spot checks are made on a grid. The proof gives the universal arguments.
    r = Q(44, 125)
    assert 2 * (1 - r) * (1 - r + r*r) > 1 and 3*r - r**3 > 1
    assert 1 - 3*Q(2, 5) + 2*Q(2, 5)**2 * Q(3, 5) < 0
    assert Q(32, 7)**2 > 18
    grid = [Q(j, 19) for j in range(1, 19)]
    for a, b in product(grid, repeat=2):
        m = 1 - a*b
        c = 1 - a
        d = 1 - 2*a*b
        h = 1 - b + b*b
        t = (1 - 2*a)/d
        k = (1 - b)/d
        assert 2*c*(1 - a*c) - 1 + a*a == c*c*(1 - 2*a)
        assert 1 - a*c - m*m == a*(2*b - a*b*b - c)
        assert h - m*m == b*(2*a + b - 1 - a*a*b)
        assert m*h - c == (1-b)*(a*(1+b*b)-b)
        assert m*d - 1 + b == b*(1 - 3*a + 2*a*a*b)
        assert 1 - k == t*b
        assert 1 - b - m*(1-2*t*b) == b*(1 - 3*a + 2*a*a*b)/d
        if a+b == 1:
            assert 1-b*m-m*m == b*(a-b*m)
            assert b-m*m == a*(b*m-a)
        # Reconstruct both original products and the third cross sum.
        for w in (Q(1), m):
            s = (w-b)/d
            p = m/w
            q = (1 - a*s)/w
            assert p*w + a*b == q*w + a*s == p*s + q*b == 1
    print("Algebra checked on", len(grid)**2, "rational pairs")


def multiply(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return out


def paths():
    # Form (1-z)^2 (w_m + w_n + 2z w_m w_n - 1) by convolution.
    count = 0
    for m, n in combinations(range(1, 51), 2):
        a, b = [1]*(m+1), [1]*(n+1)
        c = [-1] + [2*q for q in multiply(a, b)]
        for poly in (a, b):
            for i in range(len(poly)):
                c[i] += poly[i]
        w = multiply([1, -2, 1], c)
        sparse = [1, 2, -1] + [0]*(m+n) + [2]
        for j in (m, n):
            sparse[j+1] -= 1
            sparse[j+2] -= 1
        assert sparse == w
        assert sum(x*x for x in w) == 14 + 2*(m == 1) + 2*(n == m+1)
        count += 1
    print("Path polynomials checked for", count, "pairs of lengths")


def differences():
    # Exhaust ordered supports in [0,7] containing zero. For every difference
    # triple try all six roles. Decode (p,k) by its cross sum and difference.
    sets = [[0] + [j+1 for j in range(7) if mask >> j & 1]
            for mask in range(1 << 7)]
    eligible = triples = decoded = 0
    for s, t in product(sets, repeat=2):
        plus, minus = defaultdict(list), defaultdict(list)
        for i, j in product(s, t):
            plus[i+j].append((i, j))
            minus[i-j].append((i, j))
        if max(map(len, plus.values())) > 2 or max(map(len, minus.values())) > 3:
            continue
        eligible += 1
        used = set()
        for fibre in minus.values():
            if len(fibre) != 3:
                continue
            triples += 1
            for (i, h), (p, j), (q, k) in permutations(fibre):
                assert (p, k) not in used
                used.add((p, k))
                cross = set(plus[p+k]) - {(p, k)}
                assert cross == {(q, j)}
                assert set(minus[p-j]) - {(p, j), (q, k)} == {(i, h)}
                assert i+j == p+h and i+k == q+h
                decoded += 1
    assert decoded == 6*triples > 0
    print("Supports meeting both bounds:", eligible)
    print("Difference triples:", triples, "ordered assignments decoded:", decoded)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    algebra()
    paths()
    differences()
