"""Cross-checks for ODD-BOUND.md, Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations

from check import bits, graph, line_check, pairs, union
from check_exact import lift
from check_odd_quotient import cycle, walks


def small_rows(h):
    rows = walks(h, 2)
    n = len(h)
    for i in range(n):
        for j in range(n):
            count = sum(rows[k % n] >> j & 1 for k in (i-1, i, i+1))
            assert count == 1 + (h[i] >> j & 1) + (n == 12 and i % 2 and j == (i+6) % n)


def spectrum(h):
    def polynomial(t):
        return (t+2)*(t*t-4) + 2*(1-F(t, 4))**2

    assert list(map(polynomial, (4, -3, 2, -1))) == [72, F(9, 8), F(1, 2), F(1, 8)]
    # The nonconstant factors annihilate the orthogonal complement of constants.
    for i in range(35):
        v = [35*int(i == j)-1 for j in range(35)]
        for t in (-3, 2, -1):
            v = [sum(v[k] for k in bits(row)) - t*y for row, y in zip(h, v)]
        assert not any(v)


def verify(h, adj, sizes, sharp=False):
    d = max(map(int.bit_count, adj))
    n = len(h)
    blocks = []
    for size in sizes:
        blocks.append(((1 << size)-1) << sum(sizes[:len(blocks)]))
    assert sum(sizes) == len(adj)
    rows = walks(h, 2)
    w = [F(sum(adj[x].bit_count() for x in bits(c)), d**3) for c in blocks]
    for i, c in enumerate(blocks):
        m = sum(w[j] for j in bits(h[i]))
        z = sum(w[j] for j in bits(rows[i])) - w[i]
        assert m <= 1 and z+w[i]/m <= 1
        if sharp:
            assert z+w[i]/m == 1 and w[i] == F(1, 16)
        allowed = union(blocks[j] for j in bits(h[i]))
        targets = union(blocks[k] for k in bits(rows[i]))
        for x in bits(c):
            assert not adj[x] & ~allowed
            # All pairs over the same fiber also lift in these examples.
            assert union(adj[y] for y in bits(adj[x])) == targets
            for j in bits(h[i]):
                mid = adj[x] & blocks[j]
                others = union(blocks[k] for k in bits(h[j]) if k != i)
                assert union(adj[y] & others for y in bits(mid)) == others
                if sharp:
                    assert mid.bit_count()*4 == d
                    assert sum((adj[y] & others).bit_count() for y in bits(mid)) == others.bit_count()
    if len(adj) < 1000:
        line_check(adj, 3)
    ratio = sum(w)/2
    assert ratio <= F(35, 32) and (ratio == F(35, 32)) == sharp
    print("Base, order, degree, ratio:", n, len(adj), d, ratio)


if __name__ == "__main__":
    triples = list(map(set, combinations(range(7), 3)))
    odd = graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j])))
    spectrum(odd)
    for h in (graph(7, cycle(7)), graph(12, cycle(12)+[(i, i+6) for i in (0, 2, 4)]), odd):
        if h != odd:
            small_rows(h)
        verify(h, h, [1]*len(h), h == odd)
        sizes = [1+i % 3 for i in range(len(h))]
        block = [range(sum(sizes[:i]), sum(sizes[:i+1])) for i in range(len(h))]
        expanded = graph(sum(sizes), ((x, y) for i, j in pairs(h)
                                      for x in block[i] for y in block[j]))
        verify(h, expanded, sizes)
    for k in (1, 2):
        verify(odd, lift(odd, 3, k), [9**k]*35, True)
