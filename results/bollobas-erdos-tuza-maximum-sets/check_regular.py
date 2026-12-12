"""Finite diagnostics for regular.md, with exact fractions and vertex masks."""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations
from math import ceil, log
from operator import and_, or_


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def edge(g, i, j):
    assert i != j and not g[i] & (1 << j)
    g[i] |= 1 << j
    g[j] |= 1 << i


def optima(g):
    best = 0
    maxima = set()

    def search(chosen, candidates):
        nonlocal best
        if chosen.bit_count() + candidates.bit_count() < best:
            return
        if not candidates:
            if chosen.bit_count() > best:
                best = chosen.bit_count()
                maxima.clear()
            maxima.add(chosen)
            return
        v = max(bits(candidates), key=lambda i: (g[i] & candidates).bit_count())
        candidates ^= 1 << v
        search(chosen | (1 << v), candidates & ~g[v])
        search(chosen, candidates)

    search(0, (1 << len(g)) - 1)
    return best, sorted(maxima)


def replay(g, selected, s):
    n = len(g)
    u = (1 << n) - 1
    record = 0
    while u.bit_count() > n * s:
        v = max(bits(u), key=lambda i: (g[i] & u).bit_count())
        u ^= 1 << v
        if selected & (1 << v):
            record |= 1 << v
            u &= ~g[v]
    return record, u | record


def potential(n, family, alpha, s, p):
    # The total weight of all tuples with a prescribed support of size j.
    weights = [F(1)]
    for j in range(1, n + 1):
        weights.append(j * weights[-1] / (2*n - j))
    eta = F(2*alpha, n) - s
    b = eta/2

    def w(x):
        assert b > 0
        return b/p * (b/x)**p if x > b else b/p + b - x

    data = {}
    for mask in range(1 << n):
        f = [a for a in family if mask & a == mask]
        if f:
            u, d = reduce(or_, f), reduce(and_, f)
            assert u.bit_count() + d.bit_count() >= 2*alpha
            data[mask] = u, d, F(u.bit_count(), n) - s
    drops = [F(0)] * n
    total = F(0)
    for mask, (u, d, x) in data.items():
        weight = weights[mask.bit_count()]
        total += weight
        for v in bits(d):
            drops[v] += weight
        if b > 0:
            children = sum(w(data[mask | (1 << v)][2]) for v in bits(u))
            assert w(x) <= F(d.bit_count(), n) + children/(2*n)
    assert total <= 2
    if b > 0:
        assert sum(drops)/n >= w(data[0][2]) >= b**(p+1)/p
    for v in range(n):
        survivors = [a for a in family if not a & (1 << v)]
        remaining = sum(weights[m.bit_count()] for m in data
                        if any(m & a == m for a in survivors))
        assert total - remaining == drops[v]
    return data, int(b > 0)


def small():
    graphs = positive = families = strict = supports = records = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            graphs += 1
            g = [0] * n
            for i in bits(code):
                edge(g, *pairs[i])
            deg = [x.bit_count() for x in g]
            lo, hi = min(deg), max(deg)
            alpha, sets = optima(g)
            if lo == 0:
                assert reduce(and_, sets)
                continue
            positive += 1
            s = F(hi, hi + lo)
            p = ceil(F(2*n, hi + lo))
            for u in range(1 << n):
                assert sum((g[i] & u).bit_count() for i in bits(u)) >= (
                    (hi+lo)*u.bit_count() - hi*n)
            for a in sets:
                record, container = replay(g, a, s)
                assert replay(g, record, s) == (record, container)
                assert a & container == a
                assert record.bit_count() <= 1 + ceil(n/lo * log(n))
                assert container.bit_count() <= s*n + record.bit_count()
                records += 1
            for sub in range(1, 1 << len(sets)):
                family = [sets[i] for i in bits(sub)]
                data, ok = potential(n, family, alpha, s, p)
                families += 1
                strict += ok
                supports += len(data)
                for mask, (u, _, _) in data.items():
                    for v in bits(u):
                        child = data[mask | (1 << v)][0]
                        assert child & u == child and not child & g[v]
    return graphs, positive, families, strict, supports, records


def complete(g, m):
    v = len(g)
    deg = [x.bit_count() for x in g]
    q, r = divmod(sum(deg), m)
    ell = m-v+q
    k, odd = divmod(ell, 2)
    u = m//2
    assert m >= v and m % 2 == r % 2 == 0 and 0 <= k < u-2
    out = g[:] + [0]*m
    ptr = 0
    for i, di in enumerate(deg):
        for j in range(di, m):
            edge(out, i, v + (ptr+j) % m)
        ptr += di
    perm = []
    while len(perm) < u:
        i = len(perm)
        perm.extend([i+1, i+2, i] if u-i == 3 else [i+1, i])
    assert sorted(perm) == list(range(u))
    pairs = [(i, u+j) for i, j in enumerate(perm)]
    relabel = {x: v+z for z, x in enumerate(y for pair in pairs for y in pair)}
    for i in range(m):
        for j in range(1, k+1):
            edge(out, relabel[i], relabel[(i+j) % m])
    if odd:
        for i in range(u):
            edge(out, relabel[i], relabel[i+u])
    for i, j in pairs[:r//2]:
        edge(out, relabel[i], relabel[j])
    assert all(row.bit_count() == m for row in out)
    for j in range(m):
        assert v - (out[v+j] & ((1 << v)-1)).bit_count() == q + (j < r)
    return out, (u % 2, odd, int(r > 0)), q+1 + m//(k+1)


def degrees():
    parity = set()
    count = separated = 0
    for v in range(18, 58):
        # Sparse bipartite graphs with varying degrees, not necessarily regular.
        for seed in range(5):
            g = [0]*v
            for i in range(v//2):
                for j in range(v//2, v):
                    if (i*7+j*3+i*j+seed) % 19 < 3 + seed:
                        edge(g, i, j)
            for m in range(v + v % 2, 2*v+1, 4):
                _, label, mixed = complete(g, m)
                parity.add(label)
                count += 1
                separated += mixed < v-v//2
    assert len(parity) == 8
    return count, len(parity), separated


def example():
    # Two disjoint 5-cycles with each vertex replaced by three independent copies.
    g = [0]*30
    for base in (0, 15):
        for i in range(15):
            for j in range(3):
                edge(g, base+i, base+(3*(i//3+1)+j) % 15)
    alpha, sets = optima(g)
    assert (alpha, len(sets)) == (12, 25)
    for size in (1, 2):
        for forbidden in combinations(range(30), size):
            mask = sum(1 << v for v in forbidden)
            assert any(not (mask & a) for a in sets)
    assert all(a & ((1 << 0) | (1 << 3) | (1 << 6)) for a in sets)
    cases = 0
    for m in range(30, 55, 2):
        extended, _, _ = complete(g, m)
        assert optima(extended) == (alpha, sets)
        cases += 1
    return cases, alpha, len(sets)


if __name__ == "__main__":
    assert __debug__
    print("graphs, positive minimum, families, strict, supports, records", *small())
    print("completions, parity patterns, separated", *degrees())
    print("direct enumerations, alpha, maximum sets", *example())
