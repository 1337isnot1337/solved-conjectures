#!/usr/bin/env python3
"""Finite checks for the three-point transversal argument. Run with Python 3."""
from itertools import combinations, product
from math import comb, gcd


def overlap_checks():
    """Four responses on three vertices, including repeated and empty responses."""
    count = 0
    for responses in product(range(8), repeat=4):
        union = common = 0
        hits = [sum(b >> i & 1 for b in responses) for i in range(3)]
        for b in responses:
            common = max(common, (union & b).bit_count())
            union |= b
        twice = sum(1 << i for i, h in enumerate(hits) if h >= 2)
        assert sum(h for h in hits if h >= 2) <= 8 * common
        # At m = 4 both frequency thresholds are one half.
        for trace in range(1, 7):
            if all(t & trace for t in responses):
                assert twice & trace
        count += 1
    return count


def trace_checks():
    """For nine responses the low and high frequency thresholds are distinct."""
    count = 0
    for x in range(512):
        for y in range(512):
            if x | y != 511:
                continue
            count += 1
            def kept(a):
                h = a.bit_count()
                return 511 if h >= 6 else a if h >= 3 else 0
            assert kept(x) | kept(y) == 511
    return count


def record_checks():
    """Check the two moment inequalities and joint union estimate in integers."""
    n = 5
    pairs = [sum(1 << i for i in pair) for pair in combinations(range(n), 2)]
    count = 0
    for mask in range(1 << len(pairs)):
        graph = [e for j, e in enumerate(pairs) if (mask >> j) & 1]
        deg = [sum(e >> i & 1 for e in graph) for i in range(n)]
        for s in (2, 3, 4, 5):
            samples = [a for a in range(1 << n) if a.bit_count() == s]
            w = [comb(n-i, s-i) if i <= s else 0 for i in range(5)]
            seen = sum(any(a & e == e for e in graph) for a in samples)
            for cap in (1, 2, 3):
                sparse = [e for e in graph if all(deg[i] <= cap for i in range(n) if e >> i & 1)]
                e = len(sparse)
                second = sum(sum(a & f == f for f in sparse)**2 for a in samples)
                assert second <= e*w[2] + 2*e*cap*w[3] + e*e*w[4]
                assert w[4]*w[0] <= w[2]*w[2]
                assert seen * second >= (e*w[2])**2
                for high in range(cap+1, n+1):
                    centers = [i for i in range(n) if deg[i] >= high]
                    h = len(centers)
                    single = sum(w[1] - comb(n-1-deg[i], s-1) for i in centers)
                    lower = single + e*w[2] - comb(h, 2)*w[2] - h*e*w[3]
                    lower -= e*cap*w[3] + comb(e, 2)*w[4]
                    assert seen >= lower
                    count += 1
    return count


def array_checks():
    """Test interpolation on triples of columns and all fixed-label pairs."""
    tested = 0
    for columns, r in [(3, 9), (4, 25), (5, 25), (5, 35), (6, 49)]:
        assert all(gcd(j, r) == 1 for j in range(1, columns))
        x = range(columns)
        # A common additive shift of all heights corresponds to the
        # constant coefficient. Check the two differences instead.
        for a, b, c in combinations(x, 3):
            images = {(((b-a)*((b+a)*g+j)) % r, ((c-a)*((c+a)*g+j)) % r)
                      for g, j in product(range(r), repeat=2)}
            assert len(images) == r*r
            tested += 1
        for a, b in combinations(x, 2):
            for g in range(r):
                assert len({(b-a)*((b+a)*g+j) % r for j in range(r)}) == r
                tested += 1
    return tested


def costs():
    count = 0
    n = 256
    for beta in range(n+1):
        c = n-beta
        for t in range(c+1):
            d = c-t
            four_f = 4*t*d if 2*t >= c else c*c
            scaled = 16*beta**3 + 48*beta**2*d + 4*beta*d*d
            scaled += 27*(beta+t)*four_f
            assert scaled <= 16*n**3
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the assertions")
    print("Overlap configurations", overlap_checks())
    print("Trace signatures", trace_checks())
    print("Sampling and degree choices", record_checks())
    print("Interpolation checks", array_checks())
    print("Budget grid", costs())
