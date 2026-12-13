"""Exact finite regression tests for GAP-TAIL.md. Python 3.10+."""

from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from random import Random


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def allowed(m, p, a, b, c):
    return (a and all(2*a*s % p not in (b, c) for s in range(2*m + 1))
            and all((b - c - 2*a*v) % p for v in range(-2*m, 2*m + 1)))


def polynomial(j, i, a, b, c):
    return (a*i*i, i*(b - a*i), i*(c - a*i))[j]


def construct(m, extra, p, coeff, bits):
    raw = []
    tags = []
    for label, bit in enumerate(bits):
        i, j = divmod(label, 3)
        r = polynomial(j, i, *coeff) % p
        raw.append(2*p*i + r + p*bit)
        tags.append(7*(i % 2) + (0, 1, 3)[j])
    n = 3*m + extra
    assert len(raw) == n
    A = [24*x + tag for x, tag in zip(raw, tags)]
    totals = [x+y for x, y in combinations_with_replacement(A, 2)]
    assert len(set(totals)) == n*(n+1)//2
    return A, sorted(totals), raw


def small_examples(counts):
    # Small modulus stress test. Only the guard and index ranges are needed.
    m, p = 1, 13
    for a, b, c in product(range(p), repeat=3):
        if allowed(m, p, a, b, c):
            counts["small coefficient triples"] += 1
            for e in range(3):
                for bits in product((0, 1), repeat=3*m + e):
                    construct(m, e, p, (a, b, c), bits)
                    counts["small Sidon sets"] += 1


def row_tests(m, p, coeff, counts):
    a, b, c = coeff
    for s in range(2*m - 1):
        depth = min(s+1, 2*m-1-s)
        for j, slope in ((1, 2*a*s-b), (2, 2*a*s-c)):
            seen = set()
            for i in range(max(0, s-m+1), min(m, s+1)):
                y = polynomial(0, i, *coeff) % p
                z = polynomial(j, s-i, *coeff) % p
                low = (y + z) % p
                assert low == (polynomial(j, s, *coeff) + slope*i) % p
                seen.add(low)
                hits = [y + z + p*(u+v) for u, v in product(range(2), repeat=2)]
                assert low + p in hits and low + 2*p in hits
                counts["lift pairs"] += 1
            assert len(seen) == depth
            counts["progressions"] += 1


def tails(m, extra, p, coeff, bits, counts):
    A, totals, raw = construct(m, extra, p, coeff, bits)
    projected = sorted({x+y for x, y in combinations_with_replacement(raw, 2)})
    assert {x // 24 for x in totals} == set(projected)
    assert len(A) == len(set(A))
    gaps = sorted(y-x for x, y in zip(totals, totals[1:]))
    # Compare the void counts from rectangles in the tail function with
    # a direct count of admissible start positions in the gaps.
    h = 1
    while h <= gaps[-1]:
        a = bisect_left(gaps, h)
        b = bisect_right(gaps, h)
        assert len(gaps)-a == sum(g >= h for g in gaps)
        assert sum(gaps[b:])-h*(len(gaps)-b) == sum(
            max(0, y-x-h) for x, y in zip(totals, totals[1:]))
        counts["dyadic tail checks"] += 1
        h *= 2
    counts["larger Sidon sets"] += 1


def norm(x, p):
    return min(x % p, -x % p)


def covering(p, h, M, slopes, counts):
    assert prime(p) and 64*p <= M*h and M < p
    for x in slopes:
        if any(M * norm(q*x, p) <= p for q in range(1, 8*p//h + 1)):
            counts["bad covering slopes"] += 1
            continue
        # For every start on the circle the minimum count is attained
        # just after some occupied position.
        for n in (M, 2*M - 1):
            marks = sorted(x*i % p for i in range(n))
            circle = marks + [z + p for z in marks]
            worst = min(bisect_right(circle, z+h) - j - 1
                        for j, z in enumerate(marks))
            assert 4*p*worst >= n*h
            counts["all-start covering checks"] += 1


def majorant(p, h, M, counts):
    # The modular identities require 2QT < p, allowing smaller test primes.
    Q, T = 8*p//h, 2*((p+M-1)//M)
    assert prime(p) and 2*Q*T < p
    f = [0]*p
    support = {}
    for x in range(1, p):
        values = [norm(q*x, p) for q in range(1, Q+1)]
        f[x] = 2*sum(max(0, T-y) for y in values)  # T times F
        if min(values)*M <= p:
            assert f[x] >= T
        if f[x]:
            support[x] = f[x]
    assert sum(f) == Q*(2*T*T-2*T)
    # Independently enumerate the common rational multiples in Section 4.
    total = 0
    for q, v in product(range(1, Q+1), repeat=2):
        g = gcd(q, v)
        a, b = q//g, v//g
        for w in range(1, 1+(T-1)//max(a, b)):
            total += 8*(T-a*w)*(T-b*w)
    assert sum(y*y for y in f) == total
    # Check the fourth moment identity for R by integer convolution.
    corr = Counter()
    conv = Counter()
    for x, fx in support.items():
        for y, fy in support.items():
            corr[(x-y) % p] += fx*fy
            conv[(x+y) % p] += fx*fy
    assert sum(corr.values()) == sum(f)**2
    assert sum(r*r for r in corr.values()) == sum(v*v for v in conv.values())
    assert corr[0] == total
    counts["majorant profiles"] += 1


def independence(counts):
    # Work before imposing the guard. Test all possible shared shifts.
    p = 17
    for D in range(p):
        E = {1, 3, 4, 7, 10, 11, 16}
        ok = {x for x in E if (x+D) % p in E}
        rows = (0, 1, 3, 6)
        data = [[(2*a*s - b) % p for s in rows]
                for a, b in product(range(p), repeat=2)]
        z = [sum(x in ok for x in vals) for vals in data]
        for i, j in combinations_with_replacement(range(len(rows)), 2):
            if i < j:
                assert len({(vals[i], vals[j]) for vals in data}) == p*p
        expectation = len(rows)*len(ok)  # p times the conditional mean
        assert sum(z) == p*expectation
        assert sum((p*v - expectation)**2 for v in z) == (
            p*p*len(rows)*len(ok)*(p-len(ok)))
        counts["conditional laws"] += 1


def main():
    counts = Counter()
    rng = Random(153)
    small_examples(counts)
    independence(counts)
    for p, h, M in ((641, 641, 64), (1021, 960, 128), (1031, 480, 192)):
        majorant(p, h, M, counts)
    for p, h, M in ((16411, 16384, 128), (65537, 32768, 256)):
        covering(p, h, M, [1, 2, p-1] + rng.sample(range(1, p), 200), counts)
    for m in (3, 7, 16, 31, 64, 127, 201):
        p = next(v for v in range(100*m+1, 200*m) if prime(v))
        while True:
            coeff = tuple(rng.randrange(p) for _ in range(3))
            if allowed(m, p, *coeff):
                break
        row_tests(m, p, coeff, counts)
        e = m % 3
        bits = [rng.randrange(2) for _ in range(3*m+e)]
        tails(m, e, p, coeff, bits, counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
