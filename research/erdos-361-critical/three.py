"""Exact checks for THREE.md. Run with Python 3 and assertions enabled."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, floor, gcd

from gaps import phi


def failures(d, m, multiple):
    """All aperiodic 3A missing a permitted target, up to unit scaling."""
    seen = set()
    for c in combinations(range(1, d), m-1):
        if c in seen or gcd(*c, d) > 1:
            continue
        for u in range(1, d):
            if gcd(d, u) == 1:
                seen.add(tuple(sorted(u*i % d for i in c)))
        triple = {0}
        for _ in range(3):
            triple = {(i+j) % d for i in triple for j in (0,)+c}
        if any(all((i+j) % d in triple for i in triple)
               for j in range(1, d) if d % j == 0):
            continue
        step = gcd(multiple, d)
        for t in range(step, d, step):
            if t not in triple:
                yield d, c, t


def groups():
    for v in range(2, 7):
        words = {(j+i*(v-1)) % 7 for j in (3, 4) for i in range(j+1)}
        assert words | {0, 1, v} == set(range(7))

    orders = set()
    for multiple, Q in [(12, F(5)), (60, F(31, 6))]:
        assert 3*8+2 >= 10*Q/2
        for s in range(1, 8):
            for d in range(3*s+2, ceil((s+2)*Q/2)):
                if multiple % d == 0:
                    continue
                assert 2*d >= (s+1)*Q
                assert d <= 3*(s+1) or (s, d) == (1, 7)
                orders.add((d, s+1))
                assert d not in (18, 23) or multiple == 60
    assert orders == {(5, 2), (7, 2), (8, 3), (9, 3), (11, 4),
                      (14, 5), (17, 6), (18, 6), (23, 8)}
    cases = set()
    for d, m in orders:
        if d not in (5, 7, 17, 23):
            cases.update(failures(d, m, 60 if d == 18 else 12))
    assert cases == {
        (8, (1, 5), 4), (8, (1, 7), 4),
        (11, (1, 2, 3), 10), (11, (1, 2, 10), 7),
        (14, (1, 2, 3, 13), 10), (14, (1, 4, 7, 11), 10),
        (14, (1, 6, 7, 13), 10), (18, (1, 5, 9, 13, 14), 12),
    }
    # For the two larger primes bound four-letter cost plus 2*lambda.
    for d, m in [(17, 6), (23, 8)]:
        for r in (F(6, 31), F(m+1, 2*d)):
            delta = F(m+1, 2)-d*r
            assert 0 <= delta < F(1, 2)
            for holes in (F(0), delta):
                assert 8*(m-d*r-holes)/m + 2*holes <= 12-42*r


# The following functions prepare integer tables for orders below 100.
ORDERS = [d for d in range(7, 100) if 60 % d]
PROPER = {d: [e for e in ORDERS if e < d and d % e == 0] for d in ORDERS}
PERIOD = {d: {p for p in range(1, d)
              if any(3 <= h <= p and h*((p+2)//h) <= p
                     for h in (d//e for e in PROPER[d]))}
          for d in ORDERS}


def multiples(v):
    """The table of floor(d*v), with integer products throughout."""
    n, m = v.numerator, v.denominator
    return [n*d//m for d in range(100)]


def bounds(x, a, y, mass, first):
    """Lower bounds on support size minus one in an obstructing quotient."""
    density = mass/(y-a)
    floors = multiples(2*mass/y)
    slope = min([2*mass/y - F(1, 50)]
                + [F(floors[d], d) for d in ORDERS if first <= d < 50])
    slope = max(slope, density)
    result = multiples(density)
    # The capacity test excludes p <= (2*d*mass+2*loss)/y - 2
    # unless a period is possible. Clear the common denominator once.
    loss = max(a, min(y, x-3)/2)
    u, v = 2*mass/y, 2*loss/y-2
    c, k = u.numerator*v.denominator, v.numerator*u.denominator
    denominator = u.denominator*v.denominator
    for d in ORDERS:
        paired = floors[d]-1
        for e in PROPER[d]:
            if e >= first:
                paired = min(paired, (d//e)*floors[e])
        p = max(result[d], paired)
        limit = (c*d+k)//denominator
        while p < d and p <= limit and p not in PERIOD[d]:
            p += 1
        result[d] = p
    return slope, result


def mixed(j, l, x, r, a, y, w):
    if not 0 < w < y-a:
        return False
    assert r >= F(1, 5) and j+l >= 4
    first = 8 if j == 2 and 7*w >= y-a else 7
    sa, p = bounds(x, a, F(1), r, first)
    sb, q = bounds(x, a, y, w, 7)
    if j*max(sa, sb)+l*sb <= 1+F(j+l-2, 100):
        return False
    for d in ORDERS:
        if d == 8 and q[d] >= 1:
            continue
        full = max(p[d], q[d], 2 if d in (8, 9) else 3)
        if j*full+l*q[d]+2 <= d:
            return False
    return True


def envelope(x, q):
    if q == 5:
        return (8-x)/20
    return max(1-x/4, (2-x/6)/7, x/20)


@lru_cache(None)
def upper(x, X, a, z, q):
    if z <= a:
        return F(0)
    other = min(z-a, max(z/2, z-(x-3)/2))/q
    size = min(z-a, max(phi(x, z), other))
    # A pair of repeated-sum endpoints. Either would suffice if it passes.
    if a:
        k = max(3, min(14, floor((x+X)/(z+a))))
        for t in (k, k+1):
            size = min(size, max(z-x/t, X/t-a))
    return size


def check(x, X, a, b, B, q):
    r = min(envelope(x, q), envelope(X, q))
    y = 1-b
    w = upper(x, X, a, y, q)
    v = upper(x, X, a, y-b, q)
    if B+3*w <= 3*r:
        return 'three'
    low = r-B/3
    for m in (1, 2):
        t = x-3+b-(m-1)*y
        if t < 0:
            continue
        loss = max(0, y-t) + min(v, upper(x, X, a, X-3-(m-1)*(1-B), q))
        if B+(3-m)*w+(m-1)*v+loss <= 3*r:
            return f'three plus {m}'
        if m == 1:
            low = max(low, (3*r-B-loss)/2)
    if q == 5 or r < F(1, 5):
        return None
    for j, l in [(2, 2), (1, 3), (1, 4)]:
        if (j+l*y <= x+b and j*r+(l-j)*low-l*v >= B
                and mixed(j, l, x, r, a, y, low)):
            return f'mixed {j},{l}'
    return None


def cover(q):
    counts = Counter()

    def rectangle(x, X, a, A, initial, depth=0):
        if initial:
            result = check(x, X, F(0), a, A, q)
        else:
            result = None
            for k in range(1, 17):
                if 10*k*A >= 7:
                    break
                result = check(x, X, a, k*a, k*A, q)
                if result:
                    break
        if result:
            counts[result] += 1
            return
        assert depth < 35, (x, X, a, A)
        if X-x > 3*(A-a):
            m = (x+X)/2
            rectangle(x, m, a, A, initial, depth+1)
            rectangle(m, X, a, A, initial, depth+1)
        else:
            m = (a+A)/2
            rectangle(x, X, a, m, initial, depth+1)
            rectangle(x, X, m, A, initial, depth+1)

    ends = [F(3), F(4)]
    if q == 7:
        ends = [F(3), F(60, 19), F(10, 3), F(18, 5), F(120, 31), F(4)]
    for x, X in zip(ends, ends[1:]):
        if q == 5:
            b, B = F(1, 5), F(3, 10)
        elif X <= F(10, 3):
            b, B = F(21, 50), F(23, 50)
        else:
            b, B = F(9, 25), F(21, 50)
        rectangle(x, X, b, B, True)
        rectangle(x, X, B-b, F(1, 2), False)
    upper.cache_clear()
    print(f"q={q}: {sum(counts.values())} rectangles", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    groups()
    print("Support checks passed")
    cover(5)
    cover(7)
