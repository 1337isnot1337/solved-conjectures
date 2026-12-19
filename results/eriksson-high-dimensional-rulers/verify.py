"""Exact finite cross-checks for the proof. Run with Python 3."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, isqrt


def box(n, d):
    return product(range(n + 1), repeat=d)


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def grid(n, h, d):
    left = set(range(h))
    ends = left | {n - i for i in left}
    points = set(range(0, n + 1, h)) | {n}
    return set(product(left, *([ends] * (d - 1)))) | set(product(points, repeat=d))


def check_grids():
    count = 0
    for d, limit in enumerate((20, 10, 6, 3), 1):
        for n in range(1, limit + 1):
            for h in range(1, n + 1):
                marks = grid(n, h, d)
                assert marks <= set(box(n, d))
                assert len(marks) <= 2 ** (d - 1) * h**d + (n // h + 2) ** d
                assert len({minus(x, y) for x in marks for y in marks}) == (2*n + 1)**d
                count += 1
    return count


def check_triangles():
    count = 0
    for d, limit in enumerate((9, 3, 1), 1):
        for n in range(1, limit + 1):
            # Each pair of opposite extreme lags forces both of its corners.
            corners = set(product((0, n), repeat=d))
            optional = sorted(set(box(n, d)) - corners)
            q = (2*n + 1)**d
            for mask in range(1 << len(optional)):
                a = sorted(corners | {x for i, x in enumerate(optional) if mask >> i & 1})
                m = len(a)
                edges = {}
                for i, x in enumerate(a):
                    for y in a[:i]:
                        edges[minus(x, y)] = (x, y)
                if 2 * len(edges) + 1 != q:
                    continue
                adj = {x: set() for x in a}
                adj[a[0]].add(a[0])
                for x, y in edges.values():
                    adj[x].add(y)
                    adj[y].add(x)
                assert sum(map(len, adj.values())) == q
                lags = Counter(minus(x, y) for x in a for y in adj[x]
                               for z in adj[x] & adj[y])
                t = lags.total()
                assert 1 <= t and max(lags.values()) <= m
                assert t >= 2 * sum(len(v)**2 for v in adj.values()) - m*q
                assert 2*q*m <= m**3 + 2*t
                count += 1
    return count


def check_digits():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for p in primes:
        m = p * (p - 1)
        g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
        pairs = {(i, pow(g, i, p)) for i in range(p - 1)}
        pairs.update((i, 0) for (i,) in grid(p-2, isqrt(p-2), 1))
        pairs.update((0, i) for (i,) in grid(p-1, isqrt(p-1), 1))
        digits = {k for k in range(m) if (k % (p-1), k % p) in pairs}
        assert len(digits) == len(pairs)
        assert len({(x - y) % m for x in digits for y in digits}) == m
        n = 7
        lifted = {m*s + x for (s,) in grid(n, 2, 1) for x in digits}
        assert min(lifted) == 0 and max(lifted) < (n + 1)*m
        assert set(range(-m*n, m*n+1)) <= {x-y for x in lifted for y in lifted}
    return len(primes)


def check_contour():
    """Bound the elementary functions in the planar proof by rational series."""
    q = Fraction
    tail = q(5**31, factorial(31)) / (1 - q(5, 32))

    def series(x, odd=0, hyperbolic=False):
        assert 0 <= x <= 5
        sign = 1 if hyperbolic else -1
        return sum(sign**(j//2) * x**j / factorial(j) for j in range(odd, 31, 2))

    k, delta = q("0.2172"), q("0.0028")
    theta = q("4.5")
    assert series(theta, odd=1) + tail < -theta*k
    for x, low in [(q("0.4"), q("1.2")), (q(1), q("1.2")), (q("0.25"), q(9,16))]:
        assert 1 - series(theta*x) - tail > low
    height = q("4.8")
    ch = series(height, hyperbolic=True)
    assert 60 + tail < ch < 61 - tail
    assert series(q("3.36"), hyperbolic=True) + tail < 15
    assert series(q(1), odd=1, hyperbolic=True) + tail < 2
    assert sum(height**j / factorial(j) for j in range(31)) > 100
    assert (18**2 + 4*height**2)/15 < 28
    assert 16**2 + height**2 < 280
    assert 67*delta < min(k, q(118,280) - k)
    assert max(q(4,25) + 19*delta, q(1,9) + 37*delta) < k


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_contour()
    a = Fraction(1, 5)
    assert a**4 / (96 * (a*a + 128)) == Fraction(1, 7682400)
    assert (1 - Fraction(1, 4))**2 >= 2 * Fraction(1, 4)
    print(f"{check_grids()} grids, {check_triangles()} representative graphs, "
          f"{check_digits()} cyclic digit sets and lifts, rational constants OK")
