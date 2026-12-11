"""Independent finite checks of the cyclic covers and the lifting step."""

from itertools import product
from math import isqrt


def prime_after(n):
    n += 1
    while any(n % p == 0 for p in range(2, isqrt(n) + 1)):
        n += 1
    return n


def parameters(t, h, q):
    v = h - 2 * t
    M = 7 * t * t + 4 * t
    L = (q + v - 1) // v + 2
    B = ((-7 * t * q) // M) % q
    assert (v - 1) * L < q - 1 <= v * L
    assert L < B < q
    return L, B


def cover(t, h, q):
    # Compute the exact union of the admissible arcs, independently
    # of the reduction algorithm. Split arcs that cross zero.
    L, B = parameters(t, h, q)
    arcs = []
    for j in range(2 * t + 1):
        start = j * B % q
        stop = start + (5 * t - j) * L
        arcs.append((start, min(stop, q - 1)))
        if stop >= q:
            arcs.append((0, stop - q))
    end = -1
    for a, b in sorted(arcs):
        assert a <= end + 1
        end = max(end, b)
    assert end >= q - 1


def test_covers():
    small = big = orders = 0
    for t in range(1, 81):
        M = 7 * t * t + 4 * t
        # Check every point of the L-shaped representative set.
        shape = [(i, j) for i, j in product(range(4 * t), range(2 * t + 1))
                 if i < 3 * t or j <= t]
        assert all(i + j < 5 * t for i, j in shape)
        assert len({(i - 7 * t * j) % M for i, j in shape}) == len(shape) == M
        small += M
        for h in range(max(7, 7 * (t - 1) ** 2 + 6 * (t - 1) + 1),
                       M + 2 * t + 1):
            assert 7 * t <= h <= 7 * t * t + 6 * t
            assert (7 * t - 4) ** 2 < 7 * h + 9 <= (7 * t + 3) ** 2
            orders += 1
        for h in sorted({7 * t, (9 * t + M) // 2, M + 2 * t}):
            v = h - 2 * t
            for k in (4, 7):
                q = prime_after(k * v * v)
                cover(t, h, q)
                big += 1
    print(f"{small} small residues, {big} large-prime instances, {orders} orders")


def test_two_coordinates():
    # The two possible active primes are handled separately.
    h, t = 13, 1
    v, d = h - 2 * t, 5 * t
    moduli = (401, 421)
    count = 0
    for q, p in (moduli, moduli[::-1]):
        L, B = parameters(t, h, q)
        old_L, _ = parameters(t, h, p)
        mark = B * p * pow(p, -1, q) % (p * q)
        witnesses = {}
        for j in range(2 * t + 1):
            for s in range((d - j) * L + 1):
                witnesses[(j * B + s) % q] = (j, s)
        assert len(witnesses) == q
        for r in range(p * q):
            j, s = witnesses[r % q]
            z = (r - j * mark) % p
            assert 0 <= s <= (d - j) * L
            assert 0 <= z <= (h - j) * old_L
            assert (j * mark + s - r) % q == 0
            assert (j * mark + z - r) % p == 0
            assert v * old_L >= p - 1 and v * L >= q - 1
            count += 1
    print(f"{count} product residues with one active mark")


def test_lift():
    h, t, R, m = 9, 1, 69, 17
    # The old interval {0,1,2,3} covers mod 17 with h terms.
    v = h - 2 * t
    q = prime_after(h * (R + h * m) * v)
    L, _ = parameters(t, h, q)
    assert L > h * (R + h * m)
    # One full joint period, including the endpoint L.
    for n in range(L, L + q * m):
        y = L + (n - L) % q
        a = [min(3, max(0, n % m - 3 * i)) for i in range(h)]
        a[0] -= n - y
        u = [y // h - (y // h - ai) % m for ai in a[:-1]]
        u.append(y - sum(u))
        u[0] += n - y
        assert sum(u) == n
        assert all(z > R and z % q <= L and z % m <= 3 for z in u)
    print(f"{m * q} consecutive lifts across the cutoff")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test_covers()
    test_two_coordinates()
    test_lift()
