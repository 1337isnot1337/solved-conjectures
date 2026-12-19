#!/usr/bin/env python3
"""Exact finite checks for the window identities and the divisor estimate."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def check_windows():
    """Compare squared sliding counts with the triangular kernel."""
    cases = 0
    for size in range(1, 9):
        for mask in range(1, 1 << size):
            points = [i + 1 for i in range(size) if mask >> i & 1]
            for length in range(1, size + 1):
                counts = [sum(u < m <= u + length for m in points)
                          for u in range(1 - length, size)]
                total = sum(z * z for z in counts)
                forward = sum(max(0, length - (n - m))
                              for m in points for n in points if m < n)
                assert total == len(points) * length + 2 * forward
                assert sum(counts) == length * len(points)
                assert total * (size + length) >= sum(counts) ** 2
                cases += 1
    return cases


def check_pairs():
    """Compare exact incoming collisions with the gcd bound in (7)."""
    # Upper and lower bands consist of fixed small primes. A separate,
    # larger prime finishes each multiplier in its factor-3/2 interval.
    choices = []
    n = 12
    for a, b, p in product([5, 7], [2, 3], [11, 13, 17, 19, 23, 29, 31, 37]):
        q = a * b * p
        ds = [d for d in range(1, n) if 2 * (1 << d) < 3 * q <= 3 * (1 << d)]
        assert len(ds) <= 1
        if ds:
            m = n - ds[0]
            image = {q * x for x in range(1, (1 << m) + 1)}
            assert max(image) <= 1 << n
            choices.append((m, a, b, p, q, image))

    kinds = Counter()
    for (m, a, b, p, q, s), (j, c, e, r, u, t) in product(choices, repeat=2):
        # Factors from the first, second and terminal bands match separately.
        g = gcd(q, u)
        assert g == gcd(a, c) * gcd(b, e) * gcd(p, r)
        pairs = len(s & t)
        assert pairs == min((1 << m) // (u // g), (1 << j) // (q // g))
        normalized = Q((1 << n) * pairs, (1 << (m + j)))
        assert normalized <= Q(9, 4) * g
        kinds[(a == c, b == e, p == r)] += 1
    assert len(kinds) == 8 and len({entry[0] for entry in choices}) >= 2
    return sum(kinds.values())


def factorization(n):
    factors = Counter()
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            n //= p
            factors[p] += 1
    if n > 1:
        factors[n] += 1
    return factors


def check_divisor_expansion():
    """Verify the prime-power expansion used in (13), prime by prime."""
    cases = 0
    factors = {e: factorization(e) for e in range(1, 513)}
    for lower, upper, cutoff in product([1, 8, 63, 101], [128, 256, 512], [2, 3, 5]):
        allowed = {d: fac for d, fac in factors.items() if d <= upper
                   and all(p > cutoff for p in fac)}
        from_d = Counter()
        from_e = Counter()
        for d, fac in allowed.items():
            if d > lower:
                for p, k in fac.items():
                    from_d[p] += Q(k, d * (1 << sum(fac.values())))
        for p in range(cutoff + 1, upper + 1):
            if factors[p] != {p: 1}:
                continue
            power, k = p, 1
            while power <= upper:
                for e, fac in allowed.items():
                    if lower < e * power <= upper:
                        from_e[p] += Q(1, e * power * (1 << (k + sum(fac.values()))))
                power *= p
                k += 1
        assert from_d == from_e
        cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this check with assertions enabled.")
    print("Triangular kernels", check_windows())
    print("Multiplier pairs", check_pairs())
    print("Weighted prime-power expansions", check_divisor_expansion())
