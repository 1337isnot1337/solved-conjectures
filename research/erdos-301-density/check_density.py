#!/usr/bin/env python3
"""Exact finite checks of the decompositions in the written proof."""

from fractions import Fraction
from math import gcd, lcm, prod


def ranks(values):
    """Find the maximum for every allowed subdomain, including all lengths."""
    scale = lcm(*values)
    weights = [scale // a for a in values]
    target = {w: 1 << i for i, w in enumerate(weights)}
    size = 1 << len(values)
    sums = [0] * size
    forbidden = set()
    for mask in range(1, size):
        bit = mask & -mask
        sums[mask] = sums[mask ^ bit] + weights[bit.bit_length() - 1]
        if mask != bit and sums[mask] in target:
            forbidden.add(mask | target[sums[mask]])
    best = [0] * size
    for mask in range(1, size):
        # If an edge is present, every admissible subset misses some vertex of it.
        edge = next((e for e in forbidden if mask & e == e), 0)
        if not edge:
            best[mask] = mask.bit_count()
            continue
        while edge:
            bit = edge & -edge
            best[mask] = max(best[mask], best[mask ^ bit])
            edge ^= bit
    return best


def divisor_bound(m):
    divs = [a for a in range(1, m + 1) if m % a == 0]
    best = ranks(divs)
    g = [best[(1 << i) - 1] for i in range(len(divs) + 1)]
    # The reciprocal sum of divisors is the inverse base density.
    total = sum(Fraction(g[i + 1] - g[i], a) for i, a in enumerate(divs))
    return total / sum(Fraction(1, a) for a in divs)


def check_layers(limit):
    numbers = range(1, limit + 1)
    best = ranks(numbers)
    f = [best[(1 << i) - 1] for i in range(limit + 1)]
    primes = [p for p in numbers if p > 1 and all(p % d for d in range(2, p))]
    previous_g = [0] + [1] * limit
    previous_F = list(range(limit + 1))
    drops = [Fraction(0)] * (limit + 1)
    for p in primes:
        smooth = sum(1 << (a - 1) for a in numbers
                     if all(a % q for q in primes if q > p))
        modulus = prod(q for q in primes if q <= p)
        rough = [b for b in numbers if gcd(b, modulus) == 1]
        density = prod(Fraction(q - 1, q) for q in primes if q <= p)
        g = [best[smooth & ((1 << i) - 1)] for i in range(limit + 1)]
        F, h = [0], [0]
        for n in numbers:
            F.append(sum(g[n // b] for b in rough))
            k, count = n, 0
            while k:
                count += previous_g[k]
                k //= p
            h.append(count - g[n])
            assert h[n] >= 0 and (n >= p or h[n] == 0)
            assert F[n] >= f[n] and (n > p or F[n] == f[n])
            assert previous_F[n] - F[n] == sum(h[n // b] for b in rough)
            drops[n] += density * h[n] / (n * (n + 1))
        previous_g, previous_F = g, F
    assert previous_F == f
    print("Cutoffs checked:", len(primes), "primes at", limit, "endpoints")
    print("All-length maxima:", *f[1:])
    print("B(%d) =" % limit, 1 - sum(drops[:limit]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_layers(16)
    for m in (12, 60):
        print("Divisor bound for", m, "=", divisor_bound(m))
