"""Certify g(k) < L_k on blocks of consecutive integers by a finite sieve."""
from bisect import bisect_right
from itertools import accumulate
from math import isqrt

LIMIT = 4_000_000
SCALE = 1 << 48


def primes_upto(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((n - p * p) // p + 1)
    return [p for p in range(n + 1) if sieve[p]]


def ceildiv(a, b):
    return (a + b - 1) // b


def prefix(values):
    return list(accumulate(values, initial=0))


primes = primes_upto(LIMIT)
inverse = prefix(ceildiv(SCALE, p) for p in primes)
squares = prefix(ceildiv(SCALE, p * p) for p in primes)
log_lo = prefix(p.bit_length() - 1 for p in primes)
log_hi = prefix((p - 1).bit_length() for p in primes)


def block(a, b, y, z):
    """Augment primes up to y. Omit primes in (z,a]. Bound every k in [a,b]."""
    if not (3 <= y < z < a <= b and z * 2 > b and y * y > 2 * b and 2 * (b-z+1) < z):
        return None
    i, j, m, n = (bisect_right(primes, x) for x in (y, z, a, b))
    H = log_lo[m] - log_lo[j] - log_hi[i]
    # Retained large primes have bad density at most b/p^2. Omitted primes
    # have bad density at most (b+1)/p - 1 from their two Lucas digits.
    bad = b * (squares[j] - squares[i] + squares[n] - squares[m])
    bad += (b + 1) * (inverse[m] - inverse[j]) - SCALE * (m - j)
    M = max(1, ceildiv(bad, SCALE))
    r = 6 * M - 1
    margin = H - 2 * r * b.bit_length() - 3 * M - 3
    return margin, M, H, y, z


def verify(start):
    a = start
    count = 0
    smallest_margin = None
    while a <= LIMIT:
        b = min(LIMIT, a + a // 200)
        result = block(a, b, a // 72, a - a // 16)
        if not result or result[0] < 0:
            raise ValueError((a, b, result))
        smallest_margin = result[0] if smallest_margin is None else min(smallest_margin, result[0])
        a = b + 1
        count += 1
    print(f'Checked {start} through {LIMIT} in {count} blocks. Minimum bit margin {smallest_margin}.')


if __name__ == '__main__':
    verify(100_000)
