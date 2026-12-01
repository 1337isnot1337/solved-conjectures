"""Verify the finite arithmetic certificates for the fixed-point obstruction."""

from math import isqrt


def primes_up_to(n):
    flag = bytearray([1]) * (n + 1)
    flag[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flag[p]:
            flag[p*p::p] = bytes((n - p*p)//p + 1)
    return [p for p in range(2, n+1) if flag[p]]


def factors(n, primes):
    factors = {}
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            n //= p
            factors[p] = factors.get(p, 0) + 1
    if n > 1:
        factors[n] = 1
    return factors


def verify(limit):
    primes = primes_up_to(limit + 1)
    passing = 0
    switches = 0
    for n in range(3, limit + 1):
        order = factors(n, primes)
        v = n*n+n+1
        polygon = factors(v, primes)
        divisors = (order.keys() | factors(n-1, primes).keys() | polygon.keys()) - {2}
        witnesses = {}
        for ell in sorted(divisors):
            for p, exponent in order.items():
                if p == ell or exponent != 1:
                    continue
                symbol = pow(p, (ell-1)//2, ell)
                if ell in polygon and p % 4 == 1:
                    complementary = pow(v//ell, (p-1)//2, p)
                    assert (symbol == ell-1) == (complementary == p-1)
                    switches += 1
                if symbol == ell-1:
                    witnesses[ell] = p
                    break
        passing += len(witnesses) == len(divisors)
        if n == 35:
            assert witnesses == {5: 7, 7: 5, 13: 5, 17: 5, 97: 5}
    print(f"Full certificates: {passing} orders from 3 through {limit}.")
    print(f"Complementary-divisor reciprocity checks: {switches}.")
    return passing


if __name__ == "__main__":
    assert verify(20_000) == 2498
