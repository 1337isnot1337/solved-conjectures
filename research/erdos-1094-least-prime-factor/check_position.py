"""Check the position-dependent divisor against binomial valuations directly."""

from math import comb, isqrt, lcm


def primes_through(k):
    return [p for p in range(2, k + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def position_divisor(k, r, primes):
    value = 1
    for p in primes:
        power = p
        while power <= k and r % power >= k % power:
            value *= p
            power *= p
    return value


def prime_valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


KNOWN = {(7, 3), (13, 4), (23, 5), (14, 4), (44, 8), (46, 10),
         (47, 10), (47, 11), (62, 6), (74, 10), (94, 10), (95, 10),
         (241, 16), (284, 28)}


def main():
    positions = 0
    checked = 0
    exceptions = set()
    primes = primes_through(600)
    for k in range(2, 101):
        small = [p for p in primes if p <= k]
        lcm_k = lcm(*range(1, k + 1))
        row = []
        for r in range(k):
            m = position_divisor(k, r, small)
            d = k * comb(k - 1, r)
            assert m % k == d % m == lcm_k % m == 0
            assert all(prime_valuation(d, p) == prime_valuation(m, p)
                       for p in small if p * p > k)
            for p in small:
                powers = []
                u = p
                while u <= k:
                    powers.append(u)
                    u *= p
                assert sum(r % u >= k % u for u in powers) == prime_valuation(d, p)
            row.append(m)
            positions += 1
        for n in range(2 * k, 601):
            coefficient = comb(n, k)
            if all(coefficient % p for p in primes if p <= max(k, n // k)):
                exceptions.add((n, k))
                assert row[n % k] % (n - n % k) == 0
            checked += 1
    assert exceptions == KNOWN
    print(f"{positions} position divisors and {checked} binomials checked; "
          f"{len(exceptions)} listed exceptions in the test rectangle.")


if __name__ == "__main__":
    main()
