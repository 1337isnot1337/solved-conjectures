"""Finite checks for two lemmas used in the partial results for Erdős #1108."""

from math import factorial, gcd, isqrt, prod


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % j for j in range(2, isqrt(n) + 1))
    ]


def check_remainders():
    trials = 0
    for p in primes_through(151):
        for t in range(3, min(9, p)):
            for a in range(2, min(8, p)):
                m = a * p - t
                # Pair each remainder with its actual normalized prefix sum.
                pairs = [(1, 1)]
                term = 1
                remainder = 1
                for j in range(1, t):
                    term *= m + j
                    remainder *= j - t
                    pairs += [(x + term, y + remainder) for x, y in pairs]
                # A later selected factorial vanishes in the quotient modulo p.
                suffix = term * (m + t) * (m + t + 1)
                for value, expected in pairs:
                    assert expected and (value + suffix - expected) % p == 0
                    if p > 3 * factorial(t - 1):
                        assert (value + suffix) % p != 0
                        assert m // p == a - 1 and m < p * p
                    trials += 1
    return trials


def check_prime_predecessors():
    primes = set(primes_through(22))
    # Start from 1!, then give each unrestricted digit both choices.
    sums = {1}
    for n in range(2, 22):
        term = factorial(n)
        if n + 1 in primes:
            sums = {s + term if s % (n + 1) == 0 else s for s in sums}
        else:
            sums |= {s + term for s in sums}
    assert len(sums) == 8192
    modulus = prod(primes)
    assert all(gcd(s, modulus) == 1 for s in sums)
    return len(sums)


if __name__ == "__main__":
    print(f"Local remainder identities checked: {check_remainders()}")
    print(f"Distinct completions coprime to 22!: {check_prime_predecessors()}")
