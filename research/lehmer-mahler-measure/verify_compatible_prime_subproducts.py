"""Check cyclotomic decomposition supports and the size of the proper-period section."""

from itertools import combinations
from math import gcd, isqrt, prod


def prime_divisors(number):
    factors = []
    candidate = 2
    while candidate * candidate <= number:
        if number % candidate == 0:
            factors.append(candidate)
            while number % candidate == 0:
                number //= candidate
        candidate += 1
    if number > 1:
        factors.append(number)
    return factors


def multiplicative_order(value, modulus, group_order):
    order = group_order
    for prime in prime_divisors(group_order):
        while order % prime == 0 and pow(value, order // prime, modulus) == 1:
            order //= prime
    return order


def rotation(primes, characteristic):
    """Return the theoretical component action in one local decomposition group."""
    if characteristic in primes:
        return "inertia", tuple(-1 if p == characteristic else 1 for p in primes)
    modulus = prod(primes)
    if characteristic % modulus in (1, modulus - 1):
        return "scalar", ()
    group_order = prod(p - 1 for p in primes)
    order = multiplicative_order(characteristic, modulus, group_order)
    real_order = order
    if order % 2 == 0 and pow(characteristic, order // 2, modulus) == modulus - 1:
        real_order //= 2
    if real_order % 2 == 0:
        kind, exponent = "signs", real_order // 2
    else:
        kind, exponent = "odd", order // prime_divisors(real_order)[0]
    return kind, tuple(pow(characteristic, exponent, p) for p in primes)


def fibonacci_pair(index):
    """Fast doubling for the two consecutive Fibonacci numbers F_n and F_(n+1)."""
    if index == 0:
        return 0, 1
    a, b = fibonacci_pair(index // 2)
    even, odd = a * (2 * b - a), a * a + b * b
    if index % 2:
        return odd, even + odd
    return even, odd


def quadratic_cyclic_norm(period):
    # H=X²−3X+1 has roots the square of the golden ratio and its inverse.
    f, next_f = fibonacci_pair(2 * period)
    return 2 * next_f - f - 2


def divide_monic(dividend, divisor):
    """Exact division of integer polynomials with ascending coefficients."""
    remainder = list(dividend)
    quotient = [0] * (len(dividend) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = remainder[i + len(divisor) - 1]
        for j, coefficient in enumerate(divisor):
            remainder[i + j] -= quotient[i] * coefficient
    assert not any(remainder)
    return quotient


def verify_proper_period_groups():
    cyclotomics = {}
    checks = 0
    for n in range(1, 37):
        cycle = [-1] + [0] * (n - 1) + [1]
        primitive = cycle
        for d, polynomial in cyclotomics.items():
            if n % d == 0:
                primitive = divide_monic(primitive, polynomial)
        cyclotomics[n] = primitive
        proper = divide_monic(cycle, primitive)
        for modulus in range(2, 13):
            words_by_period = {n // p: set() for p in prime_divisors(n)}
            killed_by_proper = set()
            for x in range(modulus):
                for y in range(modulus):
                    # Two consecutive entries determine an H-color everywhere.
                    word = [x, y]
                    while len(word) < n + 2:
                        word.append((3 * word[-1] - word[-2]) % modulus)
                    if word[n:n + 2] != [x, y]:
                        continue
                    for d, group in words_by_period.items():
                        if word[d:d + 2] == [x, y]:
                            group.add((x, y))
                    if all(sum(c * word[i + j] for j, c in enumerate(proper)) % modulus == 0
                           for i in (0, 1)):
                        killed_by_proper.add((x, y))
            generated = {(0, 0)}
            for group in words_by_period.values():
                generated = {((x + a) % modulus, (y + b) % modulus)
                             for x, y in generated for a, b in group}
            assert generated == killed_by_proper, (n, modulus)
            checks += 1
    print(f"Exact proper-period groups matched on {checks} cycle and alphabet pairs.")


def verify():
    primes = (3, 7, 11, 23, 47, 59, 83)
    assert all(gcd(p - 1, q - 1) == 2 for p, q in combinations(primes, 2))
    assert all(p % 4 == 3 for p in primes)
    characteristics = [
        p for p in range(2, 150) if all(p % k for k in range(2, isqrt(p) + 1))
    ]
    counts = dict(scalar=0, inertia=0, signs=0, odd=0)
    for size in range(2, len(primes) + 1):
        for subset in combinations(primes, size):
            n = prod(subset)
            for q in characteristics:
                kind, action = rotation(subset, q)
                counts[kind] += 1
                if kind == "scalar":
                    assert q % n in (1, n - 1)
                    continue
                positive = [r % p != 1 for r, p in zip(action, subset)]
                negative = [r % p != p - 1 for r, p in zip(action, subset)]
                assert 0 < min(sum(positive), sum(negative)) <= size // 2
                if kind in ("inertia", "odd"):
                    assert sum(positive) == 1
    assert all(counts.values())
    verify_proper_period_groups()

    # Compute primitive norms from all proper divisors by exact Möbius inversion.
    chosen = (47, 59, 83)
    primitive = {1: quadratic_cyclic_norm(1)}
    for size in range(1, len(chosen) + 1):
        for subset in combinations(chosen, size):
            period = prod(subset)
            proper = prod(v for k, v in primitive.items() if period % k == 0)
            full = quadratic_cyclic_norm(period)
            assert full % proper == 0
            primitive[period] = full // proper
    period = prod(chosen)
    full = quadratic_cyclic_norm(period)
    proper = full // primitive[period]
    assert 1 < proper and proper**10 < full
    print("Decomposition counts:", counts)
    print(f"At period {period} the proper-section logarithm is below one tenth of the full one.")


if __name__ == "__main__":
    verify()
