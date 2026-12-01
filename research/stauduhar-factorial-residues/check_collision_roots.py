"""Check the finite-field certificate and collision bookkeeping independently."""

from math import isqrt


def primes(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def binary_remainder(a, b):
    """Polynomial remainder over F_2 with coefficients stored as bits."""
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def binary_gcd(a, b):
    while b:
        a, b = b, binary_remainder(a, b)
    return a


def check_frobenius_degrees():
    tested = 0
    for q in primes(500):
        if q == 2:
            continue
        polynomial = 1
        for j in range(1, q + 1):
            polynomial = (polynomial << 1) ^ (polynomial if j % 2 else 0)
        polynomial ^= 1
        derivative = sum((1 << (i - 1)) for i in range(1, q + 1, 2)
                         if polynomial & (1 << i))
        assert binary_gcd(polynomial, derivative) == 1
        assert binary_gcd(polynomial, 0b110) == 1  # T² + T
        # T^8 - T contains all irreducibles of degrees one and three.
        cubic_part = binary_gcd(polynomial, (1 << 8) | (1 << 1))
        assert cubic_part.bit_length() - 1 == (3 if q % 14 in (3, 11) else 0)
        tested += 1
    return tested


def check_repeat_positions():
    degree_set = primes(31)
    tested = 0
    shared = 0
    for p in primes(1000):
        if p <= 31:
            continue
        factorials = [1]
        for n in range(1, p):
            factorials.append((n * factorials[-1]) % p)
        distinct_starts = set()
        roots = 0
        for n in range(p):
            product = 1
            for q in range(1, 32):
                product = (product * (n + q)) % p
                if q not in degree_set:
                    continue
                is_root = product == 1
                is_collision = n + q < p and factorials[n] == factorials[n + q]
                assert is_root == is_collision
                if is_root:
                    roots += 1
                    distinct_starts.add(n)
        deficit = p - len(set(factorials[1:]))
        assert len(distinct_starts) <= deficit
        shared += roots > len(distinct_starts)
        tested += 1
    return tested, shared


if __name__ == "__main__":
    print("Squarefree reductions and cubic factors:", check_frobenius_degrees(), "degrees")
    count, shared = check_repeat_positions()
    print("Repeat-position identity:", count, "primes;", shared, "with shared starts")
