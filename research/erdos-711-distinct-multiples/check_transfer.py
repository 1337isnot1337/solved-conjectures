"""Small exact checks of the two step changes in transfer.md.

Run with python3 check_transfer.py. The proof, including the asymptotic
prime count, is independent of this finite calculation.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import floor, isqrt, prod


def prime(p):
    return p > 1 and all(p % t for t in range(2, isqrt(p) + 1))


def check_offsets(rows, length, indices):
    """Test the CRT prescription against actual divisibility, including both ends."""
    modulus = prod(rows)
    start = sum(-b * (modulus // p) * pow(modulus // p, -1, p)
                for p, b in rows.items()) % modulus + modulus
    for p, b in rows.items():
        actual = [x for x in range(-1, length + 1) if (start + x) % p == 0]
        expected = [x for x in range(b - p, length + 1, p) if x >= -1]
        assert actual == expected
        assert {x for x in actual if 0 <= x < length} <= {b + j*p for j in range(indices)}


def check(n, steps, alpha, scale, length):
    u = {d: (alpha * d) % 1 for d in steps}
    for i, j in combinations(u.values(), 2):
        assert abs(i - j) >= Fraction(1, 2 * n)
    projected = {d: floor(scale * (2 + u[d])) for d in steps}
    assert len(set(projected.values())) == len(steps)
    images = defaultdict(set)
    rows = {}
    for i, d in enumerate(steps):
        p = projected[d]
        a = -d * (i % length)  # Every row passes through zero.
        b = floor(scale * ((alpha * a) % 1))
        assert 0 <= b < p and 4 * n <= p <= 12 * n
        if prime(p):
            rows[p] = b
        for j in range(length):
            x = a + j * d
            y = b + j * p
            images[x].add(y)
            # Reconstruct the allowed lifts using the original point alone.
            r = scale * ((alpha * x) % 1)
            assert any(0 <= r + scale * q - y < length for q in range(3 * length))
    assert max(map(len, images.values())) <= 3 * length**2
    check_offsets(rows, 4 * n * length, length)
    return len(rows)


def main():
    trials = primes = 0
    for n in range(2, 11):
        for denominator in (n, 2 * n):
            # All steps can be enormous and share an enormous common divisor.
            g = 10**60 + 39
            steps = [g * (denominator * i**2 + i) for i in range(1, n + 1)]
            for scale in (2 * n, 2 * n + Fraction(1, 3), 4 * n - Fraction(1, 7), 4 * n):
                for length in (1, 2, 5, 9):
                    primes += check(n, steps, Fraction(1, g * denominator), scale, length)
                    trials += 1
        for t in range(4 * n, 10 * n + 1):
            rows = {d + t: d - 1 for d in range(1, n + 1) if prime(d + t)}
            check_offsets(rows, 4 * n * 5, 5)
            original = {x for d in range(1, n + 1) for x in range(d - 1, 5 * n, d)}
            translated = {y for p, b in rows.items() for y in range(b, 4 * n * 5, p)}
            assert translated <= {x + j * t for x in original for j in range(5)}
    print(f"{trials} rotation trials, {primes} prime rows. Translation and CRT checks passed.")


if __name__ == "__main__":
    main()
