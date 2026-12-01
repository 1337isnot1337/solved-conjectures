"""Check rank lower bounds directly from the logarithmic coefficients at roots of unity."""

from fractions import Fraction
from itertools import product
from math import prod


def prime_powers(n):
    factors = []
    p = 2
    while p * p <= n:
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        if power > 1:
            factors.append((p, power))
        p += 1
    if n > 1:
        factors.append((n, n))
    return factors


def rank_mod(rows, modulus):
    pivots = {}
    for row in rows:
        for column, value in enumerate(row):
            if not value:
                continue
            if column not in pivots:
                inverse = pow(value, -1, modulus)
                pivots[column] = [entry * inverse % modulus for entry in row]
                break
            pivot = pivots[column]
            for j in range(column, len(row)):
                row[j] = (row[j] - value * pivot[j]) % modulus
    return len(pivots)


def check_level(level):
    modulus = 65537
    factors = prime_powers(level)
    functions = [(m, Fraction(a, level // m))
                 for m in range(1, level + 1) if level % m == 0
                 for a in range(level // m)]
    samples = [[Fraction(a, power) for a in range(power)] + [Fraction(1, p * power)]
               for p, power in factors]

    def rows():
        for local_angles in product(*samples):
            angle = sum(local_angles, Fraction())
            yield [pow(m * (phase + m * angle).denominator, -1, modulus)
                   for m, phase in functions]

    rank = rank_mod(rows(), modulus)
    expected = prod(power + 1 for _, power in factors)
    assert rank == expected, (level, rank, expected)
    return len(functions), rank


if __name__ == "__main__":
    for level in [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 25, 27, 30, 36, 60]:
        functions, rank = check_level(level)
        print(f"level {level:2}: {functions:3} functions, certified rank at least {rank}")
