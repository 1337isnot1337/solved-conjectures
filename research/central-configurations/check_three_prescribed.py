"""Finite arithmetic cross-checks for the three-mass criterion, not a proof."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, prod


def is_square(q):
    return (isqrt(q.numerator) ** 2 == q.numerator
            and isqrt(q.denominator) ** 2 == q.denominator)


def triangle_exclusions(masses):
    for i, j, k in permutations(masses):
        # Equal to zero if some reciprocal square root is the sum
        # of the other two. Squaring tests either choice of sign.
        if (i * j - k * (i + j)) ** 2 == 4 * i * j * k**2:
            return False
        if k**2 * (i + j) ** 4 == (i * j) ** 3:
            return False
    return True


def square_class_test(masses):
    i, j, k = masses
    return all(not is_square(q) for q in (i / j, i / k, j / k, (i + j) / k))


def criterion(masses, n):
    a, b, c = masses
    ratios = {a / c, b / c, (a + b) / c}
    for p, q in product(range(1 - n, n), repeat=2):
        if abs(p + q) < n and (a / c) ** (2 * p) * (b / c) ** (2 * q) in ratios:
            return False
    return triangle_exclusions(masses)


def check_signed_products(masses):
    # Overcount all simple cycles on five labels by assigning independent
    # signs to ordinary edges. Retain just sign balance and free incidence
    # balance. The signed metric product has to lose both free factors.
    n = 5
    all_masses = masses + (Fraction(11), Fraction(13))
    edges = list(combinations(range(n), 2))
    count = 0
    for signs in product((-1, 0, 1), repeat=len(edges)):
        if sum(signs) or not any(signs):
            continue
        exponents = [0] * n
        for (i, j), sign in zip(edges, signs):
            exponents[i] += sign
            exponents[j] += sign
        if any(exponents[3:]):
            continue
        assert sum(exponents[:3]) == 0
        assert all(abs(x) < n for x in exponents)
        weight = Fraction(17)
        direct = prod((all_masses[i] * all_masses[j] / (sign * weight)) ** (2 * sign)
                      for (i, j), sign in zip(edges, signs) if sign)
        reduced = prod(m ** (2 * e) for m, e in zip(masses, exponents[:3]))
        assert direct == reduced
        a, b, c = masses
        for mu in (a, b, a + b):
            auxiliary = (-weight / mu) / (weight / c)
            assert abs(direct * auxiliary) != 1
        count += 1
    assert count > 0
    return count


def main():
    first = tuple(map(Fraction, (2, 3, 7)))
    second = tuple(map(Fraction, (1, 1, 3)))
    assert square_class_test(first)
    assert not square_class_test(second)
    assert not triangle_exclusions(tuple(map(Fraction, (4, 4, 1))))
    assert not triangle_exclusions((Fraction(1), Fraction(4), Fraction(8, 25)))
    assert not criterion((Fraction(1),) * 3, 5)
    for masses in (first, second):
        assert all(criterion(masses, n) for n in (3, 4, 5, 6, 10, 20))
        count = check_signed_products(masses)
        print(f"{tuple(map(int, masses))} passed {count} balanced signed products")
    for triple in product(range(1, 10), repeat=3):
        masses = tuple(map(Fraction, triple))
        if square_class_test(masses):
            assert criterion(masses, 6)
    print("Square-class implications checked on 729 ordered triples")


if __name__ == "__main__":
    main()
