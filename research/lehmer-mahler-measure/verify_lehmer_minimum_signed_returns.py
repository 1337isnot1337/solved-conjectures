"""Enumerate all minimum-weight signed relations at Lehmer's Salem unit."""

from fractions import Fraction
from itertools import combinations, product


# Coefficients in ascending order, including the monic leading coefficient.
POLYNOMIAL = (1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1)
MODULUS = 10_000_000_000_037
ROOT = 629_212_484_372
EXPECTED_SUPPORTS = {
    (0, 1, 13, 16, 19), (0, 2, 10, 11, 15), (0, 3, 6, 18, 19),
    (0, 3, 7, 11, 14), (0, 4, 5, 13, 15), (0, 5, 6, 7, 12),
}


def bounds_on_span():
    """Use the two real conjugates and the eight unit-circle conjugates."""
    lower = Fraction(7, 6)
    assert sum(c * lower**i for i, c in enumerate(POLYNOMIAL)) < 0
    # Across a gap following k terms in a primitive word of weight w,
    # lambda**gap <= k (w-k) min(k,w-k)**8 by the algebraic norm.
    spans = {}
    for weight in range(2, 6):
        span = 0
        for k in range(1, weight):
            bound = k * (weight - k) * min(k, weight - k) ** 8
            gap = 0
            while lower ** (gap + 1) <= bound:
                gap += 1
            span += gap
        spans[weight] = span
    return spans


def power_remainders(span):
    degree = len(POLYNOMIAL) - 1
    rows = [(1,) + (0,) * (degree - 1)]
    for _ in range(span):
        shifted = (0,) + rows[-1][:-1]
        leading = rows[-1][-1]
        rows.append(tuple(a - leading * b for a, b in zip(shifted, POLYNOMIAL[:-1])))
    return rows


def signed_sums(indices, powers):
    for signs in product((-1, 1), repeat=len(indices)):
        value = sum(sign * powers[i] for i, sign in zip(indices, signs))
        yield value % MODULUS, signs


def returns_at_weight(weight, span):
    """Pin the constant term to +1, and join two disjoint ordered blocks."""
    powers = [pow(ROOT, i, MODULUS) for i in range(span + 1)]
    rows = power_remainders(span)
    positions = range(1, span + 1)
    left_size = (weight - 1) // 2
    right_size = weight - 1 - left_size
    left_words = {}
    for left in combinations(positions, left_size):
        for value, signs in signed_sums(left, powers):
            left_words.setdefault((1 + value) % MODULUS, []).append((left, signs))

    found = []
    for right in combinations(positions, right_size):
        for value, signs in signed_sums(right, powers):
            for left, left_signs in left_words.get((-value) % MODULUS, ()):
                if left and left[-1] >= right[0]:
                    continue
                word = tuple(zip((0,) + left + right, (1,) + left_signs + signs))
                if all(sum(s * rows[i][j] for i, s in word) == 0
                       for j in range(len(POLYNOMIAL) - 1)):
                    found.append(word)
    return sorted(found)


def main():
    # Divisibility over the integers implies this congruence. Every match
    # is then verified over the integers, so the sieve needs no primality test.
    assert sum(c * pow(ROOT, i, MODULUS) for i, c in enumerate(POLYNOMIAL)) % MODULUS == 0
    for weight, span in bounds_on_span().items():
        words = returns_at_weight(weight, span)
        print(f"weight {weight}, maximum primitive span {span}, returns {len(words)}")
        for word in words:
            print(" ".join(f"{s:+d}*x^{i}" for i, s in word))
        if weight < 5:
            assert not words
        else:
            assert len(words) == len(EXPECTED_SUPPORTS)
            assert {tuple(i for i, _ in word) for word in words} == EXPECTED_SUPPORTS
            assert all(tuple(s for _, s in word) == (1, -1, -1, -1, 1) for word in words)


if __name__ == "__main__":
    main()
