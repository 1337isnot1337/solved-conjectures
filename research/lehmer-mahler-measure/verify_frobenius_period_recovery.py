"""Exact checks of the real-pair projection and prime moment bounds in signed permutation groups."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(action):
    result = [0] * len(action)
    for source, target in enumerate(action):
        result[target] = source
    return tuple(result)


def root_action(perm, signs):
    n = len(perm)
    return tuple(perm[i % n] + n * ((i // n) ^ ((signs >> (i % n)) & 1)) for i in range(2 * n))


def fixed(action):
    return sum(source == target for source, target in enumerate(action))


def odd_trace(action, n):
    fixed_pairs = sum(action[i] % n == i for i in range(n))
    return fixed(action) - fixed_pairs


def check_actions(n, even_signs):
    labels = tuple(range(n))
    identity = tuple(range(2 * n))
    inversion = root_action(labels, (1 << n) - 1)
    conjugation = root_action(labels, (1 << n) - 2)
    total = eighth = 0
    orbit_cases = Counter()
    for perm in permutations(labels):
        for signs in range(1 << n):
            if even_signs and signs.bit_count() % 2:
                continue
            action = root_action(perm, signs)
            value = odd_trace(action, n)
            section = value + odd_trace(compose(action, conjugation), n)
            expected = 2 if action[0] == 0 else -2 if action[0] == n else 0
            assert section == expected
            commutator = compose(compose(conjugation, action), compose(conjugation, inverse(action)))
            central = commutator in (identity, inversion)
            assert (abs(value) == n) == (action in (identity, inversion))
            assert odd_trace(commutator, n) ** 2 == (n if perm[0] == 0 else n - 4) ** 2
            if n >= 3:
                assert central == (perm[0] == 0)
            orbit_cases[expected] += 1
            eighth += value ** 8
            total += 1
    assert set(orbit_cases) == {-2, 0, 2}
    assert total == factorial(n) * (1 << (n - int(even_signs)))
    if n >= 4:
        assert eighth == 379 * total
    return total


def parity_bias(n, sign):
    total = sum((Fraction((-2) ** j, factorial(j)) for j in range(n + 1)), Fraction(0))
    return total + Fraction(sign * (-2) ** (n - 1) * (n - 2), factorial(n))


def check_parity_cosets():
    for n in (7, 8):
        counts = Counter()
        for perm in permutations(range(n)):
            inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
            sign = (-1) ** inversions
            counts[sign] += (-1) ** fixed(perm)
        for sign, total in counts.items():
            assert Fraction(2 * total, factorial(n)) == parity_bias(n, sign)
    for n in range(7, 51):
        for sign in (-1, 1):
            assert abs(parity_bias(n, sign)) <= Fraction(1, 4)


def positive_series_bounds(terms, next_term, ratio_bound):
    lower = sum(terms, Fraction(0))
    return lower, lower + next_term / (1 - ratio_bound)


def check_limits():
    cutoff = 18
    e_low, e_high = positive_series_bounds(
        (Fraction(1, factorial(j)) for j in range(cutoff)),
        Fraction(1, factorial(cutoff)), Fraction(1, cutoff + 1),
    )
    def squared_factorials(scale):
        return positive_series_bounds(
            (Fraction(1, scale ** j * factorial(j) ** 2) for j in range(cutoff)),
            Fraction(1, scale ** cutoff * factorial(cutoff) ** 2),
            Fraction(1, scale * (cutoff + 1) ** 2),
        )

    total_low, total_high = squared_factorials(1)
    zero_low, zero_high = squared_factorials(4)
    lower = 1 - (2 * total_high - zero_low ** 2) / e_low ** 2
    upper = 1 - (2 * total_low - zero_high ** 2) / e_high ** 2
    assert Fraction(5999153669, 10 ** 10) < lower < upper < Fraction(5999153670, 10 ** 10)
    assert Fraction(49, 100) < (1 - 1 / e_low ** 4) / 2 < Fraction(1, 2)


if __name__ == "__main__":
    tested = sum(check_actions(n, False) for n in range(2, 7))
    tested += sum(check_actions(n, True) for n in (3, 5))
    print(f"{tested} signed permutations passed the stabilizer projection and commutator tests.")
    check_parity_cosets()
    check_limits()
    print("Permutation parity cosets and both limiting densities passed exact rational checks.")
