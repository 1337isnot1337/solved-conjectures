"""Check the subset and exponent inequalities in upper-witness-band.md."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def subset_sums(values: list[int]) -> set[int]:
    sums = {0}
    for value in values:
        sums |= {total + value for total in sums}
    return sums


def check_extraction() -> tuple[int, int]:
    # Denominator 24 for the logarithms.
    a, b, u = 10, 14, 4
    tested = residual = 0
    for size in range(1, 9):
        for values in combinations_with_replacement(range(1, a + 1), size):
            if sum(values) <= a:
                continue
            tested += 1
            if any(a <= total <= b for total in subset_sums(list(values))):
                continue
            small = sum(value for value in values if value <= u)
            large = [value for value in values if value > u]
            assert large and small < a - u
            adjusted = a - small
            assert all(value < adjusted for value in large)
            assert not any(
                adjusted <= total <= b for total in subset_sums(large) if total
            )
            remaining = [
                value for value in large
                if b < 3 * value and (2 * value < adjusted or b < 2 * value)
            ]
            assert len(large) - len(remaining) <= 3
            residual += 1
    assert residual > 0
    return tested, residual


def determinant_weights(lengths: tuple[int, ...]) -> tuple[int, int, int, int]:
    scalars = sum(comb(length, 2) for length in lengths)
    cofactors = sum(j * length for j, length in enumerate(lengths))
    modulus_power = sum(
        (len(lengths) - 1 - j) * length for j, length in enumerate(lengths)
    )
    return scalars, cofactors, modulus_power, sum(lengths)


def check_corners() -> None:
    a = Fraction(5, 12)
    b = 1 - a
    band = Fraction(3979, 10000)
    assert a - band == Fraction(563, 30000)
    assert determinant_weights((13, 15)) == (183, 15, 13, 28)
    assert determinant_weights((17, 19, 21)) == (517, 61, 53, 57)
    slack = Fraction(1, 100000)
    for sigma, gamma in product((2 * b / 3, band), (b / 3, band / 2)):
        kappa, nu = 2 * sigma, 1 - 2 * gamma
        width = (Fraction(37, 18) * kappa - Fraction(43, 18) * nu) / Fraction(1627, 162)
        width -= slack
        local_widths = []
        for lengths in ((13, 15), (17, 19, 21)):
            scalars, cofactors, power, size = determinant_weights(lengths)
            local = (scalars * width + cofactors * nu - power * kappa) / comb(size, 2)
            local_widths.append(local + slack)
        assert all(0 < local < width < min(gamma, b / 3) for local in local_widths)
        assert nu < kappa
        count = sigma + gamma - width + max(*local_widths, width / 4)
        assert count < Fraction(2333, 4000) < b


def check_pair_exponents() -> None:
    for numerator in range(1001):
        psi = Fraction(numerator, 1000)
        count = min(psi, 2 - 2 * psi) / 2 + Fraction(9, 8) * psi * (1 - psi)
        assert count <= Fraction(7, 12)


if __name__ == "__main__":
    cases, residual_cases = check_extraction()
    check_corners()
    check_pair_exponents()
    print(f"{cases:,} extraction cases passed, including {residual_cases} residual cases")
    print("Four determinant corners and 1,001 pair exponents passed")
