"""Exact checks for the bounds in Sections 2 and 5. No sampling of rare events."""

from fractions import Fraction as Q


def main():
    # 2 < e < 3. The upper bound on rho decreases for d >= 8.
    # Sharpen the first term using e > 1 + 1 + 1/2 = 5/2.
    assert 2 * ((Q(2, 5) ** 4) + Q(3, 2**8)) < Q(1, 8)

    d = 512
    # For consecutive d the ratio of d^2 * 2^(-d/2) is below one.
    assert Q(d + 1, d) ** 4 < 2
    assert 8 * d**2 < 2 ** (d // 2)
    v = Q(1, d**2)
    assert 3**5 < 4**4

    # The following upper bounds increase and lower bounds decrease in v.
    low_max_lower = 1 - 2 * v
    low_integral_upper = 12 / (1 - v) ** 2
    high_max_coefficient = 8 + 4 + 2 / (1 - v) + 4 / (1 - v) ** 2
    high_integral_lower = Q(1, 3**4) - (128 + 64) * v

    assert low_max_lower > 0 and low_integral_upper < 13 * low_max_lower
    assert high_max_coefficient < 20
    assert high_integral_lower > Q(1, 100)
    assert Q(d**2, 2000) > 131 > 13
    print("d >= 512: limit at b_n - 1 < 13 and limit at b_n + 1 > d^2/2000 > 131")


if __name__ == "__main__":
    main()
