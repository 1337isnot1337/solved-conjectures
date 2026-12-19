"""Exact arithmetic in the Bell–Skandera proof. Run with standard Python."""

from fractions import Fraction
from math import comb, prod

C = Fraction(1159, 500)
R = Fraction(7, 4)
S = Fraction(21, 25)


def require(condition, label):
    if not condition:
        raise ValueError(label)


def check_resultant_bound():
    def polynomial(t):
        return 29 * t**2 - 78 * t + 24

    for lower in (35438, 233526):
        left = Fraction(lower, 100000)
        right = Fraction(lower + 1, 100000)
        require(polynomial(left) * polynomial(right) < 0, "critical point")
        radius = max(abs(1 - left), abs(1 - right))
        require((4 + left) ** 40 > C**80 * right**6 * radius**5, "length")


def threshold(p, k, z):
    return prod((k * z + i + 1) / (k + i) for i in range(1, p + 1))


def check_interpolation():
    require(R * (1 / S - 1) == Fraction(1, 3), "shadow allowance")
    factor = C * S / (1 + S)
    require(
        1 + Fraction(17, 25 * 12) < factor < 1 + Fraction(17, 25 * 11), "turning degree"
    )
    require(factor**11 / S**2 > threshold(9, 2, S), "lower endpoint")
    require(3 * R > 5 and 2 * R**2 > 6, "large ratios")

    r = Fraction(7, 6)
    upper = threshold(5, 3, r) / r**5
    require(upper == Fraction(11223927, 7529536) < R / r, "corank at least 3")
    require((C / (1 + r)) ** 6 > upper, "degree 6")
    require(
        threshold(2, 3, r) / r**2 == Fraction(1287, 980) < (C / (1 + r)) ** 5,
        "degree 5",
    )

    r = Fraction(5, 4)
    require(threshold(3, 2, r) / r**3 == Fraction(858, 625) < R / r, "corank 2")
    require(
        threshold(6, 2, r) / r**6 == Fraction(138567, 109375) < (C / (1 + r)) ** 8,
        "degree 8",
    )


def shadow(h, n):
    if n == 0:
        return 0
    j = h
    while comb(j + 1, h) <= n:
        j += 1
    return comb(j, h - 1) + shadow(h - 1, n - comb(j, h))


def check_table():
    r = Fraction(5, 4)
    rows = {
        4: (7, 10, []),
        5: (9, 16, [15, 17, 18]),
        6: (11, 25, [24, 27, 29, 30, 30, 32]),
        7: (13, 35, [35, 39, 42, 44, 45, 45, 48, 50, 51]),
    }
    count = 0
    for d, (start, end, expected) in rows.items():
        p = d - 2
        require(start - 1 < d * R <= start, "first n")
        require(end < d * r * threshold(p, 2, r) <= end + 1, "last n")
        pairs = []
        for n in range(start, end + 1):
            m = shadow(p + 1, n) - 1
            w = Fraction(n * comb(d, p), d * m)
            if w <= r:
                pairs.append((n, m))
                require(d * C**d * w ** (d - 1) / (1 + w) ** d > r * n, (d, n, m))
        require(pairs == [(start + i, m) for i, m in enumerate(expected)], d)
        count += len(pairs)
    return count


if __name__ == "__main__":
    check_resultant_bound()
    check_interpolation()
    print(
        f"Resultant and interpolation constants checked. All {check_table()} pairs passed."
    )
