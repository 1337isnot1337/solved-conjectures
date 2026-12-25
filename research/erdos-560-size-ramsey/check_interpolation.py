"""Finite, exact checks of the interpolation identities in the moment argument."""

from fractions import Fraction
from math import comb, factorial, prod


def check(p):
    # Sample the spacing separately from the asymptotic choice of n.
    spacing = 10_000
    s = spacing * p**2
    nodes = [1, 2] + [spacing * j**2 for j in range(1, p - 1)]
    weights = {
        i: prod(Fraction(k, k - i) for k in nodes if k != i) for i in nodes
    }
    assert 1 + sum(map(abs, weights.values())) < 5
    tail = sum(abs(weights[i]) for i in nodes if i > 2)
    assert tail < Fraction(10, spacing**2)

    for j in range(1, p - 1):
        i = spacing * j**2
        mesh = abs(weights[i]) * Fraction((i - 1) * (i - 2), 2)
        assert mesh == Fraction(
            2 * factorial(p - 2) ** 2,
            factorial(p - 2 - j) * factorial(p - 2 + j),
        )

    patterns = 0
    for degree in range(p):
        assert sum(i**degree * w for i, w in weights.items()) == int(degree == 0)
        for a in range(degree + 1):
            b = degree - a
            # The fixed-pattern probability has the same denominator at every node.
            value = sum(
                comb(i, b) * comb(s - i, a) * w for i, w in weights.items()
            )
            assert value == comb(s, a) * int(b == 0)
            patterns += 1

    # Average the primary contribution over the exact overlap distribution.
    primary = {0: Fraction(1), 1: -weights[1], 2: -weights[2]}
    norm = sum(
        wi * wj * Fraction(
            comb(i, t) * comb(s - i, j - t),
            comb(s, j) * 2 ** (i + j - 2 * t),
        )
        for i, wi in primary.items()
        for j, wj in primary.items()
        for t in range(min(i, j) + 1)
    )
    assert abs(norm - Fraction(1, 16)) < Fraction(1, 1000)
    return patterns


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    orders = (3, 5, 7, 9, 13, 21, 31, 51)
    total = sum(check(p) for p in orders)
    print(f"Checked {total} patterns across {len(orders)} odd orders.")
