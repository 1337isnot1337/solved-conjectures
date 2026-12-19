"""Direct suppression prices and one-target certificate for k=77, B=78."""

from fractions import Fraction as F
from functools import cache
from math import comb, lcm

S, M, B = 38, 76, 78
X, T = F(126, 10**5), F(319, 10**6)
L, R = F(21, 20), F(10263, 10**4)
Y = (L * (1 - 2 * X) - 1) / (2 * (B - 1))
K = 1 + 3 * X / (1 - 3 * X) + 3 * (B - 1) * Y / (1 - 2 * X)
L0 = L + 2 * Y / (1 - 2 * X)
K0 = K + 3 * Y / (1 - 2 * X)
C, J = L0 * L, K0 * K
P, Q = 1 / (1 - X), 1 + T / (1 - X)
W = 24

# Coefficients in thousandths.
COEFFICIENTS = {
    76: {0: 2562, 5: 5726, 12: 1880, 13: 8893},
    75: {0: 2433, 5: 6276, 13: 7011, 14: 3828},
    74: {0: 2180, 5: 7143, 14: 10701},
    73: {0: 2065, 5: 7492, 14: 6438, 15: 4520},
    72: {0: 1843, 5: 8061, 14: 1216, 15: 9890},
    71: {0: 1847, 5: 7115, 6: 1219, 15: 7766, 16: 3561},
    70: {0: 2170, 5: 2974, 6: 5612, 15: 1546, 16: 9707},
    69: {0: 2234, 5: 1558, 6: 7226, 16: 8246, 17: 3243},
    68: {0: 2310, 6: 8971, 16: 3496, 17: 8230},
}


@cache
def mass(m, i):
    return comb(m, i) * 2 ** (m - i) if 0 <= i <= m else 0


@cache
def cdf(m, i):
    return sum(mass(m, j) for j in range(i + 1))


def phi(r):
    return F((100, 84, 64, 50, 38, 28, 22)[min(r, 6)], 100)


def q(m, d, w):
    return sum(
        phi(r) * comb(w - 1, r) * comb(m - w, d - r) for r in range(d + 1)
    ) / comb(m - 1, d)


def verify_levels(m, a):
    # All level comparisons use the common probability scale 3**m.
    # Coefficients a_d/q_dw are cleared to a second common denominator.
    for w in range(1, W + 1):
        coeff = {d: v / q(m, d, w) for d, v in a.items()}
        den = lcm(*(v.denominator for v in coeff.values()))
        coeff = {d: int(v * den) for d, v in coeff.items()}
        if w == W:
            # For w >= W, use only the transition at its own level.
            for i in range(S):
                direct = sum(
                    2 * mass(m - d - 1, i - d) * 3**d * v for d, v in coeff.items()
                )
                assert direct >= cdf(m, i) * den, (m, w, i)
            continue
        h = [comb(m - j - 1, w - 1) for j in range(m)]
        assert h[S - 1] > 0
        cost = [0] * (S + 1)
        for i in reversed(range(S)):
            start = -den * cdf(m, i) * h[i]
            values = []
            for j in range(i, m):
                start += h[j] * sum(
                    2 * mass(m - d - 1, j - d) * cdf(d, d + i - j) * v
                    for d, v in coeff.items()
                )
                if j + 1 < S:
                    values.append(start + cost[j + 1])
            values.append(start)
            cost[i] = min(values)
            assert cost[i] >= 0, (m, w, i)


def price(m):
    if m < S:
        return F(0)
    if m in COEFFICIENTS:
        a = {d: F(v, 1000) for d, v in COEFFICIENTS[m].items()}
        verify_levels(m, a)
    else:
        d = 20
        a = {j: F(1) for j in range(d)}
        a[d] = F(cdf(m - d, S - 1 - d), 2 * mass(m - d - 1, S - 1 - d))
        for i in range(S):
            gain = sum(2 * mass(m - j - 1, i - j) * 3**j * v for j, v in a.items())
            assert gain >= cdf(m, i)
    factor = 1 + (L - 1) * sum(v * L**d for d, v in a.items())
    return C * mass(m, S) * factor / (9 * cdf(m, S))


def check():
    assert P * Q ** (B - 1) < R and K < L * R
    z = [price(i) for i in range(M + 1)]
    assert sum(z) < X and max(z) < T
    assert L == 1 + (2 * X + 2 * (B - 1) * Y) / (1 - 2 * X)
    for r in range(M + 1):
        assert sum(z[: M + 1 - r]) <= X * phi(r), (r, "centre")
        if r:
            assert max(z[: M + 1 - r]) * K / L <= Y * phi(r), (r, "full pair")
        # A singleton or two occurrences of which at least one is short.
        first = max(z[: M + 1 - r]) * K / L
        second = max(z[: M - r], default=0) * K / L
        assert first <= T * K / L * phi(r), (r, "first")
        assert second <= F(245, 10**6) * K / L * phi(r), (r, "second")
    assert (T + F(245, 10**6)) * K / L < 2 * Y
    print("sum", float(sum(z)), "max", float(max(z)), "short", float(max(z[:-1])))
    print(
        "prices",
        {
            key: float(value)
            for key, value in [
                ("Y", Y),
                ("K", K),
                ("J", J),
                ("C", C),
                ("R_needed", P * Q ** (B - 1)),
            ]
        },
    )
    threshold = 9 * Y * 3**M / (J * mass(M, S))
    print("required paired factor at most", float(threshold))
    assert F(2304, 1000) < threshold
    print("PASS direct 77 at paired factor 2.304")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
