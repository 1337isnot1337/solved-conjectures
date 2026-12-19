"""Rational check for the degree-83 correspondence bound. Lean checks the inequalities separately."""

from fractions import Fraction as F
from math import ceil, comb

S, B, D = 41, 84, 18
L, K = F(519, 500), F(529, 500)
UNIT = 10**7
X, Y = F(8350, UNIT), F(2118, UNIT)
P, Q = 1 / (1 - X), 1 + Y / (1 - X)
RHO, BASE, FEE = F(791, 1000), F(3041, 100000), F(46, 1000000)
EXTRA = F(53, 5)
RATE = F(309, 10000)
GRID = [41000] * 18 + [46401, 54517, 65243, 79773, 100000]
FLOORS = [0, 52937, 9154, 0, 0, 3654, 1083, 603, 1804, 1605]


def mass(m, j):
    return F(comb(m, j) * 2 ** (m - j), 3**m)


def cdf(m, j):
    return sum(mass(m, i) for i in range(j + 1))


def prices():
    quantities = [
        (P**2 * Q ** (2 * B), L),
        (P**3 * Q ** (3 * B), K),
        (RHO * (Q ** (2 * B) - 1) + (P**2 - 1) * Q ** (2 * B), BASE),
        ((1 - RHO) * (Q - 1) * Q ** (2 * B), FEE),
    ]
    for value, cap in quantities:
        assert 0 <= value <= cap
    assert BASE + EXTRA * FEE <= RATE
    print("Upward bounds in units of 10^-12 for two labels, all labels, base, fee")
    print(*(ceil(10**12 * value) for value, _ in quantities))
    print("Refined slope", BASE + EXTRA * FEE, "<=", RATE)


def smoothing():
    # At level j count the two misses and one hit after freeing one site.
    grid = GRID.copy()
    peaks = [max(grid)]
    for floor in FLOORS[:-1]:
        rest = [max(0, x - floor) for x in grid] + [0]
        grid = [ceil(F(2 * x + y, 3)) for x, y in zip(rest, rest[1:])]
        peaks.append(max(grid))
    assert peaks[-1] <= FLOORS[-1]
    tariff = sum(K**i * a for i, a in enumerate(FLOORS)) / 100000
    assert tariff <= RHO
    print("Grid peaks", *peaks)
    print("Tariff divided by 100000", tariff, "<=", RHO)


def exceptions():
    worst = (F(0), 0, 0)
    for m in range(75, 2 * S + 1):
        for a in range(m + 1):
            charge = F(a * comb(m - a, D), comb(m, D))
            assert charge <= F(3, 2)
            worst = max(worst, (charge, m, a))
        assert m - 28 >= 47
        assert F(3, 2) * F(3 * B * m, 47) <= (m - D) * EXTRA
    c, m, a = worst
    print("Largest mean per test", c, "at m =", m, "and a =", a)
    print("Per unmarked site", F(3 * 252 * 75, 94 * 57), "<=", EXTRA)


def row(m, rate):
    n, r = m - D, S - D
    g = [F(0)]
    for j in range(r):
        g.append((1 + 2 * j * g[-1]) / (n - j))
    H = g[r]
    assert 0 == min(g) and H == max(g)
    assert all(100000 * g[j + 1] <= x * H for j, x in enumerate(GRID))
    # Binomial sum check, independent of the integer recurrence used in Lean.
    assert n * H == cdf(n, r - 1) / (F(2, 3) * mass(n - 1, r - 1))
    multiplier = L ** (D + 2) * (1 + n * H * rate)
    return mass(m, S) * multiplier / (9 * cdf(m, S))


def rows():
    uniform = row(82, L - 1)
    refined = row(82, RATE)
    assert uniform > Y >= refined
    weights = [0] * S + [
        int(UNIT * row(m, RATE if m >= 75 else L - 1)) + 1
        for m in range(S, 2 * S + 1)
    ]
    assert sum(weights) == 8349 <= X * UNIT
    assert max(weights) == weights[-1] == Y * UNIT
    assert max(weights[:-1]) == 1617 <= RHO * Y * UNIT
    print("At m = 82, uniform and refined in units of 10^-7, rounded up")
    print(ceil(UNIT * uniform), ceil(UNIT * refined))
    print("Weights for m = 41 through 82 in units of 10^-7")
    print(*weights[S:])
    print("Total", sum(weights), "peak", max(weights), "short peak", max(weights[:-1]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    prices()
    smoothing()
    exceptions()
    rows()
