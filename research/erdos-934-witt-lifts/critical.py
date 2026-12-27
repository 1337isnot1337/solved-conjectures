"""Exact checks for the prime-order obstruction in critical.md.

The infinity root corresponds to a constant linear factor on the chart
of finite directions. All comparisons, including the cosine bounds, use
integers or rational arithmetic. Use Python 3.10 or later without -O.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def squares(p):
    return {x * x % p for x in range(1, p)}


def sign(t, p, residues):
    if t % p == 0:
        return 0
    return 1 if t % p in residues else -1


def axes_bound(p):
    residues = squares(p)
    # The first avoided set is normalized to the nonzero squares.
    # For the second use either sign of the product of two linear forms.
    infinity = p

    def linear(x, root):
        return 1 if root == infinity else x - root

    best = 0
    cases = 0
    for u, v in combinations(range(p + 1), 2):
        if (u, v) == (0, infinity):
            continue
        counts = Counter(
            sign(linear(x, u) * linear(x, v), p, residues)
            for x in residues
        )
        best = max(best, counts[1], counts[-1])
        cases += 2
    assert cases == p * (p + 1) - 2
    assert best < (14 if p == 37 else 12)
    print("order", p, "cases", cases, "largest overlap", best)


P = 29
C = squares(P)
N = set(range(1, P)) - C


def chi(t):
    return sign(t, P, C)


def mixed_partition():
    def correlation(a, b):
        return sum(chi(a - y) * chi(b - y) for y in N)

    expected = Counter({(1, -2): 6, (-1, 2): 4, (-1, -2): 2, (-1, -6): 1})
    for a in C:
        assert Counter(
            (chi(b - a), correlation(a, b)) for b in C if b != a
        ) == expected
    for a, b in combinations(range(P), 2):
        assert sum(chi(z - a) == chi(z - b) for z in range(P)) == 13
    print("mixed partition", sorted(expected.items()))


def corners():
    for sign1 in (-1, 1):
        shifts = [(u, v) for u in range(1, P) for v in range(1, P)
                  if chi(u) == sign1 and chi(v) == -sign1]
        assert len(shifts) == 196
        for m in C:
            assert Counter((u - m * v) % P for u, v in shifts) == {
                t: 7 for t in range(1, P)
            }
    print("corner multiplicities", len(C), "projections, 7 per nonzero value")


def lower_cos(j):
    # pi < 355/113. The substituted angle stays below pi, since
    # j <= 14 and 28*(355/113)/29 < 3.1 < pi.
    x = Fraction(2 * j * 355, P * 113)
    assert 0 < x < Fraction(31, 10)
    value = term = Fraction(1)
    for i in range(1, 10):
        term *= -x*x / ((2*i - 1) * (2*i))
        value += term
    # The tail beginning at degree 20 alternates with decreasing terms.
    return max(Fraction(-1), value)


def fourier_bound():
    def h(x):
        return 14 * (1 + x) / (17 + 13 * x)

    for label, domain in (("C", C), ("N", N)):
        mean = sum(h(lower_cos(min(j, P-j))) for j in domain) / len(domain)
        assert mean > Fraction(59, 100)
        print("projection mean lower bound", label, int(10**6 * mean), "ppm")
    assert 14 * Fraction(59, 100) > Fraction(15, 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for prime in (29, 31, 37):
        axes_bound(prime)
    mixed_partition()
    corners()
    fourier_bound()
