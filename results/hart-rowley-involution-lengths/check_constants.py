"""Check polynomial and numerical inequalities with exact rationals."""

from fractions import Fraction as F
from math import comb, factorial

from flint import fmpq_poly as Q

if not __debug__:
    raise RuntimeError("Assertions are required")

L, U = F(314159, 100000), F(314160, 100000)
T = F(29, 10)


def small(x):
    return sum((x**i / F(factorial(i)) for i in range(81)), F())


def big(x):
    assert 0 <= x < 82
    return small(x) + x**81 / (factorial(81) * (1 - x / 82))


def contraction():
    t = Q([0, 1])
    u = t * (12 - t) * 841 / 18000
    w = -(1 - t) * (9 - t) * 841 / 9000
    # Positive exponent <= 1: partial sum through 5 and twice the next term.
    # Negative exponent: Taylor upper bound through 8.
    A = sum((u**i / factorial(i) for i in range(6)), Q()) + 2 * u**6 / factorial(6)
    B = sum((w**i / factorial(i) for i in range(9)), Q())
    G = 1 - (1 - t) * A - t * B
    H, J = divmod(G, t * (1 - t))
    assert J == 0
    d = H.degree()
    z = [sum(H[i] * comb(d - i, k - i) for i in range(k + 1)) for k in range(d + 1)]
    assert min(z) > 0
    print("Contraction: degree", d, "all", len(z), "coefficients positive")


def constants():
    assert big(T * T / 6) < 1 + L
    assert (1 + U) ** 2 / 24 < F(".72")
    assert F(".72") / (1 - F(".72") / 4) < F(".88")
    assert U / 8 < F(".627") ** 2
    assert 2 * U * big(F(1, 3)) < 9
    assert 2 * U * big(F(1, 30)) < F("2.56") ** 2
    Z = T * T / 24
    assert 1 - 1 / small(Z) > T * T / 29
    assert 1 - T * T / 29 == F(".71")
    assert (3 * F(".627")) ** 2 < F(".71") * F("2.25") ** 2
    assert F("2.25") / L / small(F("4.8")) * (4 + F(1, 8) / F(".3")) / F(".6") < F(
        ".044"
    )
    # Deep tail: p = 14.
    p = 14
    assert (2 + F(1, p)) * U / (1 - 2 * U / 2048) < F("6.7")
    assert U / (1 - 3 * U / 2048) < F("1.8") ** 2
    assert F("6.7") / 45 + F("1.8") < F("2.1")
    assert 2 * U * U < F("4.45") ** 2
    cost = (
        3
        * p
        * p
        * (2048 * p) ** 3
        * (F("2.1") ** 2 / 2048) ** (p // 2)
        / (8 * L * (F(p, 2) - 3))
    )
    assert cost < F(".00004")
    # Large p: upper bounds for p = 300.
    p = 300
    a = F(p, 24)
    assert a**3 < 45**2
    assert 45 / L * F("2.25") * F("6.25") ** 3 / (3 * small(F(".3") * a * T * T)) < F(
        ".0001"
    )
    a = F(p, 4)
    assert a**3 < 650**2
    assert 650 / L * F("6.25") ** 3 * (F("4.45") / F("6.25")) ** 50 / 47 < F(".001")
    assert 2 / (1 - F(100, 24 * 110**2)) / F("6.25") < F(".321") and U / 10 < F(".321")
    assert (F(".321") + F(1, 6)) * 6 / 5 < F(".6")
    assert F(650, 1) / L * (2048 * p) ** 3 / small(F(50)) < F(".01")
    # Gaussian errors and final comparisons.
    w = F(16, 25)
    assert (1 - w * w) ** 2 > F(".19") ** 2 * 2 * U * big(w * w)
    assert F(17, 4) / (L * small(F(8))) < F(".00046")
    assert F(1) / (L * small(F(8))) < F(".00011")
    assert F(1, 2) / 110**2 < F(".00005")
    assert F(".102") + F(".078") + F(".00046") + F(".00005") < F(".19")
    assert F(".046") + F(".078") / 4 + F(".00011") < F(".067")
    print("Rational margins passed")


if __name__ == "__main__":
    contraction()
    constants()
