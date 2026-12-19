"""Exact finite checks for escape-rate.md and escape-contact.md.

Run with python3 check-escape.py. These tests check examples, not the order
bound or the transcendence assertion for arbitrary data.
"""

from fractions import Fraction as F
from math import comb, factorial, prod


def monomial(degree, n):
    return [F(int(i == degree)) for i in range(n + 1)]


def multiply(a, b):
    result = monomial(-1, len(a) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[: len(a) - i]):
                if y:
                    result[i + j] += x * y
    return result


def binomial(a, exponent):
    """Expand (1 + a)^exponent to the available precision."""
    assert not a[0]
    n = len(a) - 1
    result = power = monomial(0, n)
    coeff = F(1)
    for k in range(1, n + 1):
        power = multiply(power, a)
        if not any(power):
            break
        coeff *= (exponent - k + 1) / k
        result = [c + coeff * d for c, d in zip(result, power)]
    return result


def compose(a, b):
    assert not b[0]
    result = monomial(-1, len(a) - 1)
    for c in reversed(a):
        result = multiply(result, b)
        result[0] += c
    return result


def series(ratios, n):
    """Return the truncation of g(z)/z with u=1/z."""
    s = monomial(1, n)
    h = monomial(0, n)
    for k, r in enumerate(ratios):
        if 2**k > n:
            break
        a = [r * x for x in s]
        h = multiply(h, binomial(a, F(1, 2 ** (k + 1))))
        s = multiply(multiply(a, s), binomial(a, F(-1)))
    assert not any(s)
    return h


def pivot_orders(h, d):
    """Forward elimination on the coefficients of z^i g(z)^j."""
    n = len(h) - 1
    power = monomial(0, n)
    basis = {}
    for j in range(d + 1):
        for i in range(d + 1):
            shift = 2 * d - i - j
            column = [F(0)] * shift + power[: n + 1 - shift]
            for k in range(n + 1):
                c = column[k]
                if not c:
                    continue
                if k not in basis:
                    basis[k] = [x / c for x in column]
                    break
                column = [x - c * y for x, y in zip(column, basis[k])]
            else:
                raise AssertionError("raise truncation length")
        power = multiply(power, h)
    assert len(basis) == (d + 1) ** 2
    return sorted(k - 2 * d for k in basis)


def inspect(ratios, n):
    r = ratios[0]
    h = series(ratios, n)
    assert h[:3] == [1, r / 2, r * ratios[1] / 4 - r**2 / 8]
    # With v = -u/(1+r*u), reflection gives h(u)=(1+r*u)h(v).
    a = [r * x for x in monomial(1, n)]
    v = multiply(monomial(1, n), binomial(a, F(-1)))
    v = [-x for x in v]
    assert h == multiply(binomial(a, F(1)), compose(h, v))
    # The next inverse variable is w = r*u^2/(1+r*u).
    w = multiply([-x for x in v], a)
    assert multiply(h, h) == multiply(
        binomial(a, F(1)), compose(series(ratios[1:], n), w)
    )
    common = prod(s.denominator ** (n >> i) for i, s in enumerate(ratios))
    common *= factorial(n) * 2 ** (n * n.bit_length())
    power = monomial(0, n)
    for _ in range(5):
        power = multiply(power, h)
        assert all(common % c.denominator == 0 for c in power)
    # D^2 is the dimension-count lower bound for the last pivot.
    for d in range(1, 5):
        last = pivot_orders(h, d)[-1]
        assert d**2 <= last <= 64 * (2 * d) ** 4


def check_branch_model(r):
    # P = Y^2 - (2X+r)Y + c is reflection invariant and not Y-even.
    # Its next polynomial is (rV+c)^2 - (4rU+r^2)rV.
    for c in [F(1), F(2, 3)]:
        for x in [F(-4), F(0), F(13, 5), -r / 2]:
            for y in [F(-1), F(2), F(5, 3)]:
                u, v = x + x**2 / r, y**2 / r
                p = y**2 - (2 * x + r) * y + c
                flipped = y**2 + (2 * x + r) * y + c
                assert p * flipped == (r * v + c) ** 2 - (4 * r * u + r**2) * r * v
        # The discriminant in V has a simple zero at U=-r/4.
        # As a polynomial in s = U+r/4 it is r^2((2c-4rs)^2-4c^2).
        linear = r**2 * comb(2, 1) * 2 * c * (-4 * r)
        assert linear != 0


def check_products(ratios):
    x = F(5, 3)
    q = F(1)
    for i, r in enumerate(ratios):
        assert q == prod(s ** (2 ** (i - 1 - j)) for j, s in enumerate(ratios[:i]))
        x, q = x + x**2 / r, r * q**2
        assert x > 0 and q > 0
    cs = [23, 24, 25, 24, 23, 22, 23, 24]
    t = len(cs) - 1
    rr = [F(b, a) for a, b in zip(cs, cs[1:])]
    # Truncating after t ratios retains a boundary factor C_{t+1}.
    assert prod(r ** (2 ** (t - i - 1)) for i, r in enumerate(rr)) == (
        F(cs[t], cs[0] ** (2**t))
        * prod(cs[i] ** (2 ** (t - i - 1)) for i in range(t))
    )


def main():
    sequences = [
        [F(1)] * 8,
        [F(9, 10), F(11, 10)] * 4,
        [F(20 + j + (-1) ** j, 20 + j) for j in range(8)],
        [F(k + 1, k) for k in range(10, 18)],
    ]
    for ratios in sequences:
        inspect(ratios, 40)
        check_branch_model(ratios[0])
        check_products(ratios)
    print("Passed 4 Laurent, denominator and product checks, 16 rank tests, 96 branch identities.")


if __name__ == "__main__":
    main()
