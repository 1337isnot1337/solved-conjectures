"""Integer checks for the overlap estimate in REGULAR-LISTS.md.

The count inputs a,b are the numbers of Bernoulli trials with parameters
1/3 and 1/2. No graph order enters the recursion.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, isqrt

S = 1 << 48
C = F(101, 100)
E = F(2719, 1000)


@cache
def denominator(a, b):
    return 3**a * 2**b


@cache
def tail_num(a, b, q):
    """Numerator of the upper tail over denominator(a,b)."""
    if q <= 0:
        return denominator(a, b)
    if q > a + b:
        return 0
    if b:
        return tail_num(a, b - 1, q - 1) + tail_num(a, b - 1, q)
    return tail_num(a - 1, b, q - 1) + 2 * tail_num(a - 1, b, q)


def tail(a, b, q):
    return F(tail_num(a, b, q), denominator(a, b))


def ceil_div(x, y):
    return (x + y - 1) // y


def pow_25_24(x):
    """Upper bound on S (x/S)^(25/24). A float only seeds a checked root."""
    u = int(x * (x / S)**(1 / 24))
    t = x**25
    while u**24 * S < t:
        u += 1
    while u and (u - 1)**24 * S >= t:
        u -= 1
    assert u**24 * S >= t
    return u


def pow_3_2(x):
    t = x**3
    u = isqrt(t // S)
    return u + (u * u * S < t)


@cache
def orders(length, count):
    # 0 means probability 1/3, 1 means 1/2.
    return tuple(z for z in product((0, 1), repeat=length) if sum(z) == count)


@cache
def upper(a, b, q, width):
    """Upper bound on S times L_width(a,b,q)^(1/beta_width)."""
    if q <= 0:
        return S
    if q > a + b:
        return 0
    if width == 3:
        best = pow_25_24(ceil_div(S * tail_num(a, b, q), denominator(a, b)))
    else:
        assert width == 2
        best = pow_3_2(upper(a, b, q, 3))
    length = min(a + b, width)
    for count in range(max(0, length - a), min(length, b) + 1):
        least = S
        for seq in orders(length, count):
            # Initially all positions of the padded clause have been exposed.
            m, n = a - length + count, b - count
            value = 0
            for z in reversed(seq):
                term = upper(m, n, q - 1, width)
                den = 3 - z
                value = max(value, ceil_div(term + (den - 1) * value, den))
                m += 1 - z
                n += z
            assert (m, n) == (a, b)
            least = min(least, value)
        best = max(best, least)
    return best


def binomial(k):
    return F(sum(comb(k, j) * 2**(k - j) for j in range(k // 2 + 1, k + 1)), 3**k)


def verify(k):
    p = binomial(k)
    assert p == tail(k, 0, (k + 1) // 2)
    # This also covers degree k+1 after one arbitrary outgoing deletion per row.
    B = k + 1
    D = 2 * (B + 1) + F(16, 25) * k * B
    test = E * C * (D + 1) * p / 3
    assert test < 1
    worst = F(0)
    checked = 0
    for a in range(k + 1):
        for b in range(k - a + 1):
            q = (k + 1) // 2 - (k - a - b)
            if q <= 0:
                continue
            t = tail(a, b, q)
            u = F(upper(a, b, q, 2), S)
            ratio = u**16 / t**25
            assert ratio <= C**25
            worst = max(worst, ratio)
            checked += 1
    assert worst < F(100418, 100000)**25
    print(k, "states", checked, "max factor", float(worst)**(1 / 25), "test", float(test))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # The series after term 8 has successive ratios at most 1/10.
    assert sum(F(1, factorial(j)) for j in range(9)) + F(10, 9 * factorial(9)) < E
    rho = F(58, 113)
    assert (3 * (1 + rho) / 4)**25 < F(3, 2)**8
    assert (3 * rho)**25 < 4**8
    for k in range(113, 123, 2):
        verify(k)
    # For minimum outdegree at least 123 the proof needs no branching.
    assert E * (125 * 129 + 3) * binomial(123) < 3
    assert F(8, 9) * F(125, 123)**2 < 1
    assert F(8, 9) * F(125, 123) < 1
    print("PASS tail, unary inequalities, finite recursion, large-degree bounds")
