#!/usr/bin/env python3
"""Rational bounds in fourier.md, independent of the external entropy verifier."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb


def displacement():
    n = 1600
    pi_upper = Q(22, 7)
    r = 1 / (1 - pi_upper**2 / (8*n*n))
    assert 128 * r**4 * pi_upper**2 / (8*Q(".023")) < 83**2
    assert (Q(".0268") - (r-1))**2 * (1-Q(83, n)) > Q(83, 2*n)**2
    s = Q(".0269")
    assert 2 * (r-1) + Q(".0268")**2 < s**2
    assert (8/(15*pi_upper))**2 * 2 * Q(".1")**5 > (s*s + Q(".02")/n)**2
    return s


def mul(a, b):
    result = defaultdict(int)
    for (i, j), x in a.items():
        for (k, h), y in b.items():
            result[i+k, j+h] += x*y
    return result


def add(*terms):
    result = defaultdict(int)
    for a in terms:
        for power, v in a.items():
            result[power] += v
    return {p: v for p, v in result.items() if v}


def constant(c):
    return {(0, 0): c}


def scalar(c, p):
    return mul(constant(c), p)


def polynomial():
    # Indeterminates p, q in the symmetric and antisymmetric coordinates.
    one = constant(1)
    x, y = {(1, 0): 1, (0, 1): 1}, {(1, 0): 1, (0, 1): -1}
    r, t = add(one, x), add(one, y)
    z = add(r, scalar(-1, t))

    def weight(a):
        return add(one, scalar(-2, a), scalar(-5, mul(a, a)))

    lhs = add(constant(4), scalar(-1, mul(r, r)), scalar(-1, mul(t, t)))
    rhs = mul(mul(weight(x), weight(y)), add(scalar(2, mul(r, t)), scalar(6, mul(z, z))))
    expected = {(2, 0): 12, (3, 0): -4, (4, 0): -59, (5, 0): -70, (6, 0): -25,
                (0, 2): 2, (1, 2): 92, (2, 2): 170, (3, 2): -100, (4, 2): -225,
                (0, 4): 129, (1, 4): 170, (2, 4): 525, (0, 6): -275}
    assert add(lhs, scalar(-1, rhs)) == scalar(2, expected)
    a = Q(".1")
    assert 12 - 4*a - 59*a**2 - 70*a**3 - 25*a**4 >= 10
    assert 170 - 100*a - 225*a*a > 0
    assert 129 - 170*a - 275*a*a >= 109
    assert 2 + (109-Q(92**2, 40))*a**2 > 0


def fourier(s):
    ell = defaultdict(Q)
    for d in range(6):
        for j in range(d+1):
            ell[d - 2*j] += Q(comb(d, j), 2**d)
    assert [32*ell[k] for k in range(6)] == [60, 38, 16, 9, 2, 1]
    assert all(ell[k] == ell[-k] for k in ell)
    beta = Q(".9")
    assert sum(k*k*v for k, v in ell.items()) == 15
    assert sum(abs(k)*v for k, v in ell.items()) == Q("6.875")
    var = sum(v*v for k, v in ell.items() if k)
    der = sum((k*v)**2 for k, v in ell.items())
    assert var == Q("3.48828125") and der == Q("6.41796875")
    assert 4*var + der/beta < Q("4.6")**2
    assert Q("13.75")**2 < 4*(33-30)*(33*beta - Q("7.5"))
    A = Q("1.725")
    assert ell[0] + 33 < 35 and ell[0] - Q("4.6")*s - 35*s*s > A
    high = {k: v for k, v in ell.items() if abs(k) >= 2}
    m = defaultdict(Q)
    for k, v in high.items():
        for h, u in high.items():
            m[k-h] += v*u
    assert max(d*d*v for d, v in m.items()) < Q("2.652")**2
    assert sum(d**4*v for d, v in m.items())/4 < Q("18.845")**2
    remaining = Q(".591") - max(high.values()) - Q("18.845")*s*s/beta
    assert remaining > 0 and remaining**2 * beta > (Q("2.652")*s)**2
    h = Q(".75")*A - 1
    f0 = 1/(A-1)
    assert h == Q(".29375")
    extra = f0**2 * ((2-A)*(Q("2.5")*s + 6*s*s)/2 + Q("6.25")*s*s/h)
    assert extra < Q(".049")
    assert sum(high.values()) == Q("1.75") and sum(ell.values()) == 6
    upper = Q(".591")*f0 + Q("1.75")*Q(".049") + Q("4.25")*Q("6.25")*s*s/h
    assert upper < Q(".97")
    return upper


if __name__ == "__main__":
    polynomial()
    bound = fourier(displacement())
    print(f"Passed for n >= 1600. Fourier coefficient bound {bound} < 97/100.")
