"""Rational checks for the all-order rank-two Gyires proof. Python 3, no packages."""

from fractions import Fraction as F
from math import factorial


def exp_bounds(x):
    assert 0 <= x <= 4
    terms = [x**k / F(factorial(k)) for k in range(25)]
    return sum(terms), sum(terms) + terms[-1] * x / (25 - x)


def bessel_bounds(nu, x):
    assert 0 < x < 1 and nu in (0, 1)
    terms = [(x / 2) ** (2*k + nu) / (factorial(k) * factorial(k+nu))
             for k in range(10)]
    # Every subsequent ratio is below 1/400.
    return sum(terms), sum(terms) + terms[-1] / 399


def verify():
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable the inequalities.")
    pi_upper = F(22, 7)
    gram = F(31, 25)
    peak = F(103, 100)
    correction = F(2, 11)
    lo, hi = F(789, 1000), F(79, 100)
    assert 2*lo*bessel_bounds(1, lo)[0] > (2*lo-1)*bessel_bounds(0, lo)[1]
    assert 2*hi*bessel_bounds(1, hi)[1] < (2*hi-1)*bessel_bounds(0, hi)[0]
    assert 2*pi_upper*hi*bessel_bounds(0, hi)[1]**2 < (
        F(59, 50)*exp_bounds(lo)[0])**2
    assert F(59, 50)*exp_bounds(F(1, 21))[1] < gram
    assert exp_bounds(F(1))[1] / 2 < gram**2
    print("Gram majorant and Bessel maximum passed")

    assert exp_bounds(F(1, 6))[1] < 1 + correction
    assert exp_bounds(F(1, 6) - F(2, 25))[1] < F(15, 13)
    assert 2*pi_upper*F(3, 2)**3 < peak**2*exp_bounds(F(3))[0]
    start, stop = F(427, 500), F(15, 16)
    assert 2*pi_upper*start < peak**2*exp_bounds(2*start)[0]
    assert start*(1 - start/16) > F(4, 5)
    print("Binomial peak and central probability passed")

    q0, upper = F(73, 100), F(171, 200)
    assert start**2 < q0 < upper**2
    h = F(15, 16)*q0
    assert h/(2-upper) < F(3, 5)
    assert 1 + upper/(2*(2-upper)) < F(7, 5)
    assert (1-q0**2)*exp_bounds(h/(2-start))[0]**2 > gram**2
    print("Low singular value overlap passed")

    joint = gram*peak**2
    for w in (start, stop):
        assert 1-w**4 > (joint*(2*(1-w)+F(5, 22)))**2
    assert 1-stop**4 > (2*(1-stop)*joint*(1+10*correction))**2
    assert F(3, 50)*(1-F(3, 50)) > F(1, 20)
    assert F(1, 10)+2*F(3, 50)**2 < F(11, 100)
    assert F(89, 100)**2 > F(1, 2)
    assert peak**2 < F(1, 4)*2*3*F(4, 5)
    print("High singular value overlap and concentrated case passed")


if __name__ == "__main__":
    verify()
