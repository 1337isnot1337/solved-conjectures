"""Rational checks for rotation.md. This does not construct the two rulers."""

from fractions import Fraction as Q
from math import factorial

R, P, w, h, e, a, b = map(Q, (".484", ".589", "2.6", ".596", "1.425", "2.0712", "-1.0738"))


def bounds(x, odd):
    """Sine (odd = 1) or cosine (odd = 0) on [0,2] by alternating tails."""
    assert 0 <= x <= 2
    terms = [(-1)**j * x**(2*j+odd) / factorial(2*j+odd) for j in range(13)]
    return sum(terms[:-1]), sum(terms)


def cross():
    assert R*w*bounds(w/4, 0)[0] > Q("1.0017")
    assert 2*R*bounds(w/4, 1)[1] < Q(".5859")
    for x in (h, h+w/2):
        lo, hi = bounds(x, 0)
        upper = 2*R**2 + P**2 - 2*R*P*lo
        lower = 2*R**2 + P**2 - 2*R*P*hi
        assert Q(".5860")**2 < lower < upper < Q(".999")**2
        assert (w*R*P*bounds(x, 1)[0])**2 > Q(".703")**2 * upper
    assert e*Q(".703") > Q("1.001")
    assert e/2 < Q(".713")
    assert P**2*e**2/R < Q("1.46")


def profile():
    # f(z) = a(1-cos(2z))/(2z) + b sin(2z)/2 - z.
    zmax = w/4
    c = [(-1)**j * 4**j * (2*a/factorial(2*j+2) + b/factorial(2*j+1))
         for j in range(8)]
    c[0] -= 1
    tail = zmax * (2*zmax)**16 * (2*abs(a)/factorial(18) + abs(b)/factorial(17))
    derivative = sum((2*j+1)*abs(v)*zmax**(2*j) for j, v in enumerate(c))
    n = 2048
    largest = Q(0)
    for i in range(n):
        x = zmax*(2*i+1)/(2*n)
        y = Q(0)
        for v in reversed(c):
            y = y*x*x + v
        largest = max(largest, abs(x*y))
    assert 1-zmax*zmax/6 > Q(".9")
    error = (largest + derivative*zmax/(2*n) + tail) / Q(".9")
    print("Upper bound on the profile error in millionths", -(-10**6*error//1))
    assert error < Q(".0005")
    assert Q("1.0017") - 2*Q("1.46")*Q(".0005") > 1


if __name__ == "__main__":
    cross()
    profile()
    print("Verified the scalar inequalities for the conditional reduction.")
