"""Exact degree-three density expansions and a finite fair-word comparison."""

from collections import defaultdict
from fractions import Fraction as F
from math import factorial


# Tuples are ordinary coefficients modulo s^4.
def poly(*values):
    return (tuple(map(F, values)) + (F(0),) * 4)[:4]


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def mul(left, right):
    return tuple(sum(left[j] * right[i-j] for j in range(i+1)) for i in range(4))


def scale(c, value):
    return tuple(c * x for x in value)


def power(value, n):
    result = poly(1)
    for _ in range(n):
        result = mul(result, value)
    return result


def exp_zero(value):
    assert value[0] == 0
    return add(*(scale(F(1, factorial(i)), power(value, i)) for i in range(4)))


def density(x, even_moments, dilation_squared):
    # Write z=sqrt(s)*x. Expand cosh(z*c*D) and exp(-s*c²*D²/2) separately.
    exponent = mul(poly(0, 1), dilation_squared)
    terms = []
    for k in range(4):
        for j in range(4-k):
            factor = F(x**(2*k), factorial(2*k)) * F((-1)**j, 2**j * factorial(j))
            terms.append(scale(factor, mul(power(exponent, j+k), even_moments[j+k])))
    sqrt_one_plus_s = poly(1, F(1, 2), F(-1, 8), F(1, 16))
    gaussian = exp_zero(scale(F(-x*x, 2), poly(0, 1, -1, 1)))
    return mul(mul(sqrt_one_plus_s, gaussian), add(*terms))


def check_moments():
    base = (poly(1), poly(1), poly(3), poly(9))
    bias_fourth = poly(3, F(-9, 5))
    adjusted = (poly(1), poly(1), bias_fourth, power(bias_fourth, 2))
    two = poly(F(1, 48), F(-1, 160))
    one = add(poly(F(1, 2)), scale(-4, two))
    fair_moments = [poly(1)] + [scale(2**j, add(one, scale(4**j, two))) for j in range(1, 5)]
    assert [m[0] for m in fair_moments] == [1, 1, 3, 14, 92]
    epsilon = F(83, 564480)
    w = F(113, 196)
    three = poly(epsilon)
    two_seven = poly(F(1, 48)-6*epsilon, -w/160)
    one_seven = add(poly(F(1, 2)), scale(-4, two_seven), scale(-9, three))
    seven_moments = [poly(1)]
    gaussian_moment = 1
    for j in range(1, 10):
        gaussian_moment *= 2*j-1
        moment = scale(2**j, add(one_seven, scale(4**j, two_seven), scale(9**j, three)))
        seven_moments.append(moment)
        assert moment[0] <= gaussian_moment
        assert (moment[0] == gaussian_moment) == (j in (1, 2, 5))
    assert seven_moments[3][0] == 15-w
    assert seven_moments[2][1] == -3*w/10
    assert 15-(945*F(1, 4)+3900-2016)/147 == w
    for x in range(6):
        h3 = x**3 - 3*x
        h6 = x**6 - 15*x**4 + 45*x*x - 15
        assert density(x, base, poly(1)) == poly(1, 0, 0, F(-h6, 120))
        assert density(x, adjusted, poly(1, 0, F(-3, 10))) == poly(1, 0, 0, F(6-h3*h3, 120))
        assert density(x, fair_moments, poly(1, 0, F(-1, 20))) == poly(1, 0, 0, F(6-h3*h3, 720))
        assert density(x, seven_moments, poly(1, 0, -w/20)) == poly(1, 0, 0, w*F(6-h3*h3, 720))


def distribution(digits, n):
    # Horner recursion in Z[X]/(X²-X-1).
    masses = {(0, 0): F(1)}
    for _ in range(n):
        next_masses = defaultdict(F)
        for (a, b), mass in masses.items():
            for digit, probability in digits.items():
                next_masses[(b+digit, a+b)] += mass * probability
        masses = next_masses
    assert sum(masses.values()) == 1
    return masses


def check_fibers():
    fair = {-1: F(1, 4), 0: F(1, 2), 1: F(1, 4)}
    comparator = {-2: F(1, 96), -1: F(5, 24), 0: F(9, 16), 1: F(5, 24), 2: F(1, 96)}
    for length in (1, 3, 6):
        f = distribution(fair, length)
        g = distribution(comparator, length)
        assert max(f.values()) == f[(0, 0)] <= g[(0, 0)]


if __name__ == '__main__':
    check_moments()
    check_fibers()
    print('Verified four cubic expansions, five- and seven-point Gaussian moment bounds, and finite residue comparisons.')
