"""Exact checks of the second modular determinant and counting exponents."""

from fractions import Fraction
from math import gcd
from random import Random

from check_triple_determinant import determinant


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value*x + coefficient
    return value


def check_second_determinant():
    rng = Random(20833)
    count = 0
    for p, q in ((19, 23), (23, 29), (29, 31), (31, 37), (37, 41), (41, 43)):
        modulus = (p*q)**2
        linear = [rng.randint(-50, 50) for _ in range(10)]
        constant = [rng.randint(-50, 50) for _ in range(18)]
        quadratic = [rng.randint(-50, 50) for _ in range(2)]
        # The two prime-local column bases may use different pivot columns.
        linear[-1] = p
        eligible = [x for x in range(180) if gcd(evaluate(linear, x), modulus) == 1]
        rows = []
        for x in rng.sample(eligible, 68):
            a = evaluate(linear, x)
            b = evaluate(constant, x)
            c = evaluate(quadratic, x)
            inverse = pow(a, -1, modulus)
            z = -b*inverse % modulus
            carry, remainder = divmod(a*z+b, modulus)
            assert remainder == 0
            lift = -(carry+c*z*z)*inverse % modulus
            z += modulus*lift + modulus**2*rng.randrange(4)
            assert (a*z+b+modulus*c*z*z) % modulus**2 == 0
            rows.append([x**i for i in range(38)] + [z*x**i for i in range(30)])
        minor = determinant(rows)
        assert minor and minor % modulus**33 == 0
        count += 1
    print(f"{count} nonzero two-stage determinant checks passed")


def check_exponents():
    a_top = Fraction(8109, 20000)
    eta = Fraction(1, 100000)
    width2 = Fraction(2, 125)
    i_limit = Fraction(37, 18)
    j_limit = Fraction(43, 18)
    k_limit = Fraction(1627, 162)
    assert 2*i_limit/k_limit < Fraction(42, 100)
    assert 2*j_limit/k_limit < Fraction(48, 100)
    count = 0
    for step in range(251):
        a = Fraction(2, 5) + (a_top-Fraction(2, 5))*Fraction(step, 250)
        b = 1-a
        for sigma in (2*b/3, a):
            for gamma in (b/3, a/2):
                kappa, nu, mu = 2*sigma, 1-2*gamma, 1-2*sigma
                width = (kappa*i_limit-nu*j_limit)/k_limit-eta
                assert width2 < width < Fraction(1, 40) < b/3
                assert 1138*width2 + 30*mu < 33*kappa
                gains = (
                    2*width/3,
                    width-width*mu/(2*mu+2*width),
                    width-width*mu/(mu+10*width),
                    width-mu/18,
                    width2,
                )
                assert sigma + gamma - min(gains) < b
                count += 1
    print(f"{count:,} exact prime-box exponent checks passed")


if __name__ == "__main__":
    check_second_determinant()
    check_exponents()
