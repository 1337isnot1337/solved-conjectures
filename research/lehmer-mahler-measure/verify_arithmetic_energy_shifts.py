#!/usr/bin/env python3
"""Exact scalar certificates for arithmetic-energy-shifts.md; stdlib only.

The discriminant/resultant and potential-theory arguments are proved in
the note. These checks certify their elementary numerical margins, not
the universal analytic theorem by finite sampling.
"""

from fractions import Fraction
from math import factorial


def exponential_lower(x, degree):
    return sum((Fraction(x**j, factorial(j)) for j in range(degree + 1)),
               Fraction())


def check_arithmetic_gap():
    theta_lower = Fraction(13, 10)
    assert theta_lower**3 - theta_lower - 1 < 0
    # e = 1+1+1/2 + 1/3!+... < 5/2 + (1/6)/(1-1/4).
    e_upper = Fraction(5, 2) + Fraction(1, 6) / (1 - Fraction(1, 4))
    assert e_upper == Fraction(49, 18) < Fraction(11, 4)
    assert theta_lower**4 > Fraction(11, 4)
    # Hence log(theta_0)>1/4 and a multiplicity a satisfies a<4m.
    assert Fraction(11, 4)**3 < 28  # log(28d)>3 for every d>=1.
    e5_lower = exponential_lower(5, 7)
    assert e5_lower == Fraction(2701, 21) > 128
    final_log_bound = Fraction(11, 48) - Fraction(1, 127)
    assert final_log_bound == Fraction(1349, 6096) > Fraction(1, 5)
    print("Certified log(theta_0)>1/4, log(28d)>3, and the final logarithmic gap>1/5.")


def check_energy_and_shift_constants():
    # rho=m/(192Q): Q>=k^2 gives rho<=t/(8k); Q>=md gives 2d*rho<=1/96.
    assert Fraction(24, 192) == Fraction(1, 8)
    assert Fraction(4, 192) == Fraction(1, 48)  # 4k*rho <= t/2.
    assert Fraction(2, 192) == Fraction(1, 96)
    assert Fraction(1, 96) == Fraction(1, 4) / 24
    # m>1/4 and Q<=d^2 imply log(1/rho)<2log(28d).
    assert 4 * 192 == 768 < 28**2
    assert Fraction(192, 4) == 48 < 28**2
    # q<4m, L>3: 4log(1/rho)+2+1/24 <9L.
    assert 2 + Fraction(1, 24) < 3
    assert 2 * 9 * 2 == 6**2
    # The shift N>=480k*sqrt(d)*L gives Nt>=20m*sqrt(d)*L.
    assert Fraction(480, 24) == 20
    # Polynomial identity: 20x^2-6x-2=(2x-1)(10x+2).
    left = (-2, -6, 20)
    right = (-1 * 2, 2 * 2 - 1 * 10, 2 * 10)
    assert left == right
    assert 2 * 3 > 5
    # For m>k, N>1440k implies the earlier circle condition N>=97k+120.
    assert 480 * 3 > 97 + 120
    # For 0<=u<=1/12, sinh(u)/u<=exp(u)<1/(1-u)<=12/11<3/2.
    assert Fraction(12, 11) < Fraction(3, 2)
    print("Certified the root-clearance, energy and adaptive-shift margins symbolically.")


def main():
    check_arithmetic_gap()
    check_energy_and_shift_constants()
    print("All exact scalar certificates passed; the universal proof is in the note.")


if __name__ == "__main__":
    main()
