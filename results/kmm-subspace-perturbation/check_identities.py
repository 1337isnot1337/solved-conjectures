"""Exact symbolic and rational checks for the off-diagonal perturbation proof."""
from fractions import Fraction as F

from sympy import symbols, cancel, Rational as R


def algebra():
    r, h, z, v = symbols("r h z v")
    g = 2*h - 1 + h*(h-2)/(r+1)
    equalities = [
        (g, ((h-1)*(h+2*r+1)+r)/(r+1)),
        ((r+1)/((h-1)*(h+2*r+1)),
         (1/(h-1)-1/(h+2*r+1))/2),
        ((r+1)**2-(r+R(1, 2))**2, r+R(3, 4)),
        (4*(r+h)**2*g-(3+(3+2*r)*g)*(2*r+1+g),
         h*(h-2)*(h+2*r)*(2*r+1)*(h+2*r+2)/(r+1)**2),
        ((r+R(1, 2))+(2*h-1)/2, r+h),
        ((v*v/2-R(3, 8))*4/(3+2*r), -2*(R(3, 4)-v*v)/(3+2*r)),
        ((r+1)**2/(2*r+2), R(1, 4)+(2*r+1)/4),
        (R(3, 4)+(3+2*r)*z/4-(R(1, 4)+(2*r+1)*z/4), (1+z)/2),
    ]
    for lhs, rhs in equalities:
        assert cancel(lhs-rhs) == 0
    # Weighted square completion with w normalized to one and real w'=z.
    # An imaginary part adds the same quadratic term to each side.
    s, a = symbols("s a")
    scale = 1+a/(2*r+1)
    assert cancel((s-z)**2+a*z*z/(2*r+1) -
                  (scale*(z-s/scale)**2+s*s*a/(2*r+1+a))) == 0
    print("Nine symbolic identities passed.")


def test_intervals():
    count, comparisons = 0, 0
    for D in (F(10001, 10000), F(5, 4), F(2), F(17, 3)):
        for widths in ((0,)*15, (0, 1, 2, 3, 20, 0, 0, 700),
                       (0, F(1, 23), 1, F(7, 13), 1, 1, F(1, 2))):
            intervals = []
            left = F(0)
            for length in widths:
                intervals.append((left, left+length))
                left += length+2*D
            for k, (lo, hi) in enumerate(intervals):
                for s in (lo, (lo+hi)/2, hi):
                    total = F(0)
                    for j, (a, b) in enumerate(intervals):
                        if j == k:
                            continue
                        r = (b-a)/2
                        h = max(a-s, s-b)
                        g = 2*h-1+h*(h-2)/(r+1)
                        assert h >= 2*D and g >= 3
                        assert 1/g <= (1/(h-1)-1/(h+2*r+1))/2
                        comparisons += 1
                        total += 1/g
                    assert total <= 1/(2*D-1) < 1
                    count += 1
    print(count, "row sums and", comparisons, "individual weights passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    algebra()
    test_intervals()
