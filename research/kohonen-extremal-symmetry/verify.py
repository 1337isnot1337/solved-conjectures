"""Rational enclosures for the two trigonometric inequalities in the proof."""
from fractions import Fraction as Q
from math import factorial


def require(assertion):
    if not assertion:
        raise ArithmeticError("failed enclosure")


def trig(x, parity):
    """Taylor polynomial through degree 60 and the Lagrange error."""
    x = Q(x)
    require(0 <= x <= Q(27, 2))
    value = sum((-1)**(j//2)*x**j/factorial(j)
                for j in range(parity, 61, 2))
    error = x**61/factorial(61)
    return value-error, value+error


def R(t, side):
    t = Q(t)
    return Q(194, 1000) + Q(806, 1000)*trig(t, 1)[side]/t


def F(t):
    t = Q(t)
    return R(t, 0) - Q(19, 1000)*(2*t/9)**2


def G(y):
    y = Q(y)
    return (trig(27*y/2, 0)[0] + Q(22, 15)*trig(6*y, 0)[0]
            - Q(3, 4)*trig(9*y, 0)[1])


def check():
    # The finite-to-continuous comparison in the text.
    b, b0, eps = Q(403, 1000), Q(402995, 10**6), Q(8, 10**5)
    K, m, d = 10**5, 2*10**9, Q(1, 10**6)
    require(b0*K**2/2 >= m)
    require(18*d + Q(4, K) + 9*b0/m + 4*(b-b0) < eps)
    require(Q(9, 2) + Q(9, 2)**2/6 <= 9)
    print("Finite comparison passed.")
    require(trig(Q(9, 4), 1)[0] > Q(3, 4))
    require(R(Q(9, 2), 1) + eps < Q(19, 1000))
    require(R(3, 1) + eps < Q(1, 4))
    require(R(9, 1) + eps < Q(481, 1000)**2)
    require(F(6) > Q(350, 1000)**2)
    require(F(Q(27, 2)) > Q(266, 1000)**2)
    print("Six pointwise trigonometric bounds passed.")

    fmin, i = min((F(Q(i, 4)), i) for i in range(24, 55))
    require(fmin > Q(5, 1000))
    require(Q(806, 3000) + 2*Q(19, 1000)*Q(2, 9)**2 < Q(28, 100))
    require(Q(5, 1000) - Q(28, 100)*Q(1, 4)**2/8 > 0)
    print("31 frequency nodes, minimum lower endpoint at", Q(i, 4))

    gmin, j = min((G(Q(j, 100)), j) for j in range(51))
    require(gmin > -Q(402, 1000))
    require(Q(27, 2)**2 + Q(22, 15)*36 + Q(3, 4)*81 < 300)
    require(-Q(402, 1000) - 300*Q(1, 100)**2/8 > -Q(41, 100))
    print("51 support nodes, minimum lower endpoint at", Q(j, 100))

    upper = -Q(266, 1000) - Q(22, 15)*Q(350, 1000) + Q(3, 4)*Q(481, 1000)
    require(upper < -Q(41, 100))
    print("Incompatible expectation bounds:", upper, "and", -Q(41, 100))


if __name__ == "__main__":
    check()
