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


def restricted():
    a, b = Q(9, 2), Q(403, 1000)
    k, m, theta = 10**5, 2*10**9, Q(2, 10**5)
    defect = Q(1, k) + Q(8, 10**6) + 4*b/10**6
    require(defect < theta)
    require(4*theta + 2*b*(a+a*a/6)/m < Q(86, 10**6))
    require(R(a, 1) + Q(86, 10**6) < Q(19, 1000))
    require(2*theta + 2*b*9/m < Q(8, 10**5))
    require(1-2*b+2*theta < Q(195, 1000))
    require(Q(195, 1000)*Q(56, 100)/4 < Q(29, 1000))
    print("Restricted comparison and error bounds passed.")

    # Lower endpoint for A, upper bound for both absolute values of U.
    z = Q(34, 100)
    for j in range(51):
        x = Q(j, 100)
        c, s = trig(a*x, 0), trig(a*x, 1)
        A = x*s[0] + c[0]/a
        U = z*Q(98, 1000) + x*max(abs(t+z) for t in c)
        require(A > 0 and A*A-U*U > Q(305, 10000))
    require(2*(3**2 + 1*15 + 4**2 + 1*20) <= 120)
    require(Q(305, 10000)-Q(120, 8*100**2) >= Q(29, 1000))
    print("Derivative comparison at 51 nodes passed.")

    # Small x, then both pieces of the lower bound for H.
    require(a*a*(36-a*a)/24 - a*a*6**4/720/16 > 10)
    require((a*a/3)**2/16 < 3)
    for part, indices in enumerate([range(25, 76), range(75, 101)]):
        for j in indices:
            x = Q(j, 100)
            c, s = trig(a*x, 0), trig(a*x, 1)
            f = max(abs(x*c[0]-s[1]/a), abs(x*c[1]-s[0]/a))
            term = (1-trig(6*x, 0)[0]) if part == 0 else 2
            lower = 1-c[1] - (a/6)**2*term
            require(Q(56, 100)*lower - f*f > Q(14, 1000))
    require(Q(56, 100)*2*a*a + 2*(a*a + (1+1/a)*(a+a*a)) < 130)
    require(Q(14, 1000)-Q(130, 8*100**2) > 0)
    print("Surplus comparison at 51 + 26 nodes passed.")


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
    restricted()
