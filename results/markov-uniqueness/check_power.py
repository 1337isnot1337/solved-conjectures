"""Check identities and constants in power-bounds.md by exact polynomial interpolation."""

from itertools import product
from math import gcd


def norm_tests(a, b, c, d, M, q):
    A, A1 = b*d - a*c, 3*M*a*c - b*c - a*d
    B, B1 = b*c - a*d, 3*M*a*d - a*c - b*d

    def norm(u, v):
        return u**2 + v**2 - 3*M*u*v

    first, second = norm(a, b), norm(c, d)
    for u, v in ((A, A1), (B, B1)):
        assert (norm(u, -v) - first*second) == 0
    assert (A*B - c*d*first + a*b*second) == 0
    assert ((b-d)*(3*M*c-b-d) - (c-a)*(3*M*b-c-a)
                  - second + first) == 0

    for sign in (1, -1):
        D = 3*M + 2*sign
        S, W = b + sign*a, d + sign*c
        assert (S**2 - D*(a*S-sign*a**2) - first) == 0
        for tau in (1, -1):
            # Clear q and substitute D*k = q*(S+tau*W).
            K = q*(S + tau*W)
            lhs = (2*K - D*q*(a+tau*c))*S
            # Here lhs is D*n*S. The k^2*D^2/q term is K*(S+tau*W).
            rhs = K*(S + tau*W - tau*c*D) - D*sign*q*(a**2-c**2)
            assert (lhs-rhs-q*(first-second)) == 0


def rounding_tests(a, c, q, z, h):
    def f(j, u):
        return u**2 - 3*j*u + 1

    for tau in (1, -1):
        t = q**2*f(a, h)
        L = q**2*(3*c - tau*(2*h-3*a))
        R = t - q**2 + L*z
        J = 3*c*t - tau*(2*h-3*a)*q**2
        assert (R - q**2*(f(a, h-tau*z)-f(c, z))) == 0
        assert ((3*c-z)*R - J + (t-q**2)*z + L*f(c, z)) == 0


def divisions():
    # These are test inputs for one norm equation, not Markoff collisions.
    signs = set()
    for x, y, T, M in [(2, 9, 5, 10), (2, 3, 13, 1586),
                       (8, 9, 145, 2*145*7057)]:
        assert gcd(x, y) == 1 and M % T == 0 and M % 3 != 0
        assert x*x + y*y + 3*M*x*y == T**4
        u, rem = divmod(x*x + y*y, T)
        assert rem == 0
        v, rem = divmod(u**4 - x**6, y)
        assert rem == 0 and v != 0 and (v*v + x**10) % u == 0
        signs.add(v > 0)
        assert y**2 <= 2*x**12*u**7
        assert T**7 <= 256*(x*y)**12 and 256*T**41 > (3*M)**12
    assert signs == {False, True}


if __name__ == "__main__":
    # Both groups consist of polynomial identities. Each variable has
    # degree at most three after substitution. Four values per variable
    # suffice by the univariate root bound applied one variable at a time.
    for args in product(range(1, 5), repeat=6):
        norm_tests(*args)
    for args in product(range(1, 5), repeat=5):
        rounding_tests(*args)
    divisions()
    assert 2*61*2 < 256
    assert 153*256**4 < 2*10**12 and 2232*122**3 < 10**12
    print("Polynomial identities, both quotient signs and numerical constants passed.")
