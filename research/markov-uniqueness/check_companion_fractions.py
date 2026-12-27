"""Exact algebra for the companion bound. Requires Python 3 and SymPy.

Only the identities are checked here. The proof of the inequalities and
the application to Markoff triples are in the accompanying argument.
"""

from itertools import product

from sympy import cancel, symbols


a, b, c, d, M, k, q, x, y, m = symbols("a b c d M k q x y m")


def zero(expression):
    if cancel(expression) != 0:
        raise AssertionError(expression)


def f(j, u):
    return u**2 - 3*j*u + 1


def markoff(j, w):
    return j**2 + w**2 + M**2 - 3*j*w*M


def common_quadratic(s, u):
    eta = 2*s*u/(3*M)
    R = 3*a - 2*b/M
    T = 3*c - 2*d/M
    G = (R - eta*T)/(1 - eta**2)
    H = (T - eta*R)/(1 - eta**2)
    h = 3*(b + s*a + u*(d + s*c))/(3*M + 2*s)
    zero(G**2 - H**2 - 9*(a**2 - c**2)
         - 4*(markoff(a, b) - markoff(c, d))/(M**2*(1 - eta**2)))
    zero(G + u*H - 3*(a + u*c) + 2*h)
    zero((3*c - H)/2 - d/M - eta*G/2)
    zero(H*(9*M**2 - 4)/3 - 3*M*(3*c*M - 2*d) + 2*s*u*(3*a*M - 2*b))


def fractions(u):
    h = 3*k/q
    A = a*q - 2*k
    B = q*(q*c + u*A)
    t = q**2*f(a, h)
    ell = c*t + u*q*A
    N = 9*c*ell + q**2 - t
    beta = (q**2 - t)/(3*B)
    zero(f(a, h - u*beta) - f(c, beta))
    zero(ell - B*(1 - 3*c*beta))
    zero(N - 3*B*(3*c - (9*c**2 - 1)*beta))
    E = t - 9*u*A*ell/q
    v = t - 9*u*a*ell
    zero(E*q**2 - N*t + 9*ell**2 - t**2)
    zero(v - E + 18*u*k*ell/q)
    zero(9*A**2 - (9*a**2 - 4)*q**2 - 4*t)
    zero(t**2 - 9*(9*a**2 - 4)*ell**2 - E*(2*t - E) - 36*t*ell**2/q**2)

    delta = q - 9*a*k
    zero(t - q*delta - 9*k**2)
    zero(v - delta**2 - 9*(k**2 - a*(u*ell - k*delta)))
    zero(9*k*(q*A - k*delta) - q*(q**2 + q*delta + delta**2) + (2*q + delta)*t)
    zero(delta**2*(q**2 + q*delta + delta**2)
         - (delta**4 - 9*k**2*delta**2 + 81*k**4)
         - t*(t - 18*k**2 + delta**2))


def second_case():
    # Here x = delta, y = tau*ell, Q = q, t = Q*x + 9*k^2.
    Q = 9*k**3/m + x
    t = Q*x + 9*k**2
    Y = k*x + m
    Nt = (Q**2*x**2 + 18*Q*k*y + 9*y**2 - t**2).subs(y, Y)
    zero(Nt - 9*(k**2*x**2 + 4*k*m*x + m**2 + 9*k**4))
    zero(Nt*x**2 - (9*k*m*x - 9*m**2)*t
         - 9*((k*x + m)*(k*x + 2*m)*x**2 + 9*m**2*k**2))


if __name__ == "__main__":
    for sign, tau in product((-1, 1), repeat=2):
        common_quadratic(sign, tau)
    for tau in (-1, 1):
        fractions(tau)
    second_case()
    print("Checked the rational identities for all sign choices and both final cases.")
