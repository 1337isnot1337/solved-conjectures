"""Symbolic substitutions in price-balance.md. Run with Python 3 and SymPy."""

from sympy import expand, symbols


def check(expr):
    assert expand(expr) == 0, expr


M, L, P, b, k, r, n, v = symbols("M L P b k r n v")
aa, ab, bb = symbols("aa ab bb")
R, Y = k * r - L, 1 - L - k * (1 - r)
G, J, D = P - L, M - P, M - L
f = 1 - 1 / v**2
delta = R + Y - D
check(R - Y - (k - 1))
check(k * r - M + Y - delta)
check(R - k * (1 - r) + L - k * (2 * r - 1))

# Integrate q-L = R-W rho+W eta. The two mixed terms agree.
dr = R * (D - R) + aa - ab
dy = Y * R - ab + bb
check(dr + dy - R * delta - (2 * dr - aa + bb))
# Direct expansion using W pi = r, nu = k pi - rho + eta.
check(b - k*r + R*M - Y*L - (dr + dy)
      - (b - 2*k*r + k**2*r - aa + 2*ab - bb))

# Slope in the mass n of labels above P in (3).
check(J - (J - G) * f - (G + (J - G) / v**2))

a, c, h, eps, d = symbols("a c h eps d")
check(2*d - (2*a*c + 2*a*eps + 2*h*(d-J*c))
      - (2*c*(J-a) - 2*a*eps + 2*(1-h)*(d-J*c)))
check((R-J)**2/2 - 2*c*(R-c-J) - (R-J-2*c)**2/2)

lam, pi, nu = symbols("lam pi nu")
check(lam*v*pi - nu - (v-1)*(lam*pi + nu) - v*(lam*pi/v - nu))
check(lam*v*pi - nu - (v**2-1)*nu - v**2*(lam*pi/v - nu))
print("Price balance substitutions passed.")
