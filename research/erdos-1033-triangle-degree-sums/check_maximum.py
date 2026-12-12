"""Symbolic checks for maximum-neighborhoods.md. Python 3 with SymPy."""
from sympy import Rational, cancel, diff, discriminant, symbols


def equal(left, right):
    if cancel(left - right) != 0:
        raise ArithmeticError((left, right))


a, c, s, y, C, x, L, h, E, gap, R, l = symbols("a c s y C x L h E gap R l")
k = 1-a
t = a+c
D = y-2*t
rho = s/(s+c)
mu = 4*c/(3*c+s)
half = Rational(1, 2)
cost = 2*(C+1)*x**2 + 6*C*(1-x)
equal(cost-2*(C+x), 2*(x-1)*((C+1)*x-2*C))
low = cost*(3*C+1)-8*C*(C+x)
equal(discriminant(low, x), 4*C*(C-1)*(21*C**2+31*C+12))
equal(a*D-gap+k*t+rho*(a*(k-D)+gap+E),
      2*a*k+k*c-(1-rho)*a*(k-D)+rho*E-(1-rho)*gap)
Q = 2*a*k+k*c-a*(k-D)/L
equal(diff(Q, c), k-2*a/L)
equal(Q.subs(c, (y-half)/2-a),
      half-k*(3*half-y)/2+(1-1/L)*a*(half-a))
equal(Q.subs(c, (y-1-a)/2), k*(y+2-3*k)/2)
if not 5*Rational(36, 1000)/16 > Rational(1, 96):
    raise ArithmeticError("small-ratio endpoint")

U, V, W, F = 2+1/L, 1+2/L, 8*(L-1)**2/(L+2), 2+(y-1)/L
equal((2*s**2*mu).subs(s, c*(L-1)), W*c**2)
equal(Q-W*c**2, F*a+c-U*a**2-V*a*c-W*c**2)
poly = 2*W*((6-4*y)*L-(y-1)**2)-L**2+2*y*L+4*(y-2)
equal(poly, L**2*(4*U*W-V**2-2*(W*F**2+U-V*F)))
equal((15625*(L+2)*poly).subs({L: h+2, y: Rational(1464, 1000)}),
      20375*h**3+10926*h**2+852*h+176)
equal(diff((R-k*l)/(s-l), l, 2), 2*(R-k*s)/(s-l)**3)
equal(half-D*(1-D)-D*t,
      half-(2+y)**2/24+3*half*(D-(2+y)/6)**2)
print("Maximum-neighborhood scalar and correction identities passed.")
