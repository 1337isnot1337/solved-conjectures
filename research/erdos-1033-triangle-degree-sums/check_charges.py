"""Check the algebra in charges.md. Run with Python 3 and SymPy."""
from sympy import Rational, cancel, discriminant, symbols


def equal(left, right):
    if cancel(left - right) != 0:
        raise ArithmeticError((left, right))


c, s, u, R, C, x = symbols("c s u R C x")
rho = s/(c+s)
f = u/(c+u)
equal(u - (c-u)*f, 2*u*f)
equal(u - (c-u)*rho, 2*s*rho + (1+rho)*(u-s))
R0 = (C+1)/(2*C+3)
for mu, target in [(1, -(C+2)*(7*C-2)), (7*C/2, 4*C*(4*C+9)*(7*C-2))]:
    cost = 2*u*f + 3*s*R*(rho-f) - 2*s*rho*R*mu
    poly = 2*(C+1)*x**2 + R*(3*C*(1-x) - 2*mu*(C+x))
    equal(cost.subs({u: s*x, c: s*C}) * (C+x)*(C+1)/s, poly)
    equal(discriminant(poly.subs(R, R0), x) * (2*C+3)**2/(C+1)**2, target)

a, L, y, h, delta = symbols("a L y h delta")
U, V, W, F = 2+1/L, 1+2/L, 7*(L-1), 2+(y-1)/L
M = a*(1+a+2*c-y)
equal(2*a*(1-a) + (1-a)*c - M/L - 7*c**2*(L-1),
      F*a+c-U*a**2-V*a*c-W*c**2)
measure = L**2 * (4*U*W - V**2 - 2*(W*F**2 + U - V*F))
equal(measure.subs({y: Rational(3, 2)-delta, L: h+Rational(9, 2)}),
      (56*delta-1)*h**2 + (460*delta-14*delta**2-Rational(19, 2))*h
      + 918*delta-49*delta**2-21)
lo, hi = Rational(36, 1000), Rational(37, 1000)
if min(56*lo-1, 460*lo-14*hi**2-Rational(19, 2), 918*lo-49*hi**2-21) <= 0:
    raise ArithmeticError("coefficient signs")
print("Missing-neighbor charge and scalar checks passed.")
