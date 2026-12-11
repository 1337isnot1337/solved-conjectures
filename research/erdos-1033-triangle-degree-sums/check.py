"""Exact checks for the cut proof. Run with Python 3 and SymPy 1.14."""
from sympy import Poly, Rational, cancel, diff, discriminant, symbols

y, L, a, c, r, h = symbols("y L a c r h")
lo, hi = map(Rational, ("1.46387722696", "1.46387722697"))
P = 384*y**7 + 1744*y**6 - 832*y**5 - 86712*y**4 + 379016*y**3 - 697963*y**2 + 617212*y - 215708


def check(condition):
    if not condition:
        raise ArithmeticError(condition)


def positive(expr):
    """Constant sign on the isolating interval, with no rounding."""
    poly = Poly(expr, y)
    check(poly.eval(lo) > 0 and poly.eval(hi) > 0)
    check(poly.count_roots(lo, hi) == 0)


check(P.subs(y, lo) < 0 < P.subs(y, hi))
positive(diff(P, y))
# Keep the sign tests well conditioned after polynomial reduction.
for _ in range(300):
    mid = (lo+hi)/2
    if Poly(P, y).eval(mid) < 0:
        lo = mid
    else:
        hi = mid
U, V, W, F = 2+1/L, 1+2/L, 2*(L-1)**2, 2+(y-1)/L
det = 4*U*W - V**2
Q = F*a+c-U*a**2-V*a*c-W*c**2
M = a*(1+a+2*c-y)
check(cancel(Q - (2*a*(1-a)+(1-a)*c-M/L-W*c**2)) == 0)
check(cancel(4*U*(Rational(1, 2)-Q) - (2*U*a+V*c-F)**2
             - (2*U-F**2) - 2*(F*V-2*U)*c - det*c**2) == 0)

R = 4*(L-1)**2*((6-4*y)*L-(y-1)**2)-L**2+2*y*L+4*(y-2)
check(cancel(R - L**2*(det-2*(W*F**2+U-V*F))) == 0)
check(discriminant(R, L).expand() == 4*P)
for poly, lower, upper in ((R, "1.51", "1.52"), (diff(R, L), "1.85053", "1.85055")):
    positive(-poly.subs(L, Rational(lower)))
    positive(poly.subs(L, Rational(upper)))

left, right = Rational("1.5"), Rational("1.52")
check(det.subs(L, left) < 0 < det.subs(L, right))
positive((2*U-F**2).subs(L, left))
positive((F*V-2*U).subs(L, right))
positive(12-(y+2)**2)
boundary = (L*(Rational(1, 2)-Q)).subs({L: 1+r, a: Rational(1, 2)-h-c, y: Rational(3, 2)-2*h})
check(cancel(boundary - r*(1+2*r+2*r**2)*c**2
             - (h-r*(Rational(1, 2)-3*h))*c - h*(Rational(1, 2)+h+2*r*h)) == 0)
check(Rational(".018")*(3+1/Rational(".52")) > Rational(".08"))
check(4*Rational(".018")*Rational(".518")*Rational("4.8") > Rational(".42")**2)
print("Scalar identities, discriminant and boundary signs verified.")


def enclose(expr, lower, upper):
    """Bound a rational function at y by reducing numerator and denominator modulo P."""
    num, den = (Poly(f, y).rem(Poly(P, y)) for f in cancel(expr).as_numer_denom())
    sign = 1 if den.eval(lo) > 0 else -1
    positive(sign*den.as_expr())
    positive(sign*(num.as_expr()-Rational(lower)*den.as_expr()))
    positive(sign*(Rational(upper)*den.as_expr()-num.as_expr()))


# Double root of a cubic with discriminant zero and distinct stationary points.
b3, b2, b1, b0 = Poly(R, L).all_coeffs()
L0 = cancel((9*b3*b0-b2*b1)/(2*(b2**2-3*b3*b1)))
enclose(L0, "1.85053", "1.85055")
A = cancel(((2*W*F-V)/det).subs(L, L0))
C = cancel(((2*U-V*F)/det).subs(L, L0))
D = cancel(y-2*A-2*C)
X = cancel(C*L0)
missing = cancel(A*(1-A-D)/X)
p = cancel(2*C-X+missing)
w = cancel(1-A-X-p)
for value, lower, upper in (
    (A, ".42727", ".42729"), (C, ".03833", ".03835"), (D, ".53264", ".53266"),
    (X, ".07094", ".07095"), (missing, ".24135", ".24137"),
    (p, ".24708", ".24710"), (w, ".25468", ".25470"),
):
    enclose(value, lower, upper)
print("All four masses and both partial weights are feasible.")

# The four partial derivatives in the degree-distribution argument.
a, p, x, w = symbols("a p x w")
gamma = (a-x-w/2)/(a+x)
beta = 1-x*(1+gamma)/p
value = gamma*(a*(p+w)-p*x)+beta*p*(a+x)+(x*(1+gamma)+w/2)*y
ba = (a*(p+w)-p*x+x*(y-a-x))/(a+x)
bx = y-ba-a-x
bw = (y-ba)/2
check(cancel(value-(a*ba+p*(a+x)+x*bx+w*bw)) == 0)
for mass, derivative in [
    (a, (1-gamma)*ba+(beta+gamma)*p+gamma*w),
    (p, (1+gamma)*a+(1-gamma)*x),
    (x, (1+gamma)*bx+(beta-gamma)*p),
    (w, bw+gamma*a),
]:
    check(cancel(diff(value, mass)-derivative) == 0)
# Use units of 1/100000 for the four masses and 1/1000 for the multipliers.
check(459*(42729+7095) < 1000*(42727-7095-25470//2))
check(460*(42727+7094) > 1000*(42729-7094-25468//2))
check(420*24708 > 1460*7095 and 418*24710 < 1459*7094)
check((459+580-18)*42727 > 582*(2*24710+25470))
check((459-18)*42727 > 582*24710 and 580-460 > 18)
print("Four derivatives and positive coefficients for all edge losses verified.")

# Regularization and the case of adjacent maximizers.
u, r, b, s, M = symbols("u r b s M")
half = Rational(1, 2)
tau = (r-u)/(r-b)
check(cancel(r-tau**2*(r-b) - ((1-tau)*r+tau*u)) == 0)
check(cancel(r-(r-u)**2/(r-half) - (half-2*(half-u)-(half-u)**2/(r-half))) == 0)
check(cancel(a**2/2+s*(3*b-2*M)+(1-a-s)*(a-s)-a*M
             - (a*(1-M)-a**2/2-s*(1-3*b+2*M-s))) == 0)
check(cancel(s*(1-3*b+2*M-s)-(2*M-1)*(2-3*b)-(s-2*M+1)*(2-3*b-s)) == 0)
threshold = Rational(".575")
check((2*threshold-1)*(2-3*Rational(".464")) > (1-threshold)**2/2)
print("Regularity identities and adjacent-maximizer bound verified.")
