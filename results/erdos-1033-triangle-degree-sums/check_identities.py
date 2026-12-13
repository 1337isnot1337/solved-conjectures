"""Cross-check the scalar identities of the triangle degree-sum proof."""
from sympy import Matrix, Rational as Q, cancel, diff, discriminant, symbols


def zero(expr):
    if cancel(expr) != 0:
        raise ArithmeticError(expr)


# Two-neighborhood theorem, the threshold choice with 0 < W < 4 min(m,u).
m, u, r, W = symbols("m u r W")
den = 16*m*u-W**2
aa, bb = W*(4*u-W)/den, W*(4*m-W)/den
value = (8*m*u*W-(m+u)*W**2)/den
zero(2*m*aa-W*(1-bb)/2)
zero(2*u*bb-W*(1-aa)/2)
zero(m*aa**2+u*bb**2+W*(1-aa)*(1-bb)/2-value)
zero(m*(2*value-W)+(m+u-value)*W**2/(8*u))
v = symbols("v")
F = 1-(m-v)*(1-r)/(m+u*r-W/2)
for sign in [-1, 1]:
    gap = 2*m*sign*(F-r)+2*u*(1-r*F)-W*(1-F)-2*(u-v)*(1+sign*r)
    if sign < 0:
        zero(gap)
    else:
        zero(gap*(m+u*r-W/2)-2*(m*(2*v-W)+(m+u-v)*r*(W-2*u*r)))

# Two-block scalar bound, including the exceptional Bernstein coefficients.
y, z, t, h, a, b, d, e, S, Y = symbols("y z t h a b d e S Y")
delta = Q(3, 2)-y
Z, U, G = Q(3, 4)+h**2, Q(3, 4)+h/2, Q(3, 4)-h/2
p = Q(1, 2)-t
u, g = z+(t+delta)/2, (z-t+delta)/2
s, w, x = z*S, z*Y, z*(1+S)
A, B = 1-a**2, 1-d**2
R, V = A+b**2, B+e**2
C = 2+R*S+V*Y
K = A*S+B*Y+(A*B-(1-a)*(1-b)*(1-d)*(1-e))*S*Y
A0 = x-s*a**2
expr = w*((A0-g)*B-g*e**2-s*(1-a)*(1-b)*(1-d)*(1-e))-A0*(u-z)-s*u*b**2-z*u-t**2
zero(expr.subs(t, z*(h-Q(1, 2)))/z-(z*(K-Z-U*S*R-G*Y*V)-delta*C/2))
zero(expr.subs({a:0, b:1, d:0, e:0})-(x*(w-u+z)-p*z/2)
     -(p*z/2-t**2-u*x-g*w))
q = 2*r*(2*u*z*r+g*(p/r+2*(u-z))-p*z+2*t**2)
H = Matrix([[diff(q, i, j) for j in (z, t)] for i in (z, t)])
zero(H.det()-(4*r**3*(9-r)+11*r**2+6*r-1))
lin = Matrix([diff(q, i).subs({z:0,t:0}) for i in (z, t)])
pol = 4*delta**2*r**2*(2*r-1)**2-8*delta*r**3-20*delta*r**2+2*r**2-2*r+1
zero(2*H.det()*q.subs({z:0,t:0})-(lin.T*H.adjugate()*lin)[0]+2*r*pol)
P = 384*y**7+1744*y**6-832*y**5-86712*y**4+379016*y**3-697963*y**2+617212*y-215708
zero(discriminant(pol, r)-1024*delta**2*P)

# Unequal endpoints, both forms of the price test.
A, L, k, e, d, c, eps = symbols("A L k e d c eps")
third = Q(1, 3)
M, P = 2*third-A, third+A+d
b, r, q = (1+d+L)/3, (1+e)/2, k*e
J, G, D = M-P, P-L, M-L
R, Y = k*r-L, 1-L-k*(1-r)
E = b-k*r+R*M-Y*L
Delta = R+Y-D
zero(r*d-e*M-(d-e*(1+J))/2)
zero(Delta-(third+A-L+q))
zero(E-(Y*(third-L)+d/3+(L-(k-q)/2)*A-q*(third+A)))
zero(E-R*Delta-((1-k)*(third-L)+d/3+(2*L-k)*A-q*(third+A+R)))
zero(2*c*(J-(R-c))-2*(R-c)*eps+2*R*eps+2*c*(R-J-eps-c))
print("Threshold, partition, discriminant and price identities verified.")
