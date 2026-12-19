"""Check the paired block identities as polynomial identities over Q with SymPy."""

from sympy import Matrix, expand, groebner, symbols

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")

# The signed 4 by 4 minor underlying (4).
m, n, x, y, z, w = symbols("m n x y z w")
block = Matrix([[0, m, x, y], [m, 0, z, w], [x, z, 0, n], [y, w, n, 0]])
minor = m**2*n**2 + (x*w-y*z)**2 - 2*m*n*(x*w+y*z)
assert expand(block.det() - minor) == 0

# Rotate diag(sigma,tau) independently on the left and right. The
# right squared-coordinate difference is -epsilon*q_j in the text.
p, q, r, s, sigma, tau = symbols("p q r s sigma tau")
C = (sigma * Matrix([p, q]) * Matrix([[r, s]])
     + tau * Matrix([-q, p]) * Matrix([[-s, r]]))
unit = groebner([p**2 + q**2 - 1, r**2 + s**2 - 1], p, q, r, s, sigma, tau)
u, v = p**2 - q**2, r**2 - s**2
R, S = 2*p*q, 2*r*s
A, T, D = sigma**2 + tau**2, sigma**2 - tau**2, 2*sigma*tau
x, y, z, w = list(C)
for residual in (
    x**2 + w**2 - y**2 - z**2 - A*u*v - D*R*S,
    2*(x*w + y*z) - A*R*S - D*u*v,
    4*x*y - (T + A*u)*S + D*R*v,
    4*z*w - (T - A*u)*S - D*R*v,
):
    assert unit.reduce(expand(residual))[1] == 0

# Four times (4) after substitution equals the difference in (6).
b, c, e, L, D = symbols("b_i b_j b_k L D")
zi, zj, zk = [L**2*(1 + t**2) for t in (b, c, e)]
original = 4*(zi*zj - zk) + D**2 + 4*L**2*(1 - zi - zj + zk - D*b*c)
square = (D - 2*L**2*b*c)**2 - 4*L**2*(1 - L**2)*e**2
assert expand(original - square) == 0
print("Paired block identities (4) through (6) passed.")
