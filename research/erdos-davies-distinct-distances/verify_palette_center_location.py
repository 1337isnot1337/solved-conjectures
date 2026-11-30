"""Exact coefficient tests for the palette center checkpoint."""
import random
from math import comb
import sympy as s


rng = random.Random(657)
v,r,z = s.symbols("v r z")
for _ in range(15):
    m = rng.randrange(2,6)
    q = [rng.randrange(-4,5)+s.I*rng.randrange(-4,5) for _ in range(m)]
    J = rng.randrange(2,5)
    H = [s.Integer(1)]+[s.Integer(0)]*J
    for a in q:
        for j in range(1,J+1):
            H[j] = s.expand(H[j]+(v-s.conjugate(a))*H[j-1])
    for j in range(1,J+1):
        for l in range(j+1):
            assert s.expand(H[j].coeff(v,j-l)*comb(m+l-1,l) -
                            comb(m+j-1,j)*comb(j,l)*H[l].subs(v,0)) == 0

    # Center zero: multiply each distance Laurent polynomial by z.
    U = [s.Integer(1)]+[s.Integer(0)]*J
    for a in q:
        d = -r*s.conjugate(a)*z*z+(r*r+s.expand(a*s.conjugate(a)))*z-r*a
        for j in range(1,J+1):
            U[j] = s.expand(U[j]+d*U[j-1])
    for j in range(1,J+1):
        for l in range(j+1):
            got = U[j].coeff(z,j+l).coeff(r,2*j-l)
            assert s.expand(got-comb(m+j-1,j-l)*H[l].subs(v,0)) == 0
print("15 exact Gaussian-integer center and radius coefficient inventories passed")
