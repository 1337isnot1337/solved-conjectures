"""Check angular coefficient and center derivative identities symbolically."""
import random
import sympy as s


v,z = s.symbols("v z")
rng = random.Random(657)
for _ in range(32):
    m = rng.randrange(2, 8)
    k = rng.randrange(1, 7)
    anchors = [rng.randrange(-4,5)+s.I*rng.randrange(-4,5) for _ in range(m)]
    H = [s.Integer(1)]+[s.Integer(0)]*k
    for a in anchors:
        for j in range(1,k+1):
            H[j] = s.expand(H[j]+(v-s.conjugate(a))*H[j-1])
    for j in range(1,k+1):
        assert s.expand(s.diff(H[j],v)-(m+j-1)*H[j-1]) == 0
        assert s.degree(H[j],v)==j

    a = rng.randrange(-4,5)+s.I*rng.randrange(-4,5)
    R = rng.randrange(1,5)
    # Make each factor a polynomial in z by multiplying its Laurent form by z.
    L = [s.expand(R*s.conjugate(a-q)*z*z+(R*R+s.expand((a-q)*s.conjugate(a-q)))*z+R*(a-q)) for q in anchors]
    h = [s.Integer(1)]+[s.Integer(0)]*k
    for f in L:
        for j in range(1,k+1):
            h[j] = s.expand(h[j]+f*h[j-1])
    for j in range(1,k+1):
        assert s.expand(h[j].coeff(z,2*j)-R**j*H[j].subs(v,s.conjugate(a))) == 0
print("32 exact Gaussian-integer harmonic inventories passed")
