"""Check Chebyshev row tests on exact rational points of one circle."""
from fractions import Fraction as F
from random import Random


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


rng = Random(657)
checks = 0
for _ in range(1000):
    a,b = (F(rng.randrange(-40,41),rng.randrange(1,17)) for _ in range(2))
    p,q = (((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in (a,b))
    d2 = sum((x-y)**2 for x,y in zip(p,q))
    z = mul(p,(q[0],-q[1]))
    assert z[0] == 1-d2/2
    zpow = (F(1),F(0))
    c0,c1 = F(1),z[0]
    for j in range(1,13):
        zpow = mul(zpow,z)
        assert zpow[0] == c1
        c0,c1 = c1,2*z[0]*c1-c0
        checks += 1
print(f"{checks} exact Chebyshev distance-moment checks passed")
