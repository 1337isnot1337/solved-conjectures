#!/usr/bin/env python3
"""Exact audit of cross-band algebra; not a test of compactness."""
from fractions import Fraction as F
from itertools import product
from random import Random


def mean(xs):
    return sum(xs,F(0))/len(xs)


rng = Random(6572)
for k in range(3,40):
    for _ in range(8):
        lam = F(rng.randrange(1,11),rng.randrange(1,11))
        beta = [F(rng.randrange(-7,8),rng.randrange(1,9)) for _ in range(k)]
        signs = [F(-1,2),F(1,2)]
        for i,u in product(range(k),signs):
            row = ([beta[i]+lam*(v-u) for v in signs]
                   +[beta[(i-1)%k]+lam*(u-v) for v in signs])
            assert mean(row) == (beta[i]+beta[(i-1)%k])/2
            opp = ([beta[i]+lam*(v+u) for v in signs]
                   +[beta[(i-1)%k]+lam*(-u-v) for v in signs])
            assert mean([r*r for r in row])-mean([r*r for r in opp]) == (
                2*lam*u*(beta[(i-1)%k]-beta[i]))
            uniform = [r-z for r,z in zip(row,[beta[i]]*2+[beta[(i-1)%k]]*2)]
            assert sorted(uniform) == [-lam,0,0,lam]

for _ in range(500):
    h = F(1,rng.randrange(5,100))
    L,r0,r1,u0,u1 = [F(rng.randrange(-9,10),rng.randrange(1,8)) for _ in range(5)]
    actual = (L+h*h*(r1-r0))**2+(h*(u1-u0))**2
    assert (actual-L*L)/(h*h) == 2*L*(r1-r0)+(u1-u0)**2+h*h*(r1-r0)**2
print("Checked 12,432 signed cycle rows and 500 anisotropic expansions.")
