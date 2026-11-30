"""Finite checks for the typed angle windows."""
from math import acos, cos, hypot, pi, sin
from random import Random


def fold(x, mod):
    y = x % mod
    return min(y, mod-y)


for mod in range(3, 37):
    for a in range(mod):
        for b in range(mod):
            r, u = fold(b-a, mod), fold(-a, mod)
            assert fold(-b, mod) in {fold(i*r+j*u, mod)
                                      for i in (-1,1) for j in (-1,1)}

rng = Random(657)
nchecked = 0
for _ in range(12000):
    angles = [rng.random()*2*pi for _ in range(3)]
    radii = [rng.uniform(0.25, 1.75) for _ in angles]
    h = rng.uniform(1e-6, 1e-4)
    rs = [r+rng.uniform(-h,h) for r in radii]
    points = [(r*cos(a), r*sin(a)) for r,a in zip(rs,angles)]
    theta = []
    for i,j in ((0,1),(0,2),(1,2)):
        d = hypot(points[i][0]-points[j][0],points[i][1]-points[j][1])
        z = (radii[i]**2+radii[j]**2-d*d)/(2*radii[i]*radii[j])
        theta.append(acos(max(-1,min(1,z))))
    true = [fold(angles[j]-angles[i],2*pi) for i,j in ((0,1),(0,2),(1,2))]
    if not all(0.3 < a < pi-0.3 for a in true):
        continue
    r,u,v = theta
    e = max(abs(x-y) for x,y in zip(theta,true))
    assert e <= 150*h and min(abs(v-fold(i*r+j*u,2*pi))
                             for i in (-1,1) for j in (-1,1)) <= 3*e+1e-12
    nchecked += 1
print(f"exact cyclic folding and {nchecked} unequal-shell bulk triangles passed")
