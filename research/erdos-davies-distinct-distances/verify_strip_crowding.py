"""Exact rational checks for projected triangle closure."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from random import Random


def root_box(value, d=10**6):
    p = isqrt(value*d*d)
    return F(p,d), F(p+1,d)


rng = Random(657)
for _ in range(10000):
    h = rng.randrange(1,40)
    xs = rng.sample(range(-1000,1001),3)
    ys = [rng.randrange(-h,h+1) for _ in xs]
    tau = min(abs(xs[i]-xs[j]) for i,j in combinations(range(3),2))
    eta = F(2*h*h,tau)
    boxes = []
    for i,j in ((0,1),(0,2),(1,2)):
        x = abs(xs[i]-xs[j])
        y = abs(ys[i]-ys[j])
        q = x*x+y*y
        assert q <= (x+eta)**2
        boxes.append(root_box(q))
    r,u,v = boxes
    # Use exact left endpoints; inflate tolerance by the root box width.
    assert min(abs(v[0]-abs(r[0]+u[0])),abs(v[0]-abs(r[0]-u[0]))) <= 3*eta+F(3,10**6)

print("10000 strip triangles passed exact rational checks")
