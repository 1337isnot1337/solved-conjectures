"""Rational check that two geometric states can both be needed."""
from fractions import Fraction as F


def dsq(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def reflect(p):
    return p[0], -p[1]


h = F(1, 1000)
p0 = (F(1), h)
A = [p0, reflect(p0)]
for exponent in (5, 8, 12, 20):
    t = F(1, 10**exponent)
    q = (F(3, 5), F(4, 5))
    plus = [q, (q[0]+t, q[1]+2*t)]
    minus = [reflect(x) for x in plus]
    P = A + plus + minus
    assert all(len({dsq(a, b) for b in P if b != a}) == 5 for a in P)
    bands = [sorted(dsq(p0, q) for q in branch) for branch in (plus, minus)]
    W = max(b[-1]-b[0] for b in bands)
    assert 0 < W < h/10
    assert bands[0][1] < bands[1][0]
    assert sorted(dsq(A[1], q) for q in plus) == bands[1]
    assert sorted(dsq(A[1], q) for q in minus) == bands[0]
    assert dsq(*A) == 4*h*h
print("Two exact states with fixed pin separation and bands tending to width zero.")
