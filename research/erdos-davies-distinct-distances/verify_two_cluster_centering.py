"""Exact checks for the two-cluster centering and sign bands."""
from fractions import Fraction as F
from random import Random


rng = Random(657)
for _ in range(380):
    P = [(rng.randrange(-12,13),rng.randrange(-12,13)) for _ in range(9)]
    Q = [(rng.randrange(120,140),rng.randrange(-30,31)) for _ in range(13)]
    ds = [[sum((x-y)**2 for x,y in zip(p,q)) for q in Q] for p in P]
    pa = [F(sum(row),len(Q)) for row in ds]
    qb = [F(sum(col),len(P)) for col in zip(*ds)]
    M = sum(pa)/len(P)
    cp = [F(sum(col),len(P)) for col in zip(*P)]
    cq = [F(sum(col),len(Q)) for col in zip(*Q)]
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            dot = sum((x-c)*(y-d) for x,y,c,d in zip(p,q,cp,cq))
            assert ds[i][j]-pa[i]-qb[j]+M == -2*dot

    vals = sorted(set(x for row in ds for x in row))
    m = rng.randrange(1,len(vals)+1)
    kept = rng.sample(vals,m)
    assert abs(F(sum(kept),m)-F(sum(vals),len(vals))) <= (
        F(len(vals)-m,len(vals))*(vals[-1]-vals[0]))

for m in range(1,61):
    vertices = [(sign,i) for sign in (0,1) for i in range(m)]
    colors = lambda x,y: (x[0]^y[0],(y[1]-x[1])%m)
    for v in vertices:
        assert len({colors(v,u) for u in vertices}) == 2*m
        assert len({colors(u,v) for u in vertices}) == 2*m
        for s in (0,1):
            assert len({colors(v,u) for u in vertices if u[0]==s}) == m
print("380 exact centering trials and 60 packet-color models passed")
