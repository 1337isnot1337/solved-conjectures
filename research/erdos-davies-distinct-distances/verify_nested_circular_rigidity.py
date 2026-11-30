"""Finite checks for nested circular rigidity."""
from fractions import Fraction
from math import cos, pi, sin
from random import Random


rng = Random(657)
for _ in range(1200):
    vals = rng.sample(range(-800, 800), rng.randrange(3, 60))
    kept = rng.sample(vals, rng.randrange(1, len(vals)+1))
    a = Fraction(sum(vals), len(vals))
    b = Fraction(sum(kept), len(kept))
    assert abs(a-b) <= Fraction(len(vals)-len(kept), len(vals))*(max(vals)-min(vals))

    pts = [(rng.randrange(-900,900),rng.randrange(-900,900)) for _ in vals]
    cent = tuple(Fraction(sum(t), len(pts)) for t in zip(*pts))
    q = (rng.randrange(-1000,1000), rng.randrange(-1000,1000))
    norm2 = lambda x,y: sum((u-v)**2 for u,v in zip(x,y))
    mean_sq = Fraction(sum(norm2(q,p) for p in pts), len(pts))
    assert mean_sq == norm2(q,cent) + sum(norm2(p,cent) for p in pts)/len(pts)

cases = 0
for m in range(3, 60):
    # Cross colors are those of the relative angle indexed by (j-i) mod m.
    # A fixed generic shift prevents collisions amongst the m cosines.
    shift = pi/(3*m)
    for rho in (0.07, 0.23, 0.5, 1.01):
        projections = [rho*cos(2*pi*j/m + shift) for j in range(m)]
        assert len({round(v, 11) for v in projections}) == m
        assert abs(sum(x*x for x in projections)/m-rho*rho/2) < 1e-12
        # Each row and column visits exactly the same offset set.
        expected = set(range(m))
        assert all({(j-i)%m for j in range(m)} == expected for i in range(m))
        assert all({(j-i)%m for i in range(m)} == expected for j in range(m))
        cases += 1
print(f"1200 exact deletion/centroid trials and {cases} staggered polygon models passed")
