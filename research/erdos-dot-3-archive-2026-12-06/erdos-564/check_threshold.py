from itertools import combinations
from fractions import Fraction as F

for n in range(3, 7):
    edges = {ab: i for i, ab in enumerate(combinations(range(n), 2))}
    triples = tuple(combinations(range(n), 3))
    t, size = len(triples), 1 << len(edges)
    seen = [0] * t
    both = [[0] * t for _ in triples]
    tilted_mass = [0, 0]
    tilted_second = [0, 0]
    tilted_marg = [[0] * t for _ in range(2)]
    scale = 8*t
    for x in range(size):
        cycles = []
        for j, (a,b,c) in enumerate(triples):
            ab, bc, ac = ((x >> edges[e]) & 1 for e in ((a,b),(b,c),(a,c)))
            if ab == bc != ac:
                cycles.append(j)
        for j in cycles:
            seen[j] += 1
            for k in cycles:
                both[j][k] += 1
        for si,s in enumerate((-1,1)):
            weight = scale+s*(4*len(cycles)-t)
            assert weight > 0
            tilted_mass[si] += weight
            tilted_second[si] += weight**2
            for j in cycles:
                tilted_marg[si][j] += weight
    assert all(F(a,size)==F(1,4) for a in seen)
    assert all(F(both[j][k], size) == (F(1,4) if j==k else F(1,16))
               for j in range(t) for k in range(t))
    for si,s in enumerate((-1,1)):
        assert tilted_mass[si] == scale*size
        assert F(tilted_second[si], scale**2*size) == 1+F(3,64*t)
        assert all(F(w,scale*size)==F(1,4)+s*F(3,32*t)
                   for w in tilted_marg[si])
    print(f'n={n}: {size} tournaments, {t*(t-1)//2} distinct triple pairs, both tilts passed')
