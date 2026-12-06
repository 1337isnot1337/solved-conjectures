from itertools import combinations, product

def direction(a, b, c):
    return frozenset((a ^ b, a ^ c, b ^ c))

for m in range(2, 6):
    fibers = {}
    for triple in combinations(range(1 << m), 3):
        u = direction(*triple)
        fibers.setdefault(u, []).append(triple)
    for ts in fibers.values():
        orbit = {tuple(sorted(x ^ v for x in ts[0])) for v in range(1 << m)}
        assert orbit == set(ts)
    simplex = (0,) + tuple(1 << j for j in range(m))
    keys = [direction(*t) for t in combinations(simplex, 3)]
    assert len(keys) == len(set(keys))
    print(m, 'dimensions:', len(fibers), 'translation orbits; simplex passes')

# Subspaces from 1D directions over F4 give a spread of F2^(2s).
def mul(a, b):
    ans = 0
    while b:
        if b & 1:
            ans ^= a
        a <<= 1
        if a & 4:
            a ^= 7  # X² + X + 1
        b >>= 1
    return ans

for s in range(1, 5):
    spaces = {frozenset(tuple(mul(a,x) for x in v) for a in (1,2,3))
              for v in product(range(4), repeat=s) if any(v)}
    covered = set().union(*spaces)
    assert len(spaces)*3 == len(covered) == 4**s-1
    print(s, 'F4 dimensions:', len(spaces), 'disjoint spread members')
