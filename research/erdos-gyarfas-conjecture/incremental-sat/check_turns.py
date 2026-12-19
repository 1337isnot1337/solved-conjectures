"""Check the turn weighting and normalization identities on finite examples.

Inputs here need not satisfy the absence of dyadic cycles.  This checks
the bookkeeping, not the estimates or the conclusion of SHORT-OVERLAP.md.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
from collections import defaultdict

rng = Random(296)
one = F(1)
a = F(7, 8)
rho = 1 - a


def check(adj, name):
    """Use polygons of length three, including vertices shared by two."""
    poly = {}
    for x in adj:
        for y in adj[x]:
            common = adj[x] & adj[y]
            assert len(common) <= 1
            if common:
                poly[x, y] = next(iter(common))

    # Use a genuinely asymmetric row profile at each vertex, retaining
    # symmetry between orientations of the same turn.
    turns = {}
    for v, neighbours in adj.items():
        assert len(neighbours) >= 3
        groups = len(neighbours) - sum((v, x) in poly for x in neighbours)//2
        for x, y in combinations(sorted(neighbours), 2):
            if poly.get((v, x)) == y:
                base = F(1, 2)
            else:
                sizes = (1 + ((v, x) in poly)) * (1 + ((v, y) in poly))
                base = F(1, (groups-1)*sizes)
            t = base * a + F(rng.randint(-3, 3), 4096)
            assert 0 < t < 1
            turns[x, v, y] = turns[y, v, x] = t

    def weight(p):
        w = one
        for i in range(2, len(p)):
            w *= turns[p[i-2:i+1]]
            if i >= 3 and p[i-3] in adj[p[i-1]]:
                w *= 2
        return w

    paths = {}
    def walk(p):
        w = weight(p)
        paths[p] = w
        for v in adj[p[-1]]:
            if v not in p:
                walk(p+(v,))
    for x in adj:
        for y in adj[x]:
            walk((x, y))

    full = defaultdict(F)
    avoid = defaultdict(F)
    for p, w in paths.items():
        full[p[:2]] += rho*w
        for x in adj[p[0]] - set(p):
            avoid[x, p[:2]] += rho*w
            z = poly.get((p[0], x))
            if z is not None and z not in p:
                avoid[z, x, p[:2]] += rho*w

    for p, w in paths.items():
        assert w/2 <= paths[p[::-1]] <= 2*w
        for k in range(1, len(p)-1):
            assert w <= 2*paths[p[:k+1]]*paths[p[k:]]
            joined = paths[p[:k+1]]*paths[p[k-1:]]
            assert joined <= w <= 2*joined

    for (x, v), mass in full.items():
        rhs = rho
        for y in adj[v]-{x}:
            t = turns[x, v, y]
            if poly.get((x, v)) == y:
                rhs += t*(rho + 2*sum(turns[v, y, z]*avoid[x, v, (y, z)]
                                      for z in adj[y]-{x, v}))
            else:
                rhs += t*avoid[x, (v, y)]
        assert mass == rhs
    print(name, len(adj), len(paths), 'paths,', len(full), 'rows')


def graph(edges):
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


# Edges of each star in K3,3 give a triangle in its line graph.
vertices = [(i, j) for i in range(3) for j in range(3)]
check(graph((x, y) for x, y in combinations(vertices, 2)
            if x[0] == y[0] or x[1] == y[1]), 'line K3,3')
check(graph((x, y) for x in range(3) for y in range(3, 7)), 'K3,4')
vertices = list(permutations(range(4), 2))
check(graph((x, y) for x, y in combinations(vertices, 2)
            if x[0] == y[0] or x == y[::-1]), 'triangle-inflated K4')
