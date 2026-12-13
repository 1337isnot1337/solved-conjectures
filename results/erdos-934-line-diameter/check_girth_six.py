"""Finite checks for GIRTH-SIX.md. Python 3.10 or newer."""
from itertools import combinations, product

from check import bits, graph, union
from check_radial import check


def plane(p):
    # Points and line normals represented by normalized triples.
    points = [(0, 0, 1)] + [(0, 1, i) for i in range(p)]
    points += [(1, x, y) for x, y in product(range(p), repeat=2)]
    n = len(points)
    return graph(2*n, ((i, n+j) for i, x in enumerate(points)
                       for j, y in enumerate(points)
                       if sum(a*b for a, b in zip(x, y)) % p == 0))


def verify(adj, expected_sides):
    check(adj, 3)
    d = adj[0].bit_count()
    rows = [union(adj[y] for y in bits(row)) for row in adj]
    for x, row in enumerate(rows):
        outside = ((1 << len(adj))-1) ^ row
        active = sum(1 << y for y in bits(outside) if adj[y] & outside)
        for y in bits(row ^ (1 << x)):
            assert 2*(row & ~rows[y]).bit_count() == d*(adj[y] & active).bit_count()
        sides = []
        left = active
        while left:
            v = left & -left
            component = 0
            while v:
                component |= v
                v = union(adj[y] for y in bits(v)) & active & ~component
            left ^= component
            a = component.bit_count() // 2
            assert a >= (d//2 - 1)*(d-1)
            sides.append(a)
            cuts = {rows[u] & component for u in bits(adj[x])}
            assert len(cuts) == 2
            for side in cuts:
                assert side.bit_count() == a
                branches = [u for u in bits(adj[x]) if rows[u] & side]
                assert len(branches) == d // 2
                centers = (component ^ side) | (union(adj[u] for u in branches) & ~(1 << x))
                counts = [(adj[z] & side).bit_count() for z in bits(centers)]
                assert len(counts) == a + (d//2)*(d-1)
                assert sum(c*(c-1) for c in counts) <= a*(a-1)
        assert sorted(sides) == expected_sides


if __name__ == "__main__":
    for p in (2, 3, 5, 7):
        verify(plane(p), [])
    triples = list(map(set, combinations(range(7), 3)))
    odd = graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j])))
    verify(odd, [3, 3, 3])
    assert all(x**3+2*x*x-5*x-4 for x in (-4, -2, -1, 1, 2, 4))
    print("Layer identities, component counts and cubic test passed")
