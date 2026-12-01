#!/usr/bin/env python3
"""Exact strict-order checks for the lattice crescent and degenerate orbits."""
from itertools import combinations, permutations


def lengths(points, scale_x=1):
    return [[scale_x*(x-u)**2+(y-v)**2 for u,v in points] for x,y in points]


def strict_order(D, order):
    n = len(order)
    # Endpoint deletion tests imply every three-index comparison.
    for i in range(n):
        for k in range(i+2,n):
            a,b = order[i],order[k]
            if D[a][b] <= max(D[order[i+1]][b], D[a][order[k-1]]):
                return False
    return True


P = [(0,2),(2,0),(4,0),(5,5),(3,9),(1,7),(3,7),(2,4)]
D = lengths(P,3)
assert len({D[i][j] for i,j in combinations(range(8),2)})==7
assert not any(strict_order(D,order) for order in permutations(range(8)))

for n in range(3,30):
    D = lengths([(x,0) for x in range(n)])
    assert strict_order(D,range(n))
    assert [D[0][j] for j in range(1,n)] == sorted({D[i][j] for i,j in combinations(range(n),2)})
    D = lengths([(3*x,x%2) for x in range(n)])
    assert strict_order(D,range(n))
    assert [D[0][j] for j in range(1,n)] == sorted({D[i][j] for i,j in combinations(range(n),2)})
print("40,320 Palásti orderings and 54 degenerate orbit checks passed")
