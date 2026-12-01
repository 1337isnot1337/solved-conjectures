#!/usr/bin/env python3
"""Check the exact Palásti equality Jacobian and the sharp four-point example."""
from collections import Counter, defaultdict
from itertools import combinations
from sympy import Matrix

palasti = [(0,2),(2,0),(4,0),(5,5),(3,9),(1,7),(3,7),(2,4)]
rows = defaultdict(list)
for i,j in combinations(range(8),2):
    x,y = [a-b for a,b in zip(palasti[i],palasti[j])]
    row = [0]*16
    row[2*i:2*i+2] = [3*x,y]
    row[2*j:2*j+2] = [-3*x,-y]
    rows[3*x*x+y*y].append(Matrix([row]))
assert sorted(map(len, rows.values())) == list(range(1,8))
J = Matrix.vstack(*(r-v[0] for v in rows.values() for r in v[1:]))
rank = J.rank()
assert rank == 12
# Sharp example, coordinates in the usual Euclidean metric.
P = [(0,0),(0,2),(1,1),(1,3)]
colors = Counter((abs(a-c),abs(b-d)) for (a,b),(c,d) in combinations(P,2))
assert sorted(colors.values()) == [1,2,3]
for scale in (1, 2, 5):
    Q = [(scale*x,y) for x,y in P]
    lengths = Counter((a-c)**2+(b-d)**2 for (a,b),(c,d) in combinations(Q,2))
    assert sorted(lengths.values()) == [1,2,3]
    assert all((a-c)*(b-f)-(b-d)*(a-e)
               for (a,b),(c,d),(e,f) in combinations(Q,3))
    assert Matrix([[1,x,y,x*x+y*y] for x,y in Q]).det()
print(f"Palasti Jacobian: {J.rows} by {J.cols}, rank {rank}; sharp four-point example passed")
