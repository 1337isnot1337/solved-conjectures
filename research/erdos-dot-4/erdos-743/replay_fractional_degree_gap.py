"""Exact independent replay of the fixed-degree order-seven gap."""
from collections import Counter
from itertools import combinations, permutations, product
from fractions import Fraction

D=[
    (1,1,1,2,2,2,3),
    (1,2,3,1,1,2,0),
    (2,2,0,0,2,1,1),
    (1,0,2,2,1,0,0),
    (0,1,0,1,0,0,2),
    (1,0,0,0,0,1,0),
]
data=[
    ['03 15 26 34 46 56','04 13 26 35 46 56'],
    ['01 12 24 25 35','02 12 13 25 45'],
    ['01 06 14 45','04 06 14 15'],
    ['02 23 34','03 23 24'],
    ['16 36'],['05'],
]
W=[tuple(frozenset(tuple(map(int,e)) for e in s.split()) for s in row) for row in data]
E=frozenset(combinations(range(7),2))
opts=[]
for d,row in zip(D,W):
    P=sorted(v for v,x in enumerate(d) if x)
    valid=set()
    for p in permutations(P):
        g=dict(zip(P,p))
        M=frozenset(tuple(sorted((g[a],g[b]))) for a,b in row[0])
        deg=Counter(v for e in M for v in e)
        if tuple(deg[v] for v in range(7))==d:valid.add(M)
    assert set(row)<=valid
    opts.append(valid)
counts={e:sum(Fraction(1,len(row)) for row in W for M in row if e in M) for e in E}
assert set(counts.values())=={1}
assert all(sum(r)==6 for r in zip(*D))
# Exhaust all embeddings with the pinned shape and profile, without heuristic pruning.
assert not any(frozenset.union(*p)==E for p in product(*opts))
print('Complete row lists:',list(map(len,opts)))
print('Edge marginals exactly 1; no integral packing after full Cartesian enumeration.')
# Independently derive the reduced domain using unique eligible owners and mandatory edges.
while True:
    new=[v.copy() for v in opts]
    for e in E:
        owners=[i for i,os in enumerate(opts) if any(e in O for O in os)]
        must=[i for i in owners if all(e in O for O in opts[i])]
        assert owners and len(must)<=1
        if len(owners)==1:
            i=owners[0]
            new[i]={a for a in new[i] if e in a}
        if must:
            for i in owners:
                if i!=must[0]:new[i]={a for a in new[i] if e not in a}
    assert all(new)
    if new==opts:break
    opts=new
assert opts==[set(row) for row in W]
print('Reduced row lists:',list(map(len,opts)))
print('The largest row uses both 03 and 34 or neither, and the fourth uses exactly one.')
# A two-row, two-column exchange repairs the pinned profile.
repair=['03 12 13 14 45 56','06 24 25 26 35','01 04 15 46',
        '02 23 34','16 36','05']
Q=[frozenset(tuple(map(int,e)) for e in s.split()) for s in repair]
assert sum(map(len,Q))==len(E) and frozenset.union(*Q)==E
for i,(d,row,M) in enumerate(zip(D,W,Q)):
    x=list(d)
    if i<2:x[1],x[6]=x[6],x[1]
    deg=Counter(v for e in M for v in e)
    assert tuple(deg[v] for v in range(7))==tuple(x)
    P=sorted(v for v,old in enumerate(d) if old)
    V=sorted(deg)
    assert any(frozenset(tuple(sorted((g[a],g[b]))) for a,b in row[0])==M
               for p in permutations(V) for g in (dict(zip(P,p)),))
print('Exact integral packing after swapping columns 1 and 6 in the largest two rows.')
