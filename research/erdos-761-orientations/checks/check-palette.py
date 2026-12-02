from itertools import combinations,product
edges={(0,1),(1,2),(2,3),(3,4),(0,4)}
labels=(0,1,0,1,2,0,1,2)
for z in range(5,8):
    edges.update((v,z) for v in range(5) if labels[v]!=labels[z])
colourings=[f for f in product(range(3),repeat=8) if all(f[u]!=f[v] for u,v in edges)]
assert len(colourings)==6
pairs=list(combinations(range(3),2))
def acyclic(vertices,arcs):
    vertices=set(vertices)
    while vertices:
        sources=vertices-{v for u,v in arcs if u in vertices and v in vertices}
        if not sources:return False
        vertices-=sources
    return True
counts=[0,0]
for bits in product((0,1),repeat=3):
    votes={a if b else a[::-1] for a,b in zip(pairs,bits)}
    arcs=[(u,v) if (labels[u],labels[v]) in votes else (v,u) for u,v in edges]
    assert acyclic(range(5),arcs)
    cyclic=not acyclic(range(8),arcs)
    assert cyclic==(not acyclic(range(3),votes))
    counts[int(cyclic)]+=1
print("proper colourings",len(colourings),"tournament rules of dichrom 1 and 2",*counts)
# Validate the uniqueness anchor without using a particular palette structure.
from random import Random
rng=Random(13761)
for trial in range(170):
    n=rng.randrange(4,8)
    base=[(u,v) for u,v in combinations(range(n),2) if rng.random()<.45]
    for s in range(1,5):
        lab=next((f for f in product(range(s),repeat=n) if all(f[u]!=f[v] for u,v in base)),None)
        if lab is not None:break
    else:continue
    for f in product(range(s),repeat=n):
        if any(f[u]==f[v] for u,v in base):continue
        allowed=[set(range(s))-{f[v] for v in range(n) if lab[v]!=a} for a in range(s)]
        extends=all(allowed)
        renamed=all((f[u]==f[v])==(lab[u]==lab[v]) for u,v in combinations(range(n),2))
        assert extends==renamed
        if extends: assert all(len(x)==1 for x in allowed)
print("170 sampled finite bases tested for anchor constraints")
