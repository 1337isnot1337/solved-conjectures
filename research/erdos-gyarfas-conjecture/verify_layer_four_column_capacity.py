"""Check the six-edge row signatures and fourth-layer column capacity."""
from itertools import combinations, product

types=[]
for a in range(3):
    e=tuple(int(i==a) for i in range(3))
    types.append((e,tuple(2*x for x in e),0))
for a,b in combinations(range(3),2):
    ab=tuple(int(i in (a,b)) for i in range(3))
    types.append((ab,ab,0))                 # two-edge path
    types.append((tuple(2*x for x in ab),ab,0))   # four-edge path
    for outer in (a,b):
        e=tuple(x+int(i==outer) for i,x in enumerate(ab))
        leaf=tuple(2*int(i==outer) for i in range(3))
        types.append((e,leaf,0))            # three-edge path
types.append(((1,1,1),(1,1,1),1))           # three-edge star

def tuplesum(a,b):
    return tuple(x+y for x,y in zip(a,b))

rows=set()
def visit(start,edges,leaves,stars,components):
    if edges==(2,2,2):
        rows.add((components,leaves,stars))
        return
    for i in range(start,len(types)):
        new_edges, new_leaves, star=types[i]
        z=tuplesum(edges,new_edges)
        if max(z)<=2 and stars+star<=1:
            visit(i,z,tuplesum(leaves,new_leaves),stars+star,components+1)
visit(0,(0,0,0),(0,0,0),0,0)
assert len(rows)==27

special=(0,2,3,3,4,5,6,6,6,7)
def lower(edges):
    return max((2*edges+2)//3, special[edges] if edges<len(special) else 0)

side={}
for triplet in product(rows,repeat=3):
    z=sum(6+c for c,_,_ in triplet)
    if z>28:
        continue
    n2=sum(6-c-2*s for c,_,s in triplet)
    cols=[sum(leaves[j] for _,leaves,_ in triplet) for j in range(3)]
    B=n2+sum(lower(m) for m in cols)
    side[z]=min(side.get(z,B),B)
assert side=={24:24,25:23,26:22,27:21,28:20}
for z in side:
    assert 18+2*z+max(0,side[z]-z+9)==75
print("27 row signatures; exact lower bounds on fourth-layer vertices:",dict(sorted(side.items())))
