"""Exact checks for the edge-avoidance Pfaffian two-edge closure example."""
from itertools import permutations

def terms(matrix):
    n = len(matrix)
    for p in permutations(range(n)):
        value = (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        for i,j in enumerate(p):
            value *= matrix[i][j]
            if not value:
                break
        if value:
            yield p,value

edges = [(i,j) for i in range(4) for j in range(4) if i!=j]
for bits in range(1<<len(edges)):
    cube = [[0]*4 for _ in range(4)]
    for k,(i,j) in enumerate(edges):
        cube[i][j] = 1 if bits>>k&1 else -1
    if len({s for _,s in terms(cube)})==1:
        break
else:
    raise AssertionError("cube signing not found")
marker = cube[0][1]
g = [[0]*8 for _ in range(8)]
for h in (0,4):
    for i,j in edges:
        if (i,j)!=(0,1):
            g[h+i][h+j] = cube[i][j]
g[0][5], g[4][1] = 1,-1
full = list(terms(g))
assert len({v for _,v in full}) == 1
assert {p[0]==5 for p,_ in full} == {False,True}
beta0 = next(v for p,v in terms(cube) if p[0]!=1)
beta1 = next(v for p,v in terms(cube) if p[0]==1)*marker
recovered = -g[0][5]*g[4][1]*beta1*beta0
assert recovered == marker

adj = [set() for _ in range(16)]
whole_edges=[]
for i,row in enumerate(g):
    for j,sign in enumerate(row):
        if sign:
            adj[i].add(j+8)
            adj[j+8].add(i)
            whole_edges.append((i,j+8))
def witness(avoid, target):
    def walk(v, path):
        if len(path)==target:
            return path if path[0] in adj[v] else None
        for w in adj[v]-avoid-set(path):
            found=walk(w,path+(w,))
            if found:
                return found
        return None
    return next((z for v in range(16) if v not in avoid
                 for z in (walk(v,(v,)),) if z),None)
for u,v in whole_edges:
    assert witness({u,v},4) or witness({u,v},8), (u,v)
print("Pfaffian two-edge sum: matching-term and marker-sign checks passed.")
print("4- or 8-cycle replay passed after deletion of all",len(whole_edges),"edge endpoint pairs.")
