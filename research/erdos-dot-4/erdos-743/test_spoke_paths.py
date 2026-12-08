"""Exact finite checks of the spoke-path construction for Erdős 743."""
from collections import Counter
from itertools import combinations, permutations

def edge(i, j):
    return tuple(sorted((i, j)))

def paths(b):
    assert b >= 4
    out = [(3, 4, 2, 1), (1, 4, 3, 2), (2, 4, 1), (2, 3, 1), (1, 2), (1, 3)]
    for j in range(5, b+1):
        out.extend((i, j, i % (j-1) + 1) for i in range(1, j))
    return out

def run(b, m):
    plan = paths(b)
    assert len(plan) == b*(b-1)//2 <= m
    assert Counter((i,j) for p in plan for i,j in zip(p,p[1:])) == Counter(permutations(range(1,b+1),2))
    colors = {i: {edge(i,a) for a in range(0,-m,-1)} | {edge(i,j) for j in range(1,i)}
              for i in range(1,b+1)}
    for c,p in enumerate(plan):
        assert len(set(p)) == len(p) and p[0]<p[1] and all(i>j for i,j in zip(p[1:],p[2:]))
        for i,j in zip(p,p[1:]):
            colors[j].remove(edge(j,-c))
            colors[i].add(edge(j,-c))
    assert Counter(e for s in colors.values() for e in s) == Counter(
        (i,j) for i,j in combinations(range(1-m,b+1),2) if j>0)
    for i, es in colors.items():
        assert len(es)==m+i-1
        adj = {}
        for x,y in es:
            adj.setdefault(x,set()).add(y)
            adj.setdefault(y,set()).add(x)
        assert len(adj)==m+i
        count = 0
        for v in adj[i]:
            if len(adj[v])==2:
                w, = adj[v]-{i}
                assert adj[w]=={v}
                count += 1
            else:
                assert adj[v]=={i}
        assert count==b-1

if __name__ == '__main__':
    for b in range(4, 25):
        m=b*(b-1)//2
        for delta in (0,1,3):
            run(b,m+delta)
    print("63 explicit decompositions checked, 4 <= b <= 24")
