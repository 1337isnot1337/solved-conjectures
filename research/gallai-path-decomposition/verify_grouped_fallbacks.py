"""Test grouped fallbacks and the incidence-forest dynamic program."""
from collections import Counter
from itertools import product
from math import inf
from random import Random

from verify_alternating_spokes import edges_of, shortage
from verify_pseudoforests import arcs


def tree_cost(neighbors, singleton):
    n=len(neighbors)
    adj=[[] for _ in range(n+len(singleton))]
    for i,ns in enumerate(neighbors):
        for h in ns:
            adj[i].append(n+h)
            adj[n+h].append(i)
    visited=set()

    def visit(v,p):
        assert v not in visited
        visited.add(v)
        dp=[0,inf,inf]
        for w in adj[v]:
            if w==p:
                continue
            off,on=visit(w,v)
            dp=[dp[0]+off,min(dp[1]+off,dp[0]+on),
                min(dp[2]+min(off,on),dp[1]+on)]
        def pay(k):
            if v<n:
                return 1 if k==1 else inf
            return singleton[v-n] if k==1 else 0
        return tuple(min(cost+pay(min(k+b,2)) for k,cost in enumerate(dp))
                     for b in (0,1))
    return sum(visit(v,-1)[0] for v in range(len(adj)) if v not in visited)


def brute(neighbors, singleton):
    return min((len(neighbors)+sum(singleton[h] for h,k in Counter(a).items() if k==1)
                for a in product(*neighbors)),default=inf)


def fixtures():
    c=[[0,1,2,3],[0,4,5,6],[0,7,8,9]]
    arms=[arcs(row,0,row[-1]) for row in c]
    paths=[r[::-1]+arms[(i+1)%len(c)][0][1:] for i,(_,r) in enumerate(arms)]
    assert all(len(p)==len(set(p)) for p in paths)
    assert Counter(e for p in paths for e in edges_of(p))==Counter(
        e for row in c for e in edges_of(row+row[:1]))
    assert shortage("UUU",True)==6
    assert tree_cost([[0]]*3,[inf])==3
    assert tree_cost([[0]],[inf])==inf


def main():
    fixtures()
    rng=Random(58316)
    finite=0
    for _ in range(5000):
        n,m=rng.randint(1,8),rng.randint(1,10)
        power=list(range(n+m))
        choices=[[] for _ in range(n)]
        edges=list(product(range(n),range(m)))
        rng.shuffle(edges)
        for i,h in edges:
            a,b=power[i],power[n+h]
            if a!=b and rng.random()<.35:
                power=[a if v==b else v for v in power]
                choices[i].append(h)
        singleton=rng.choices([0,2,inf],k=m)
        got=tree_cost(choices,singleton)
        assert got==brute(choices,singleton)
        finite+=got<inf
    print(f"5,000 exact forest assignment comparisons ({finite} feasible), plus cyclic joins")


if __name__=="__main__":
    main()
