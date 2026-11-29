#!/usr/bin/env python3
"""Checks for closure inequalities and tight-side absorption."""
from itertools import combinations
from random import Random

from verify_connector_rings import local_costs, plant
from verify_treewidth_dp import direct


def edge(u,v):
    return tuple(sorted((u,v)))


def bounds(n, E, u, v):
    if edge(u,v) not in E:
        return direct(list(E)+[edge(u,v)])[0], 0
    ear = list(E) + [(u,n),(v,n)]
    p = direct(ear)[0]
    _,s,_ = local_costs(n,E,u,v)
    assert s in (p,p+1)
    return p, int(s==p)


def joined(A,B):
    n,E,a,b = A
    m,F,c,d = B
    links = [edge(a,n+c),edge(b,n+d)]
    if len(set(links)) != 2:
        raise ValueError("parallel connectors")
    return list(E) + [(u+n,v+n) for u,v in F] + links


def main():
    rng = Random(5839)
    cases = [0]*4
    coincide = 0
    for _ in range(1250):
        n,E,_,_ = plant(rng,rng.randrange(2,6))
        m,F,_,_ = plant(rng,rng.randrange(2,6))
        a,b = rng.sample(range(n),2)
        c,d = rng.sample(range(m),2)
        A,B = (n,E,a,b),(m,F,c,d)
        pa,ea = bounds(n,E,a,b)
        pb,eb = bounds(m,F,c,d)
        assert direct(joined(A,B))[0] <= pa+pb-ea-eb
        cases[2*int(edge(a,b) in E)+int(edge(c,d) in F)] += 1
        if edge(a,b) not in E:
            pb2 = direct([*F,(c,m),(c,m+1)])[0]
            assert direct(joined(A,(m,F,c,c)))[0] <= pa+pb2-1
            coincide += 1

    # Stack exact odd-order tight sides with two odd ports. K5 minus
    # one edge has precisely those odd ports and is tight by edge count.
    small = [(5,tuple(e for e in combinations(range(5),2) if e!=bad),*bad)
             for bad in combinations(range(5),2)]
    tight = 0
    for A in small:
        for B in small:
            assert fits(joined(A,B), 5)
            tight += 1
    print(f"1250 closure bounds by adjacency pattern {cases}; "
          f"{coincide} coincident-port bounds and {tight} tight odd witnesses passed")


def fits(host,k):
    # Enumerate simple paths, then search exact covers of size at most k.
    # Anchor on the least uncovered edge.
    from functools import cache
    adj={}
    for i,(u,v) in enumerate(host):
        adj.setdefault(u,[]).append((v,i))
        adj.setdefault(v,[]).append((u,i))
    paths=set()
    def walk(v,seen,mask):
        if mask:
            paths.add(mask)
        for w,i in adj[v]:
            if w not in seen:
                walk(w,seen|{w},mask|(1<<i))
    for v in adj:
        walk(v,{v},0)
    groups=[[p for p in paths if p&(1<<i)] for i in range(len(host))]
    for lst in groups:
        lst.sort(key=int.bit_count,reverse=True)
    @cache
    def solve(rest,budget):
        if not rest:
            return True
        if budget==0 or rest.bit_count()>budget*(len(adj)-1):
            return False
        first=(rest&-rest).bit_length()-1
        return any(solve(rest^p,budget-1) for p in groups[first] if p&rest==p)
    return solve((1<<len(host))-1,k)


if __name__ == "__main__":
    main()
