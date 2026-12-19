#!/usr/bin/env python3
"""Verify core closure certificates and local growth arithmetic."""
from itertools import combinations, product
from math import inf

E=set()
for i,j in product(range(3),repeat=2):
    path=[f"L{i}",f"r{i}{j}",f"l{i}{j}",f"R{j}"]
    E.update(frozenset((u,v)) for u,v in zip(path,path[1:]))
G={}
for a,b in E:
    G.setdefault(a,set()).add(b)
    G.setdefault(b,set()).add(a)


def paths(a,b):
    def dfs(t):
        if t[-1]==b:
            yield t
        else:
            for x in G[t[-1]]:
                if x not in t:
                    yield from dfs((*t,x))
    return list(dfs((a,)))


def check_linkage(P,Q,terminals,n):
    assert len(P+Q)==len(set(P+Q))==n+2
    for T in (P,Q):
        assert all(frozenset((x,y)) in E for x,y in zip(T,T[1:]))
    a,b,c,d=terminals
    assert {P[0],P[-1],Q[0],Q[-1]}=={a,b,c,d}
    assert {P[0],P[-1]} not in ({a,b},{c,d})


def closer(a,b,c,d,n):
    for (i,j),(k,l) in [((a,c),(b,d)),((a,d),(b,c))]:
        for P,Q in product(paths(i,j),paths(k,l)):
            if len(P+Q)==len(set(P+Q))==n+2:
                return P,Q
    raise AssertionError((a,b,c,d,n))


def core_checks():
    examples={"10":[[["l00","R0","l10"],["r00","L0","r01","l01","R1","l11","r11","L1","r10"]]],"11":[[["l00","R0","l10","r10","L1","r11"],["l11","R1","l01","r01","L0","r00"]]],"01":[[["l00","R0","l10","r10","L1","r11","l11","R1","l01"],["r00","L0","r01"]]]}
    for k,option in examples.items():
        P,Q=option[0]
        check_linkage(P,Q,["l00","r00","l"+k,"r"+k],10)
    for d in (9,11):
        w=closer("l00","r01","l12","r12",32-d-9)
        check_linkage(*w,["l00","r01","l12","r12"],32-d-9)
    dyads={4,8,16,32}
    S={len(p)-1 for p in paths("l00","r00")}
    assert all(any(d+h in dyads for h in S) for d in (1,3,5,7,15) if d!=1)
    assert "r00" in G["l00"]
    adjacent={len(p)-1 for p in paths("l00","r01")}
    distant={len(p)-1 for p in paths("l00","r11")}
    assert all(any(d+h in dyads for h in adjacent) for d in range(1,24,2) if d not in (9,11))
    assert all(any(d+h in dyads for h in distant) for d in range(1,28,2))


def audit_capacity():
    N=range(1,9)
    gap2=list(zip(N,range(3,9)))
    groups5=[(i,i+5) for i in range(1,4)]
    groups6=[(i,i+6) for i in range(1,3)]
    reg,exc={},{}
    for t in range(3):
        rg,ex=inf,inf
        for starts in combinations(range(1,6),t):
            if any(abs(i-j) in (1,3) for i,j in combinations(starts,2)):
                continue
            cap={i:2-sum(i in (j,j+3) for j in starts) for i in N}
            keep5=[(i,j) for i,j in groups5 if cap[i]==cap[j]==2]
            keep6=[(i,j) for i,j in groups6 if cap[i]==cap[j]==2]
            u=sum(min(cap[i],cap[j]) for i,j in keep5)
            v=2*len(keep6)
            if all(abs(i-j)!=2 for i,j in combinations(starts,2)):
                second=sum(cap.values())
                rg=min(rg,16+second+2*second-2*u-v)
            doubles=max((len(X) for n in range(7) for X in combinations(gap2,n)
                         if all(sum(i in e for e in X)<=cap[i] for i in N)),default=0)
            n2=sum(cap.values())-doubles
            assert n2>=8
            ex=min(ex,16+n2+doubles)
        reg[t]=rg
        exc[t]=ex
    assert reg=={0:48,1:48,2:48}
    assert min(exc.values())==28

    for parity in [(1,3,5,7),(2,4,6,8)]:
        for A in combinations(parity,2):
            B=set(parity)-set(A)
            assert any(abs(i-j)==2 for i,j in product(A,B))
    for z in N:
        for i,j in gap2:
            assert not(abs(i-z)==abs(j-z)==5)
    return reg,exc


def main():
    core_checks()
    reg,exc=audit_capacity()
    print("Three ten-edge core linkages and physical off-cell gaps checked.")
    print(f"Regular radius-three lower bounds: {reg}; exceptional: {exc}.")
    print(f"Conditional total: {8*min(reg.values())+min(exc.values())+24} vertices.")


if __name__=="__main__":
    main()
