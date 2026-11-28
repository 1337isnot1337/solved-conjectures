#!/usr/bin/env python3
"""Audit local endpoint gluing against independent minimum edge partitions."""
from functools import lru_cache
from itertools import product
from random import Random


def ed(a,b):
    return tuple(sorted((a,b)))


def tables(edges, ports):
    es=list(edges)
    idx={e:j for j,e in enumerate(es)}
    adj={}
    for a,b in es:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    masks=[set() for _ in es]

    def walk(path,mask):
        if mask:
            counts=tuple(int(v in (path[0],path[-1])) for v in ports)
            for j in range(len(es)):
                if (mask>>j)&1:
                    masks[j].add((mask,counts))
        for v in adj[path[-1]]-set(path):
            walk(path+[v],mask | (1<<idx[ed(path[-1],v)]))
    for v in adj:
        walk([v],0)

    @lru_cache(None)
    def dp(U):
        if not U:
            return {(0,)*len(ports):0}
        idx=(U & -U).bit_length()-1
        best={}
        for m,c in masks[idx]:
            if m & U == m:
                for k,val in dp(U^m).items():
                    key=tuple(a+b for a,b in zip(c,k))
                    best[key]=min(best.get(key,float("inf")),val+1)
        return best
    return dp((1<<len(es))-1)


def compare(blocks):
    all_edges=set().union(*blocks)
    V=[{x for e in B for x in e} for B in blocks]
    cut={v for S in V for v in S if sum(v in T for T in V)>1}
    ports=[sorted(S&cut) for S in V]
    ts=[tables(E,J) for E,J in zip(blocks,ports)]
    best=float("inf")
    for profiles in product(*(list(t.items()) for t in ts)):
        val=sum(count for _,count in profiles)
        for v in cut:
            tokens=[endpoint[Q.index(v)] for Q,(endpoint,_) in zip(ports,profiles) if v in Q]
            val-=min(sum(tokens)//2,sum(tokens)-max(tokens))
        best=min(best,val)
    assert best==tables(all_edges,())[()]


def main():
    rng=Random(583)
    count=0
    for _ in range(150):
        blocks=[]
        V=[0]
        v=1
        for j in range(rng.randint(2,4)):
            u=rng.choice(V)
            m=rng.choice([2,3,4]) if j<2 else 2
            ids=[u]+list(range(v,v+m-1))
            V.extend(ids[1:])
            v+=m-1
            E={ed(a,b) for a,b in zip(ids,ids[1:]+ids[:1])}
            if m==4 and rng.random()<0.6:
                E.add(ed(ids[0],ids[2]))
            blocks.append(E)
        compare(blocks)
        count+=1

    for _ in range(12000):
        k=rng.randint(2,5)
        e=[rng.randint(0,8) for _ in range(k)]
        c=[rng.randint(0,4) for _ in range(k)]
        E=sum(e)
        j=max(range(k),key=lambda i:e[i])
        expected=min(E//2,E-e[j]+sum(c)-c[j])
        actual=max(min(E//2,E+sum(s)-max(u+2*v for u,v in zip(e,s)))
                   for s in product(*(range(x+1) for x in c)))
        assert actual==expected
    print(f"Checked {count} exact block-tree path numbers and 12,000 splitting profiles")


if __name__=="__main__":
    main()
