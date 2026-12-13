"""Independent finite cycle-space and path-spectrum audit for odd returns."""
from collections import defaultdict
from itertools import pairwise


def fixture(m):
    by_id=[]
    edges={}
    def add(u,v,w):
        ix=len(by_id)
        by_id.append((u,v,w))
        edges[frozenset((u,v))]=ix
        return 1<<ix
    def old(p):
        return sum(1<<edges[frozenset((a,b))] for a,b in pairwise(p))
    for v in range(2*m+1):add(v,v+1,1)
    for i in range(m):
        p=[2*i,("L",i),("R",i),2*i+3]
        for a,b in pairwise(p):add(a,b,1)
    faces=[old([2*i,("L",i),("R",i),2*i+3,2*i+2,2*i+1,2*i]) for i in range(m)]
    base=by_id[:]
    diag=[]
    pred=[]
    for i in range(m):
        a,b=("L",i),("R",i)
        match=old([a,b])
        diag.append(add(a,b,5+4*(i%3))|match)
        if i:
            a,b=("L",i),("R",i-1)
            rung=old([a,2*i,2*i+1,b])
            pred.append(add(a,b,1+4*((i+1)%4))|rung)
    return by_id,faces+diag+pred,set(pred),base


def simple_cycle(es,mask):
    adj=defaultdict(list)
    length=0
    while mask:
        k=mask&-mask
        mask-=k
        u,v,w=es[k.bit_length()-1]
        adj[u].append(v)
        adj[v].append(u)
        length+=w
    if not adj or any(len(ns)!=2 for ns in adj.values()):
        return 0
    v=next(iter(adj))
    todo=[v]
    seen={v}
    while todo:
        for u in adj[todo.pop()]:
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return length if len(seen)==len(adj) else 0


def spectra(base,m):
    adj=defaultdict(set)
    for u,v,w in base:
        assert w==1
        adj[u].add(v)
        adj[v].add(u)
    checked=0
    for i in range(m):
        for j in (i-1,i):
            if j<0: continue
            goal=("R",j)
            start=("L",i)
            lengths=set()
            def visit(v,seen):
                if v==goal:
                    lengths.add(len(seen)-1)
                    return
                for u in adj[v]-seen:
                    visit(u,seen|{u})
            visit(start,{start})
            expected=set(range(1,4*m+2,4))
            if i!=j:
                expected=(expected-{1})|{3}
            assert lengths==expected,(m,i,j,lengths,expected)
            checked+=1
    return checked


def main():
    total=cycles=paths=0
    for m in range(1,8):
        es,generators,pred,base=fixture(m)
        masks=[0]
        for g in generators:
            masks += [x^g for x in masks]
        total+=len(masks)
        for s in masks:
            n=simple_cycle(es,s)
            if n:
                assert (n%4==0 and s in pred) or (n%4==2 and s not in pred),(m,s,n)
                cycles+=1
        paths+=spectra(base,m)
    print(f"Replayed {total} cycle-space sets, {cycles} actual simple cycles, and {paths} exact strip path spectra.")


if __name__=="__main__":
    main()
