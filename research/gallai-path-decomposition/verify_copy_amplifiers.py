#!/usr/bin/env python3
"""Validate two-copy lower bounds and construct multi-copy path witnesses."""
from functools import cache
from itertools import combinations
from random import Random

from verify_connector_rings import plant, local_costs
from verify_treewidth_dp import direct


def edge(u,v):
    return tuple(sorted((u,v)))


def edges(path):
    return {edge(u,v) for u,v in zip(path,path[1:])}


def optimal(n,E):
    adj=[[] for _ in range(n)]
    for t,(u,v) in enumerate(E):
        adj[u].append((v,t))
        adj[v].append((u,t))
    paths={}
    def walk(v,vs,mask):
        if mask:
            paths[mask]=vs
        for w,t in adj[v]:
            if w not in vs:
                walk(w,(*vs,w),mask|(1<<t))
    for v in range(n):
        walk(v,(v,),0)
    group=[[p for p in paths if p&(1<<t)] for t in range(len(E))]
    @cache
    def cover(mask):
        if not mask:
            return ()
        first=(mask&-mask).bit_length()-1
        return min(((p,*cover(mask^p)) for p in group[first] if p&mask==p),key=len)
    return [paths[p] for p in cover((1<<len(E))-1)]


def partner(s,x,p):
    if x == p:
        return s
    if x == s:
        return p
    return (2*s-x)%p


def trace_hamilton(j,k,p):
    step=0
    order=[(p,0)]
    x=p
    while True:
        x=partner((k,j)[step],x,p)
        step^=1
        if x == p:
            break
        order.append((x,step))
    assert step==0 and len(order)==p+1 and len({x for x,_ in order})==p+1
    return order


def construct(h,E,ports,p,local):
    r=p+1
    m=len(ports)
    def place(i,L):
        return [i*h+x for x in L]
    host={edge(i*h+u,i*h+v) for i in range(r) for u,v in E}
    for s,u in enumerate(ports):
        host |= {edge(i*h+u,partner(s,i,p)*h+u) for i in range(r)}
    assert len(host) == r*len(E)+r*m//2
    out=[]
    b=0
    for P in local:
        marks=[x-h for x in P if x>=h]
        if not marks:
            out.extend(place(i,P) for i in range(r))
        elif len(marks)==1:
            s=marks[0]
            Q=P if P[-1]>=h else P[::-1]
            for i in range(r):
                j=partner(s,i,p)
                if i<j:
                    out.append(place(i,Q[:-1])+place(j,Q[-2::-1]))
        else:
            b += 1
            j,k=marks
            order=trace_hamilton(j,k,p)
            cycle=[]
            for i,direction in order:
                cycle.extend(place(i,P[1:-1] if not direction else P[-2:0:-1]))
            assert len(cycle)==len(set(cycle)) and len(cycle)>=r
            out.extend((cycle[:2],cycle[1:]+cycle[:1]))
    path_edges=[edges(P) for P in out]
    assert all(len(P)==len(set(P))>=2 for P in out)
    assert len(set().union(*path_edges))==sum(map(len,path_edges))
    assert set().union(*path_edges)==host
    assert len(out)==r*len(local)-r*m//2+2*b
    return host


def main():
    rng=Random(58321)
    doubles=constructions=exact=0
    for _ in range(550):
        h,E,_,_=plant(rng,rng.randrange(2,6))
        u,v=rng.sample(range(h),2)
        aug=[*E,(u,h),(v,h+1)]
        a=direct(aug)[0]
        host=[*E,*[(x+h,y+h) for x,y in E],(u,u+h),(v,v+h)]
        aa,s,g=local_costs(h,E,u,v)
        assert aa==a
        b=direct(host)[0]
        assert b>=2*a-2
        assert b==min(a+g,2*s)-2
        doubles+=1
    for _ in range(750):
        h,E,_,_=plant(rng,rng.randrange(1,6))
        p=rng.choice((3,5,7,11,17))
        ports=rng.choices(range(h),k=rng.randrange(2,min(p,6)+1))
        aug=[*E,*[(v,h+s) for s,v in enumerate(ports)]]
        D=optimal(h+len(ports),aug)
        a=direct(aug)[0]
        assert len(D)==a
        host=construct(h,E,ports,p,D)
        if len(host)<=12:
            v=direct(sorted(host))[0]
            b=sum(P[0]>=h and P[-1]>=h for P in D)
            assert (p+1)*(2*a-len(ports))//2 <= v <= (p+1)*(2*a-len(ports))//2+2*b
            exact+=1
        constructions+=1
    print(f"{doubles} parallel doubles, {constructions} constructive lifts, "
          f"{exact} whole-lift exact covers passed")


if __name__=="__main__":
    main()
