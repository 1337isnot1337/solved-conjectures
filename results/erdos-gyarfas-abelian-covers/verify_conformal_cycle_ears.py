#!/usr/bin/env python3
"""Physical checks for shortest conformal four-divisible cycle constraints."""
from itertools import combinations
from random import Random


def edge(u,v):
    return tuple(sorted((u,v)))


def circular_runs(starts,N):
    a=sorted(starts)
    if not a:
        return []
    i=next((j for j in range(len(a)) if (a[(j+1)%len(a)]-a[j])%N!=2),None)
    if i is None:
        return None
    out=[[]]
    for x in a[i+1:]+a[:i+1]:
        if out[-1] and (x-out[-1][-1])%N!=2:
            out.append([])
        out[-1].append(x)
    return out


def ring_witnesses(N,starts):
    C={edge(i,(i+1)%N) for i in range(N)}
    dirs={s:(N+2*j,N+2*j+1) for j,s in enumerate(sorted(starts))}
    E=set(C)
    for s,(a,b) in dirs.items():
        E.update((edge(s,a),edge(a,b),edge(b,(s+3)%N)))
    runs=circular_runs(starts,N)
    if runs is None:
        a=min(starts)
        runs=[[(a+2*i)%N for i in range(len(starts)-1)]]
    else:
        assert len(starts)+len(runs)<=N//2
    count=0
    hits=0
    for k in range(sum(len(r)-1 for r in runs)+1):
        f=set(C)
        rest=k
        for r in runs:
            take=min(rest,len(r)-1)
            if not take:
                continue
            rest-=take
            chosen=r[:take+1]
            s=chosen[0]
            for i in range(2*take+3):
                f.remove(edge((s+i)%N,(s+i+1)%N))
            for j,u in enumerate(chosen):
                a,b=dirs[u]
                f.update((edge(u,a),edge(a,b),edge(b,(u+3)%N)))
                if j:
                    f.add(edge((u+1)%N,u))
        assert not rest and len(f)==N+2*k and f<=E
        adj={}
        for u,v in f:
            adj.setdefault(u,set()).add(v)
            adj.setdefault(v,set()).add(u)
        assert all(len(a)==2 for a in adj.values())
        seen={0} if 0 in adj else {min(adj)}
        stack=list(seen)
        for u in stack:
            for v in adj[u]-seen:
                seen.add(v)
                stack.append(v)
        assert len(seen)==len(adj)==len(f)
        count+=1
        hits+=len(f)&(len(f)-1)==0
    return count,hits


def perfect_on(V,E):
    if not V:
        return True
    d={x:set() for x in V}
    for u,v in E:
        if u in d and v in d:
            d[u].add(v)
            d[v].add(u)
    x=min(V,key=lambda z:len(d[z]))
    return any(perfect_on(V-{x,y},E) for y in d[x])


def closing_audit():
    fixtures=0
    for L in range(6,22,2):
        N=2*L
        for q in range(1,6):
            for d in range(1,L+1):
                a=(2*d-1)%N
                if q==1 and a in (1,N-1):
                    continue
                s=1
                t=(s+a)%N
                ear=[s]+list(range(N,N+2*q-2))+[t]
                E={edge(i,(i+1)%N) for i in range(N)}
                E.update(edge(x,y) for x,y in zip(ear,ear[1:]))
                lengths=[]
                for step in (-1,1):
                    path=[s]
                    while path[-1]!=t:
                        path.append((path[-1]+step)%N)
                    cyc=path+ear[-2:0:-1]
                    assert len(cyc)==len(set(cyc))
                    assert all(edge(x,y) in E for x,y in zip(cyc,cyc[1:]+cyc[:1]))
                    assert perfect_on(set(range(N+2*q-2))-set(cyc),E)
                    lengths.append(len(cyc))
                assert sum(x%4==0 for x in lengths)==1
                allows=next(x for x in lengths if x%4==0)>=2*L
                assert allows==((q>=d) if (q-d)%2==0 else (d>=L-q+1))
                fixtures+=1
    return fixtures


def gates():
    results=[]
    for L in range(6,183,2):
        if L&(L-1)==0:
            continue
        S={L-2,0,1,3}
        for v in range(1,L):
            if min(v,L-v) in (1,3):
                continue
            common=S & {(p+v)%L for p in S}
            for x,y in combinations(sorted(common),2):
                if min(y-x,L+x-y) not in (1,3):
                    results.append((L,v,x,y))
    assert results==[(10,5,3,8)]
    return results


def main():
    rng=Random(642214)
    copies=cycles=hits=0
    for N in range(12,93,4):
        for j in range(100):
            starts=set()
            if j==0:
                starts=set(range(0,N,2))
            else:
                a=list(range(N)); rng.shuffle(a)
                for s in a[:rng.randrange(N)]:
                    if all((s-t)%N not in (1,3,N-1,N-3) for t in starts):
                        starts.add(s)
            c,h=ring_witnesses(N,starts)
            copies+=1
            cycles+=c
            hits+=h
    print(f"{closing_audit()} conformal ear fixtures; {copies} ring fixtures, {cycles} actual cycles ({hits} dyadic)")
    print(f"Exceptional directed gate after both spacing checks: {gates()}")


if __name__=="__main__":
    main()
