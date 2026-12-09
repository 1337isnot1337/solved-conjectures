"""Heuristic search on the explicit four-center obstruction fixture."""
from random import Random
from math import exp
from test_cycle_pair_repair import data,verify
from itertools import combinations

def fixture(k,r):
    g=[(i,i+1) for i in range(k-1)]
    for i in range(k):
        for j in range(r):
            a=k+2*(i*r+j)
            g.extend(((i,a),(a,a+1)))
    return g

def search(k,r,rng,steps):
    n=k*(2*r+1)
    m=n-1
    g=fixture(k,r)
    cs,rgb=data(m)
    # Take an inner core vertex as x, so the prescribed spokes are numerous.
    root=1
    out=[[] for _ in range(n)]
    adj=[[] for _ in range(n)]
    for a,b in g:
        adj[a].append(b)
        adj[b].append(a)
    todo=[(root,-1)]
    while todo:
        a,p=todo.pop()
        for b in adj[a]:
            if b!=p:
                todo.append((b,a))
                if a!=root:
                    out[a].append((a,b));out[b].append((a,b))
    old=[v for v in range(n) if v!=root]
    p=old[:];rng.shuffle(p)
    mp=dict(zip(p,range(m)));mp[root]=m
    used=[set() for _ in cs]
    arcs=set().union(*map(set,out))
    def color(a):
        v,w=a
        return rgb[mp[v],mp[w]][0]
    def cost(bag):
        if len(bag)<=1: return 0
        for a,b in combinations(bag,2):
            if len(set(a+b))<4 or rgb[mp[a[0]],mp[a[1]]][1]==rgb[mp[b[0]],mp[b[1]]][1]:
                return len(bag)-2
        return len(bag)-1
    for arc in arcs: used[color(arc)].add(arc)
    score=sum(map(cost,used));best=score
    for j in range(steps):
        if not score: break
        a,b=rng.sample(old,2)
        moved=set(out[a]+out[b])
        i0={color(c) for c in moved}
        cache={i:cost(used[i]) for i in i0}
        for c in moved: used[color(c)].remove(c)
        mp[a],mp[b]=mp[b],mp[a]
        i1={color(c) for c in moved}
        for i in i1-i0: cache[i]=cost(used[i])
        for c in moved: used[color(c)].add(c)
        delta=sum(cost(used[i])-v for i,v in cache.items())
        t=0.07+0.8*(1-(j%20000)/20000)**2
        if delta<=0 or rng.random()<exp(-delta/t):
            score+=delta;best=min(best,score)
        else:
            for c in moved: used[color(c)].remove(c)
            mp[a],mp[b]=mp[b],mp[a]
            for c in moved: used[color(c)].add(c)
    if score==0:
        final=[[(mp[a],mp[b],rgb[mp[a],mp[b]][1]) for a,b in bag] for bag in used]
        recourse=verify(n,g,cs,mp,final)
        return best,j+1,recourse,sorted(mp.items())
    return best,steps,None,None

if __name__=='__main__':
    for r in (3,6,12,16):
        best,steps,L,p=search(4,r,Random(7430800+r),100000)
        print('r',r,'best score',best,'steps',steps,'recourse',L,'certificate',p,flush=True)
