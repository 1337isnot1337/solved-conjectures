#!/usr/bin/env python3
from collections import Counter
import random

def comps(m,r):
    if r==1:
        yield (m,)
    else:
        for x in range(1,m-r+2):
            for z in comps(m-x,r-1):
                yield (x,)+z

def layout(ks,gaps):
    runs=[]; free={}; starts=[]; p=0
    for i,(k,u) in enumerate(zip(ks,gaps)):
        runs.append(tuple(range(p,p+2*k+2)))
        starts.extend(range(p,p+2*k,2))
        free[p+1]=free[p+2*k]=i
        free.update((j,-1) for j in range(p+2*k+2,p+2*k+2+u))
        p+=2*k+2+u
    return p,runs,free,starts

def exception(n,ks,runs,free,x,y,d):
    # The chosen arc runs positively from x to y; use reversal if the uncovered endpoint is y.
    if d==1: return "adjacent" if (1<<n.bit_length())-n==4 else None
    if d==5: return None
    ax,ay=free[x],free[y]; span={(x+i)%n for i in range(d+1)}
    if ax>=0 and ax==ay and not span<=set(runs[ax]):
        assert len(runs)==2
        return "wrap"
    if ax==ay==-1:return "both uncovered"
    if (ax==-1)!=(ay==-1):
        end=y if ax==-1 else x
        endrun=free[end]
        entering=runs[endrun][0] if ax==-1 else runs[endrun][-1]
        if (end-entering)%n==(1 if ax==-1 else n-1):
            if ks[endrun]<=2 and any(k==2 and set(run)<=span for k,run in zip(ks,runs)):
                return "one uncovered"
    return None

def paths(n, starts,x,y):
    adj=[[] for i in range(n)]
    def e(a,b,w):adj[a].append((b,w));adj[b].append((a,w))
    for i in range(n):e(i,(i+1)%n,1)
    for i in starts:e(i,(i+3)%n,3)
    ls={}
    def dfs(q,vis,l):
        v=q[-1]
        if v==y: ls.setdefault(l,tuple(q));return
        for j,w in adj[v]:
            if not (vis>>j)&1:dfs(q+[j],vis|1<<j,l+w)
    dfs([x],1<<x,0)
    return ls

def physical(n,starts,route,length):
    # Expand every weighted edge with its own internal vertices.
    atom={}
    fresh=n
    def add(a,b,w):
        nonlocal fresh
        walk=[a,*range(fresh,fresh+w-1),b]
        fresh+=w-1
        atom[a,b],atom[b,a]=walk,walk[::-1]
    for i in range(n):add(i,(i+1)%n,1)
    for i in starts:add(i,(i+3)%n,3)
    add(route[-1],route[0],9)
    q=[route[0]]
    for a,b in zip(route,(*route[1:],route[0])): q.extend(atom[a,b][1:])
    assert len(q)-1==length and q[0]==q[-1] and len(set(q[:-1]))==length

def main():
    rng=random.Random(296)
    tally=Counter(); bounds={}
    for n in range(12,37,4):
        P=1<<n.bit_length()
        if n==P//2:continue
        m=P//4-1;r=n//2-P//4
        if n<=32:
            distributions=((ks,tuple(int(a==i)+int(b==i) for i in range(r)))
                           for ks in comps(m,r) for a in range(r) for b in range(a,r))
        else:
            def sampled():
                for _ in range(12):
                    sep=[0,*sorted(rng.sample(range(1,m),r-1)),m]
                    ks=tuple(b-a for a,b in zip(sep,sep[1:]));u=[0]*r
                    for z in range(2):u[rng.randrange(r)]+=1
                    yield ks,tuple(u)
            distributions=sampled()
        for ks,g in distributions:
            n0,runs,free,starts=layout(ks,g)
            assert n0==n
            for d in (1,5,9):
                for x in free:
                    y=(x+d)%n
                    if y not in free: continue
                    shape=exception(n,ks,runs,free,x,y,d)
                    old=paths(n,starts,x,y)
                    lengths={p+9 for p in old}
                    hits={v for v in lengths if v&(v-1)==0}
                    assert (not hits)==bool(shape),(n,ks,g,d,x,y,shape,lengths,hits)
                    for v in hits: physical(n,starts,old[v-9],v)
                    tally[shape or "forced"]+=1
                    if shape: bounds.setdefault(shape,(n,ks,g,x,y,sorted(lengths)))
    assert tally=={"adjacent":676,"forced":3792,"one uncovered":112,"wrap":13,"both uncovered":55}
    print(f"{sum(tally.values())} exact one-ear fixtures:",dict(tally))
    print("First witness per dyadic-free geometry:",bounds)

if __name__ == "__main__": main()
