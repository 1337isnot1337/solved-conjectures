from collections import deque
from functools import lru_cache
from itertools import combinations
from random import Random

def canon(p):
    return min(tuple(p),tuple(p[::-1]))

def covers(n,H):
    adj=[set() for _ in range(n)]
    for u,v in H:adj[u].add(v);adj[v].add(u)
    paths={}
    def extend(p,seen):
        paths.setdefault(seen,set()).add(canon(p))
        for x in adj[p[-1]]:
            if not seen>>x&1:extend(p+[x],seen|1<<x)
    for i in range(n):extend([i],1<<i)

    @lru_cache(None)
    def opt(mask):
        if not mask:return 0,((),)
        value=n+1; bags=set()
        pivot=mask&-mask
        for u,paths_u in paths.items():
            if not u&pivot or u&mask!=u:continue
            z,C=opt(mask^u)
            if z+1<value:value=z+1;bags.clear()
            if z+1==value:
                for p in paths_u:
                    for other in C:bags.add(tuple(sorted((p,)+other)))
        return value,tuple(bags)
    return opt((1<<n)-1)[1],adj

def slots(C):
    return tuple(sorted(x for p in C for x in [p[0],p[-1]]))

def allocation(C,B):
    sl=slots(C)

    @lru_cache(None)
    def go(j,used):
        if j==len(sl):return 0,()
        y=sl[j]
        v,A=go(j+1,used)
        best=(v,(-1,)+A)
        for p in B[y]:
            if not used>>p&1:
                f,D=go(j+1,used|1<<p)
                best=max(best,(f+1,(p,)+D))
        return best
    return go(0,0)

def investigate(n,S,H,B):
    allc,adj=covers(n,H)
    score,C,A=max((z,C,al) for C in allc for z,al in (allocation(C,B),))
    if score==len(A):return 0,0
    j=A.index(-1)
    A=A[:j]+(-2,)+A[j+1:]
    slots0=slots(C)
    initial=tuple(tuple(sorted(a for x,a in zip(slots0,A) if x==v)) for v in range(n))
    original=frozenset(tuple(sorted(e)) for pp in C for e in zip(pp,pp[1:]))
    edges=H
    npath=len(C)
    moves=deque([(C,initial)])
    reached=set(moves)
    R=set()
    looked=0
    while moves:
        P,cap=moves.popleft()
        looked+=1
        v=next(i for i in range(n) if -2 in cap[i])
        R.add(v)
        assert sum(a>=0 for x in cap for a in x)==score
        assert sorted(x for x in range(n) for a in cap[x])==list(slots(P))
        assert len(P)==npath
        current=set(tuple(sorted(e)) for pp in P for e in zip(pp,pp[1:]))
        assert current<=edges
        used={a:i for i in range(n) for a in cap[i] if a>=0}
        for s in B[v]:
            assert s in used
            y=used[s]
            if y==v:continue
            ctl=[list(x) for x in cap]
            ctl[v].remove(-2);ctl[y].remove(s)
            ctl[v].append(s);ctl[y].append(-2)
            item=(P,tuple(tuple(sorted(x)) for x in ctl))
            if item not in reached:reached.add(item);moves.append(item)
        i=next(j for j,p in enumerate(P) if p[0]==v or p[-1]==v)
        p=P[i]
        if p[0]!=v:p=p[::-1]
        for x in adj[v]:
            z=next(j for j,pp in enumerate(P) if x in pp)
            if z==i:
                h=p.index(x)
                if h==1:continue
                candidates=[(p[h-1],(canon(p[:h][::-1]+p[h:]),))]
            else:
                q=P[z]
                assert x not in (q[0],q[-1])
                candidates=[]
                for b in (q,q[::-1]):
                    h=b.index(x)
                    candidates.append((b[h+1],(canon(p[::-1]+b[:h+1][::-1]),canon(b[h+1:]))))
            for y,newpaths in candidates:
                ctl=[list(x) for x in cap]
                ctl[v].remove(-2);ctl[y].append(-2)
                Q=tuple(sorted(tuple(pp for k,pp in enumerate(P) if k not in (i,z))+newpaths))
                item=(Q,tuple(tuple(sorted(x)) for x in ctl))
                if item not in reached:reached.add(item);moves.append(item)
    hn=set.union(set(),*(adj[v] for v in R))-R
    fn={x for v in R for x in range(n) if tuple(sorted((v,x))) in original and x not in R}
    sn=set.union(set(),*(set(B[v]) for v in R))
    ports={a for v in R for a in initial[v] if a>=0}
    assert hn<=fn and sn<=ports
    assert len(hn)+len(sn)<=2*len(R)-1
    p=sum(len(initial[v]) for v in R)
    alpha=max(len(I) for k in range(len(R)+1) for I in combinations(R,k)
              if all(tuple(sorted((u,v))) not in H for u,v in combinations(I,2)))
    assert p<=2*alpha
    return 1,looked

def main():
    rng=Random(102701)
    rich=0; states=0
    for _ in range(500):
        n=rng.randint(1,6);S=rng.randrange(5)
        H={e for e in combinations(range(n),2) if rng.random()<.4}
        B=[tuple(s for s in range(S) if rng.random()<.55) for _ in range(n)]
        a,b=investigate(n,S,H,B)
        rich+=a;states+=b
    assert rich and states>rich
    print("Generated instances: 500; unmatched closures:",rich,"; audited reachable states:",states)

if __name__=='__main__':main()
