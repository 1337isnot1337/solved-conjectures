"""Exact color-component transpositions for #743, not a packing proof."""
from collections import deque
from itertools import combinations, permutations
from functools import cache
from test_full_donor_stars import packings
from test_common_leaf_exchange import normalize, profile, typ

def relabel(es,p):
    return tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in es))

def moves(P,n):
    color={e:c for c,es in enumerate(P) for e in es}
    for x,y in combinations(range(n),2):
        adj=[set() for es in P]
        for z in range(n):
            if z in (x,y): continue
            a=color[tuple(sorted((x,z)))]
            b=color[tuple(sorted((y,z)))]
            if a!=b:
                adj[a].add(b)
                adj[b].add(a)
        p=list(range(n));p[x],p[y]=y,x
        live={i:i for i,es in enumerate(P) if relabel(es,p)!=es}
        parts=[]
        while live:
            i=next(iter(live)); S={i}; queue=[i]
            for j in queue:
                for k in adj[j]-S:
                    S.add(k); queue.append(k)
            for j in S: del live[j]
            parts.append(S)
        if len(parts)==1:
            continue  # the sole nonidentity choice is a global relabeling
        for S in parts:
            yield tuple(relabel(es,p) if i in S else es for i,es in enumerate(P))

def audit(n):
    perms=list(permutations(range(n)))
    @cache
    def top_maps(es):
        target=min(relabel(es,p) for p in perms)
        return tuple(p for p in perms if relabel(es,p)==target)
    @cache
    def canon(P):
        return min(tuple(relabel(es,p) for es in P) for p in top_maps(P[0]))
    states={canon(normalize(P)) for P in packings(n)}
    left=set(states); sizes=[];bad=[];worst=0
    while left:
        Q=min(left);todo=deque([Q]);adj={Q:None}
        while todo:
            P=todo.popleft()
            adj[P]=set()
            for R in moves(P,n):
                assert sorted(e for es in R for e in es)==list(combinations(range(n),2))
                assert tuple(map(typ,R))==tuple(map(typ,P))
                adj[P].add(canon(R))
            assert adj[P]<=states
            for R in adj[P]-adj.keys():
                adj[R]=None;todo.append(R)
        left-=adj.keys();sizes.append(len(adj))
        dist={P:0 for P in adj if min(profile(P,n))==0}
        if not dist:
            bad.append((Q,len(adj)));continue
        todo=deque(dist)
        while todo:
            P=todo.popleft()
            for R in adj[P]-dist.keys():
                dist[R]=dist[P]+1;todo.append(R)
        assert dist.keys()==adj.keys()
        worst=max(worst,max(dist.values()))
    print(n,'states',len(states),'components',len(sizes),'largest',max(sizes),
          'bad components',len(bad),'bad states',sum(k for _,k in bad),
          'max good distance',worst,flush=True)
    for Q,k in bad[:1]:
        print('negative witness',k,profile(Q,n),Q,flush=True)

if __name__=='__main__':
    for n in (4,5,6):audit(n)

def trades(P,n,k):
    """All simultaneous within-color relabelings on at most k host labels."""
    E=set(combinations(range(n),2))
    for S in combinations(range(n),k):
        options=[]
        fixed=[v for v in range(n) if v not in S]
        for es in P:
            ps=set()
            for targets in permutations(S):
                p=dict(zip(S,targets));p.update((a,a) for a in fixed)
                ps.add(relabel(es,p))
            options.append(sorted(ps))
        def scan(i,left,path):
            if i==len(P):
                assert not left
                yield tuple(path)
                return
            for q in options[i]:
                used=set(q)
                if used<=left:yield from scan(i+1,left-used,path+[q])
        yield from scan(0,E,[])

def witness():
    P=(((0,1),(0,2),(1,3),(2,4)),((0,3),(0,4),(1,4)),((2,3),(3,4)),((1,2),))
    n=5
    assert not list(moves(P,n))
    for k in (2,3,4):
        Q=set(trades(P,n,k))
        good=[R for R in Q if min(profile(R,n))==0]
        print('K5 witness',k,'distinct outcomes',len(Q),'common-leaf outcomes',len(good),
              min(good) if good else None,flush=True)
    plateau=(((0,1),(0,2),(0,3),(0,4),(1,5)),((1,2),(2,4),(3,4),(4,5)),((1,3),(1,4),(2,3)),((0,5),(2,5)),((3,5),))
    for k in (2,3,4):
        Q=set(trades(plateau,6,k))
        good=[R for R in Q if min(profile(R,6))==0]
        print('K6 witness',k,'distinct outcomes',len(Q),'common-leaf outcomes',len(good),
              min(good) if good else None,flush=True)

if __name__=='__main__':witness()
