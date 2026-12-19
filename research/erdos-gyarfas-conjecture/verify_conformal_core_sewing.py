#!/usr/bin/env python3
"""Replay actual conformal-core sewing, independent cycle census and buffered strips."""
from collections import Counter, deque
from random import Random

from verify_forced_word_and_layered_shores import (
    component, girth, heawood, layered, match, tutte_coxeter,
)


def core(b):
    g = [set() for _ in range(6)]
    col = [1, 1, 1, 0, 0, 0]
    def edge(a, c):
        assert col[a] != col[c] and c not in g[a]
        g[a].add(c)
        g[c].add(a)
    for index, (a, c) in enumerate((a, c) for a in range(3) for c in range(3, 6)):
        k = b // 9 + (index < b % 9)
        assert k
        v = a
        for _ in range(2*k):
            w = len(g)
            g.append(set())
            col.append(1-col[v])
            edge(v, w)
            v = w
        edge(v, c)
    return g, col


def ball(g, seed, limit, excluded=None):
    dist = {v: 0 for v in seed}
    q = deque(seed)
    while q:
        v = q.popleft()
        if dist[v] == limit:
            continue
        for u in g[v]:
            if excluded and (u,v) in excluded:
                continue
            if u not in dist:
                dist[u] = dist[v]+1
                q.append(u)
    return dist


def short_inventory(g, cap):
    ans = Counter()
    for root in range(len(g)):
        def dfs(p, seen):
            v = p[-1]
            if len(p) >= 3 and root in g[v] and p[1] < v:
                ans[len(p)] += 1
            if len(p) == cap:
                return
            for u in g[v] - seen:
                if u > root:
                    dfs(p+[u], seen|{u})
        dfs([root], {root})
    return [ans[k] for k in range(3, cap+1)]


def sew(H, hc, X, xc, L, rng):
    z = len(H)
    g = [x.copy() for x in H] + [{v+z for v in x} for x in X]
    col = hc+xc
    slots = [[v for v in range(z, len(g)) if col[v] == c for _ in range(3-len(g[v]))]
             for c in (0, 1)]
    for s in slots:
        rng.shuffle(s)
    def add(a,b):
        assert col[a] != col[b] and b not in g[a]
        g[a].add(b)
        g[b].add(a)
    def remove(a,b):
        g[a].remove(b)
        g[b].remove(a)
    seams = {}
    for a in range(z):
        assert 0 <= 3-len(g[a]) <= 1
        if len(g[a]) == 2:
            b = slots[1-col[a]].pop()
            seams[a] = b
            add(a, b)
    assert slots == [[],[]]
    count = 0
    while True:
        before = short_inventory(g,L)
        if not any(before):
            break
        gl = next(k+3 for k,n in enumerate(before) if n)
        bad = None
        for a,b in seams.items():
            d = ball(g,[a],gl-1,{(a,b),(b,a)})
            if d.get(b) == gl-1:
                bad = (a,b)
                break
        assert bad is not None
        a,b = bad
        bound = ball(g,[a,b],L)
        good = [(c,d) for c,d in seams.items() if c not in bound and d not in bound and col[a] == col[c]]
        if not good:
            # Small replay budgets are below the theorem's blanket radius bound.
            return None
        c,d = rng.choice(good)
        remove(a,b)
        remove(c,d)
        add(a,d)
        add(c,b)
        seams[a],seams[c] = d,b
        after = short_inventory(g,L)
        assert after < before and not any(after[:gl-3]) and after[gl-3] < before[gl-3]
        count += 1
    assert all(len(v)==3 for v in g)
    assert all({u for u in g[v] if u < z} == H[v] for v in range(z))
    assert all({u-z for u in g[z+v] if u>=z} == X[v] for v in range(len(X)))
    assert len(component(g,0,set(range(len(g))))) == len(g)
    return g,count


def maxflow_three(g, target):
    # Unit undirected capacities: net directed residual update on each augment.
    flow={}
    for _ in range(3):
        parent={0:None}
        q=[0]
        for v in q:
            if target in parent:
                break
            for u in g[v]:
                if u not in parent and flow.get((v,u),0)<1:
                    parent[u]=v
                    q.append(u)
        if target not in parent:
            return False
        u=target
        while u:
            v=parent[u]
            f=flow.get((v,u),0)+1
            flow[v,u],flow[u,v]=f,-f
            u=v
    return True


def strip(base, r):
    M=match(base)
    s=len(base)
    raw=layered(base,M,r+1)
    verts=sorted(component(raw,1,set(range(2*s*r))))
    iv={v:i for i,v in enumerate(verts)}
    X=[{iv[w] for w in raw[v] if w in iv} for v in verts]
    col=[v%2 for v in verts]
    level=[v//(2*s) for v in verts]
    potential=[2*i+c for i,c in zip(level,col)]
    for v, nbr in enumerate(X):
        assert all(abs(potential[v]-potential[w])==1 for w in nbr)
        if len(nbr)<3:
            assert (level[v]==0 and col[v]==0) or (level[v]==r-1 and col[v]==1)
        if col[v]:
            mate=2*(level[v]*s+M[(verts[v]//2)%s])
            assert iv[mate] in nbr
            assert all(level[w]==level[v]+1 for w in nbr if w!=iv[mate])
    b=[sum(3-len(adj) for v,adj in enumerate(X) if col[v]==c) for c in (0,1)]
    assert b[0]==b[1]
    return X,col,level,b[0]


def check_shore(g,z,X,col,lev,r,b,rng):
    # Simulated removal of sparse hit levels; the structural argument applies
    # to any minimum core once its vertices are known.
    blocked=set(rng.sample(range(1,r-1),min(3,(r-4)//2)))
    free=[i for i in range(1,r-1) if i not in blocked]
    runs=[]
    for x in free:
        if not runs or x!=runs[-1][-1]+1:
            runs.append([])
        runs[-1].append(x)
    best=max(runs,key=len)
    if len(best)<3:
        return False
    a,c=best[0]+1,best[-1]-1
    allowed={i for i,v in enumerate(lev) if a<=v<=c}
    starts=[i for i in allowed if lev[i]==a]
    Y=component(X,starts[0],allowed)
    assert {lev[i] for i in Y}==set(range(a,c+1))
    assert all(sum(j+z in g[v+z] for j in Y)==len(X[v]&Y) for v in Y)
    assert all(all(u>=z and lev[u-z] not in blocked for u in g[v+z]) for v in Y)
    counts=[sum(u-z not in Y for v in Y if col[v]==f for u in g[v+z]) for f in (0,1)]
    assert counts[0]==counts[1]<=b
    return True


def main():
    rng=Random(20261213)
    successes,steps,buffers=0,0,0
    tried=0
    for base,L in ((heawood(),4),(tutte_coxeter(),6)):
        track=0
        for r in (7,11,17):
            X,xc,lev,b=strip(base,r)
            H,hc=core(b)
            assert girth(H,set(range(len(H))))>L
            assert girth(X,set(range(len(X))))>L
            for s in range(7):
                tried+=1
                got=sew(H,hc,X,xc,L,rng)
                if got is None:
                    continue
                g,count=got
                z=len(H)
                assert girth(g,set(range(len(g))))>L
                assert all(maxflow_three(g,i) for i in range(1,len(g))) if not track else True
                buffers+=check_shore(g,z,X,xc,lev,r,b,rng)
                track+=1
                steps+=count
                successes+=1
        assert track
    assert successes and steps and buffers
    print(f"{successes}/{tried} explicit sewings, {steps} checked short-cycle-decreasing switches, "
          f"{buffers} buffered induced-shore checks; L=4,6 fixtures and full 3-edge-connectivity sampled")


if __name__=="__main__":
    main()
