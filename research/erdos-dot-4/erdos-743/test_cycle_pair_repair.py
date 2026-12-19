"""Try the oriented cycle-pair certificate; verify every found partition."""
from test_path_component_matching import shape_reps
import random
from collections import Counter, defaultdict
from test_full_donor_stars import common_endpoint_paths
from test_common_endpoint_switches import ordered

def edge(u,v):
    return (min(u,v),max(u,v))

def cycles(m):
    old={len(p):ordered(p,m) for p in common_endpoint_paths(m)}
    return [old[e]+old[m-e][-2::-1] for e in range(1,(m+1)//2)]

def data(m):
    cs=cycles(m)
    rgb={}
    for i,c in enumerate(cs):
        for a,b in zip(c,c[1:]):
            assert (a,b) not in rgb and (b,a) not in rgb
            rgb[a,b]=(i,1)
            rgb[b,a]=(i,-1)
    assert len(rgb)==m*(m-1)
    return cs,rgb

def witness(n,g,cs,rgb,rng,attempts):
    adj=[[] for _ in range(n)]
    for a,b in g:
        adj[a].append(b)
        adj[b].append(a)
    roots=sorted(range(n),key=lambda v:-len(adj[v]))
    def orient(r):
        stack=[(r,-1)]
        out=[]
        while stack:
            u,p=stack.pop()
            for v in adj[u]:
                if v!=p:
                    stack.append((v,u))
                    out.append((u,v))
        return out
    bfs={r:orient(r) for r in roots}
    def test(r,mp):
        used=[[] for _ in cs]
        for a,b in bfs[r]:
            u,v=mp[a],mp[b]
            if u==n-1: continue
            i,sgn=rgb[u,v]
            other=used[i]
            if len(other)==2: return None
            if other:
                w,z,t=other[0]
                if sgn!=t and len({u,v,w,z})==4: return None
            other.append((u,v,sgn))
        return used
    for j in range(attempts):
        r=roots[j%len(roots)]
        lab=list(range(n-1))
        rng.shuffle(lab)
        mp=dict(zip((v for v in range(n) if v!=r),lab)); mp[r]=n-1
        used=test(r,mp)
        if used is not None: return j+1,mp,used
    return attempts,None,None

def verify(n,g,cs,mp,used):
    m=n-1
    top={edge(mp[a],mp[b]) for a,b in g}
    ledger=Counter(top)
    initial={e:len(path) for path in common_endpoint_paths(m) for e in path}
    recourse=0
    for i,(c,cut) in enumerate(zip(cs,used)):
        restored={edge(a,b) for a,b in zip(c,c[1:])}
        for a,b,_ in cut:
            restored.remove(edge(a,b))
            restored.add(edge(m,b))
        h=defaultdict(set)
        for a,b in restored:
            h[a].add(b)
            h[b].add(a)
        assert len(restored)==m and max(map(len,h.values()))==2
        endpoints=sorted(v for v in h if len(h[v])==1)
        assert len(endpoints) in (0,2)
        trail=[endpoints[0] if endpoints else min(h)]
        while len(trail)<=m:
            opts=set(h[trail[-1]])-set(trail[-2:-1])
            if not opts: break
            trail.append(min(opts))
        assert len(trail)==m+1
        assert {edge(a,b) for a,b in zip(trail,trail[1:])}==restored
        e=i+1
        for p in (trail[:e+1],trail[e:]):
            assert len(set(p))==len(p)
            part=[edge(a,b) for a,b in zip(p,p[1:])]
            ledger.update(part)
            recourse+=sum(ed in initial and initial[ed]!=len(p)-1 for ed in part)
    assert ledger==Counter(edge(a,b) for a in range(m+1) for b in range(a+1,m+1))
    return recourse

if __name__=='__main__':
    rng=random.Random(74308)
    for n in (4,6,8,10,12):
        cs,rgb=data(n-1)
        misses=[]
        hits=0; hardest=0
        for g in shape_reps(n):
            trial,mp,used=witness(n,g,cs,rgb,rng,5000)
            if mp is None:
                misses.append(g)
            else:
                verify(n,g,cs,mp,used)
                hits+=1
                hardest=max(hardest,trial)
        print(n,'hits',hits,'misses',len(misses),'max attempts on successes',hardest,'miss codes',misses[:12],flush=True)
