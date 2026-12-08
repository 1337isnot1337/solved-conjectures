"""Higher-cut cycle groups with separated cuts; verify both matchings."""
from itertools import combinations
from random import Random
from test_cycle_pair_repair import data,edge
from test_cycle_pair_flexible import match,gadget_rows

def chains(c,bag):
    ids=[i for i,(a,b) in enumerate(zip(c,c[1:])) if edge(a,b) in bag]
    assert len(ids)==len(bag)
    cyc=c[:-1]*2
    return [cyc[a+1:b+1] for a,b in zip(ids,ids[1:]+[ids[0]+len(c)-1])]

def length_options(segments,m):
    if len(segments)==3:
        return {min(len(s),m-len(s)): (j,) for j,s in enumerate(segments)}
    assert len(segments)==4
    out={}
    for js in combinations(range(4),2):
        e=sum(len(segments[j]) for j in js)
        if e<=m//2: out[e]=js
    return out

def solve(cs,rgb,top):
    m=len(cs[0])-1
    cut=[[] for _ in cs];forbid=set()
    for a,b in top:
        if b==m: forbid.add(a)
        else: cut[rgb[a,b][0]].append((a,b))
    if max(map(len,cut))>4: return
    rows=gadget_rows(cs,[F if len(F)<3 else [] for F in cut],forbid)
    lens=[]; high={}
    for i,(c,F) in enumerate(zip(cs,cut)):
        if len(F)<3:
            lens.append((i,set(range(1,m//2+1))))
            continue
        seg=chains(c,F)
        if min(map(len,seg))<2: return
        opts=length_options(seg,m)
        high[i]=seg,opts
        lens.append((i,set(opts)))
        rows.extend((i,{s[0],s[-1]}-forbid) for s in seg)
    reps=match(rows,len(cs)); ls=match(lens,len(cs))
    if reps is None or ls is None: return
    ledger=set(top)
    for i,(c,F,sp,[e]) in enumerate(zip(cs,cut,reps,ls)):
        restored={edge(a,b) for a,b in zip(c,c[1:])}-set(F)
        restored.update(edge(v,m) for v in sp)
        if i in high:
            seg,opts=high[i]
            js=opts[e]
            # For 3 segments use the compatible one as a 1-arm path;
            # for 4 use the compatible pair as a 2-arm path.
            oriented=[]
            for s in seg:
                t=set(sp)&{s[0],s[-1]}
                assert len(t)==1
                oriented.append(s if s[-1] in t else s[::-1])
            def path(indices):
                indices=list(indices)
                a=oriented[indices[0]]+[m]
                return a if len(indices)==1 else a+oriented[indices[1]][::-1]
            paths=[path(js),path(j for j in range(len(seg)) if j not in js)]
        else:
            g={}
            for a,b in restored:
                g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
            ends=sorted(v for v in g if len(g[v])==1)
            trail=[ends[0] if ends else min(g)]
            while len(trail)<=m:
                nxt=g[trail[-1]]-set(trail[-2:-1])
                assert nxt
                trail.append(min(nxt))
            paths=[trail[:e+1],trail[e:]]
        assert sorted(len(p)-1 for p in paths)==[e,m-e]
        assert all(len(set(p))==len(p) for p in paths)
        lists=[edge(a,b) for p in paths for a,b in zip(p,p[1:])]
        assert len(lists)==len(restored)==m and set(lists)==restored
        assert ledger.isdisjoint(restored)
        ledger|=restored
    assert ledger==set(combinations(range(m+1),2))
    return [len(F) for F in cut],ls,reps

def sample():
    rng=Random(74310)
    found={}
    for n in (8,10,12,14,16,18):
        cs,rgb=data(n-1)
        hits=[0]*5
        for _ in range(3000):
            code=[rng.randrange(n) for _ in range(n-2)]
            deg=[1]*n
            for v in code: deg[v]+=1
            top=[]
            for v in code:
                u=deg.index(1)
                top.append(edge(u,v))
                deg[u]-=1;deg[v]-=1
            top.append(tuple(i for i,d in enumerate(deg) if d==1))
            ans=solve(cs,rgb,top)
            if ans:
                counts,ls,reps=ans
                t=max(counts)
                hits[t]+=1
                if t>=3 and t not in found:
                    found[t]=n,top,counts,ls,reps
        print(n,'verified',hits,flush=True)
    for cap,ans in sorted(found.items()):
        print(cap,ans)
    assert set(found)=={3,4}
if __name__=='__main__':
    sample()
