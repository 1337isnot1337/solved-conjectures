"""Stress test of exchange directly on the chamber graph of great circles."""
from itertools import combinations
import random, collections,sys
n=12
U=(1<<n)-1
ids=[1<<i for i in range(n)]
def det(x,y,z):
    a,b,c=x
    e,f,g=y
    i,j,k=z
    return (b*g-c*f)*i + (c*e-a*g)*j + (a*f-b*e)*k
def construct():
    norms={i:tuple(random.randint(-199,199) for _ in range(3)) for i in ids}
    mar=collections.defaultdict(dict)
    for p,q in combinations(ids,2):
        c=0
        for i in ids:
            if i in (p,q): continue
            v=det(norms[p],norms[q],norms[i])
            if not v:return construct()
            if v>0:c|=i
        for t in (c,U^c^p^q):
            for b in [t,t^p,t^q,t^p^q]:
                mar[b].setdefault(p,set()).add(q)
                mar[b].setdefault(q,set()).add(p)
    assert len(mar)==134 and all(len(e)==2 for d in mar.values() for e in d.values())
    return mar
def order(mar,p):
    masks=[min(b for b,m in mar.items() if p&b and p in m and not b.bit_count()%2)]
    arc=[]
    for i in range(22):
        a=masks[-1]
        s=mar[a][p]
        k=min(s-{arc[-1]}) if arc else min(s)
        arc.append(k)
        masks.append(a^k)
    assert arc[:11]==arc[11:] and masks[0]==masks.pop()
    return masks,arc
def surgery(mar,b,p,q,h,side):
    # merge the two equal-color cells at corner h, split b and its opposite
    assert len({h,h^p^q,b,(U^b),U^h,U^h^p^q})==6
    rep={h^p^q:h,U^h^p^q:U^h}
    adj=collections.defaultdict(set)
    def im(v,k):
        if v in (b,U^b):
            if k in (p,q):return (v,v+U+1)
            return [v if k in side else v+U+1]
        return [rep.get(v,v)]
    for v in mar:
        if v.bit_count()%2:continue
        for k in mar[v]:
            for a in im(v,k):
                for c in im(v^k,k):
                    adj[a].add(c)
                    adj[c].add(a)
    assert len(adj)==134 and sum(map(len,adj.values()))==528
    # For edge count 66, a shortest antipodal path has length at least 12.
    for source in adj:
        target=U^source
        if target<source:continue
        allv={source}
        front={source}
        for d in range(1,12):
            front=set().union(*(adj[v] for v in front))-allv
            assert target not in front,(source,d,b,p,q,h)
            allv|=front
def layout(mar):
    for p in ids:
        bds,E=order(mar,p)
        for i in range(0,22,2):
            b=bds[i]
            sides=E[i:]+E[:i]
            side=[p,sides[10]]
            while side[-1]!=sides[0]:
                nxt,=mar[b][side[-1]]-{side[-2]}
                side.append(nxt)
            assert len(side)==len(mar[b])
            ks=[sides.index(q)+1 for q in side[1:]]
            assert ks==sorted(set(ks),reverse=True)
            for j,q in enumerate(side[2:-1],start=2):
                k=ks[j-1]
                m=k-1
                h=bds[(i+m)%22]
                assert (b^h).bit_count()==m and not ((b^h)&(p|q))
                assert p in mar[h][q]
                surgery(mar,b,p,q,h,side[1:j])
                yield m
random.seed(808)
hist=collections.Counter()
for j in range(int(sys.argv[1])):
    hist.update(layout(construct()))
    if j%5==0:print(j+1,sorted(hist.items()),flush=True)
print('arrangements',sys.argv[1],'directed splits',sum(hist.values()),sorted(hist.items()))

