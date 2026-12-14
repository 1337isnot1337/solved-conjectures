from itertools import product
from collections import Counter, defaultdict

roots_by_face = ((0,1),(1,2),(2,0))
tally=Counter()
for choice in product((0,1),repeat=9):
    bits=choice[:6]; gap=choice[6:]
    p=list(range(18))
    def rep(x):
        while p[x]!=x:x=p[x]
        return x
    def join(x,y):p[rep(x)]=rep(y)
    spokes=defaultdict(list)
    for f,rr in enumerate(roots_by_face):
        for j,r in enumerate(rr):
            k=(2+2*gap[f])*j
            b=bits[2*f+j]
            spokes[r].append((6*f+k,6*f+(k+(1 if b else -1))%6,b))
    if any(a[2]==b[2] for a,b in spokes.values()):continue
    for ((a,x,_),(b,y,_)) in spokes.values():
        join(a,b);join(x,y)
    F=[tuple(rep(6*j+i) for i in range(6)) for j in range(3)]
    if any(len(set(f))!=6 for f in F):continue
    if any(len(set(F[i])&set(F[(i+1)%3]))!=2 for i in range(3)):
        tally['improper intersection']+=1
        continue
    radials={rep(a):rep(x) for (a,x,_),_ in spokes.values()}
    assert len(radials)==3
    E=defaultdict(list);deg=defaultdict(set)
    for f in F:
        for a,b in zip(f,f[1:]+f[:1]):
            E[frozenset((a,b))].append((a,b))
            deg[a].add(b);deg[b].add(a)
    assert all(len(x)==1 or (len(x)==2 and x[0]==x[1][::-1]) for x in E.values())
    bd=dict(x[0] for x in E.values() if len(x)==1)
    assert len(bd)==sum(len(x)==1 for x in E.values())
    assert set(bd)==set(bd.values())
    rings=[]
    while bd:
        u=next(iter(bd));v=u;L=[]
        while True:
            L.append(v);v=bd.pop(v)
            if v==u:break
        if len(L)==12:
            loc=[i for i,u in enumerate(L) if u in radials]
            assert len(loc)==3 and all((b-a)%12==4 for a,b in zip(loc,loc[1:]+loc[:1]))
            assert all(any(set(L[i:i+5] if i+5<=12 else (L+L)[i:i+5])<=set(f) for f in F) for i in loc)
        rings.append(L)
    profile=[]
    for L in rings:
        assert all(len(deg[u]) in (2,3) for u in L)
        assert all(v not in (L[i-1],L[(i+1)%len(L)]) for i,u in enumerate(L)
                   if (v:=radials.get(u)) is not None)
        # At a marked root the unglued boundary spokes have the same slot,
        # hence no internal path is needed to lift this boundary.
        t=sum(len(deg[u])==2 or u in radials for u in L)
        profile.append((len(L),t,sum(u in radials for u in L)))
    tally[tuple(sorted(profile))]+=1
expected={
    'improper intersection':30,
    ((4,2,1),(8,7,2)):6,
    ((4,3,2),(8,6,1)):6,
    ((6,4,1),(6,5,2)):12,
    ((6,3,0),(6,6,3)):2,
    ((12,12,3),):2,
}
assert tally==expected, tally
print(tally)
