#!/usr/bin/env python3
"""Enumerate the four known facial polygons of the separated-decagon case."""
from itertools import product
from collections import Counter, defaultdict

def edge(x,y): return tuple(sorted((x,y)))
def ring(xs): return list(zip(xs,xs[1:]+xs[:1]))

def disk(p,q,offset):
    a=offset
    b=offset+p-1
    c=list(range(a,b+1))
    d=[b]+list(range(b+1,b+q-1))+[a]
    return [c,d], (a,b)

def templates(ff,rr):
    perim=[ring(f)[:-1] for f in ff]
    options=[[(None,None)]+list(product(perim[i],perim[j]))
             for i,j in ((0,2),(0,3),(1,2),(1,3))]
    allverts=set(sum(ff,[]))
    roots=set(sum(rr,()))
    for pairs in product(*options):
        mp={}
        back={}
        good=True
        for e,h in pairs:
            if e is None: continue
            for x,y in zip(e,reversed(h)):
                if (x in roots and y in roots or
                    y in mp and mp[y]!=x or x in back and back[x]!=y):
                    good=False; break
                mp[y]=x; back[x]=y
            if not good: break
        if not good: continue
        gg=[[mp.get(x,x) for x in f] for f in ff]
        edges=[{edge(*e) for e in ring(f)} for f in gg]
        claimed=[set() if e is None else {edge(*e)} for e,h in pairs]
        for (i,j),cc in zip(((0,2),(0,3),(1,2),(1,3)),claimed):
            if edges[i]&edges[j]!=cc or set(gg[i])&set(gg[j])!=set(sum(list(cc),())):
                good=False;break
        if not good:continue
        rr_new=[tuple(mp.get(v,v) for v in pair) for pair in rr]
        roots_new=set(sum(rr_new,()))
        assert len(roots_new)==4
        nn=defaultdict(set)
        ee=set.union(*edges)
        for a,b in ee:nn[a].add(b);nn[b].add(a)
        if any(len(n)>3 for n in nn.values()):continue
        if any(len(nn[v])!=3 for v in roots_new):continue
        color={}
        for v in nn:
            if v in color:continue
            color[v]=0
            q=[v]
            for a in q:
                for b in nn[a]:
                    if b not in color:color[b]=1-color[a];q.append(b)
                    elif color[a]==color[b]:good=False;break
                if not good:break
        if good:yield gg,edges,nn,rr_new,color

def main():
    stat=Counter()
    for p,q,r,s in product((4,6,8),(4,6),(4,6,8),(4,6)):
        a,ab=disk(p,q,0)
        c,cd=disk(r,s,30)
        for gg,edges,nn,seats,color in templates(a+c,[ab,cd]):
            stat['geometric templates']+=1
            seams={edge(*x) for x in seats}
            ee=set.union(*edges)
            roots=set(sum(seats,()))
            vface=[set(x) for x in gg]
            le=[]
            for u,v in seats:
                le.extend([sorted(nn[u]-{v}),sorted(nn[v]-{u})])
            rlist=sum(seats,())
            for flags in product(*le):
                neg=dict(zip(rlist,flags))
                ll=[]
                for f in gg:
                    n=len(f)
                    gain=sum((f[(i-1)%n]==neg[v])^(f[(i+1)%n]==neg[v])
                             for i,v in enumerate(f) if v in neg)
                    ll.append(n+2*gain)
                needs=[t-l for t,l in zip((10,6,10,6),ll)]
                if any(x not in (0,2) for x in needs):continue
                on={i for i,x in enumerate(needs) if x}
                if on:
                    marks=[e for e in ee-seams if {i for i,f in enumerate(edges) if e in f}==on]
                else:
                    # Mark outside the four faces: both endpoints are ordinary, one
                    # exclusive to each long face, and still have a free incidence.
                    opts=[vface[i]-set.union(*(f for j,f in enumerate(vface) if j!=i))-roots
                          for i in (0,2)]
                    marks=[edge(u,v) for u,v in product(*opts)
                           if len(nn[u])==len(nn[v])==2 and
                           (color[u]!=color[v] or not (vface[0]&vface[2] or
                              set.union(*vface[:2])&set.union(*vface[2:]))) ]
                for mark in marks:
                    # An extra edge between two vertices on a selected face is a chord.
                    if mark not in ee and any(set(mark)<=f for f in vface):continue
                    stat['marked labeled templates']+=1
                    if any((12-4*(v in roots)+4*sum(v in vface[i] for i in (0,2))
                           -4*(int(v in mark)+sum(neg.get(w)==v for w in nn[v])))
                           in (4,8,16) or
                           (12-4*(v in roots)+4*sum(v in vface[i] for i in (0,2))
                           -4*(int(v in mark)+sum(neg.get(w)==v for w in nn[v])))<=0
                           for v in nn):continue
                    stat['perimeter survives']+=1
    print(dict(stat))
    assert stat['geometric templates']==7668
    assert stat['marked labeled templates']==12124
    assert stat['perimeter survives']==0
if __name__=='__main__':main()
