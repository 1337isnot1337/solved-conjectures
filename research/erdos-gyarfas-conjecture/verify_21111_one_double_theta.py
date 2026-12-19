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
                if (x in rr[0] or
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

def physical(ee,seams,neg,mark,highgroups):
    def site(v,w):
        if v in highgroups:return 4*v+int(w not in highgroups[v])
        return 4*v+int(w==neg[v]) if v in neg else 4*v
    adj=defaultdict(set)
    def add(a,b):adj[a].add(b);adj[b].add(a)
    for i,(a,b) in enumerate(sorted(ee)):
        x,y=site(a,b),site(b,a)
        if (a,b)==mark:
            add(x,1000);add(1000,1001);add(1001,y)
        else:
            add(x,y)
            if (a,b) in seams:add(4*a+1,4*b+1)
    for v in set(neg)|set(highgroups):
        add(4*v,4*v+2);add(4*v+2,4*v+1)
    return adj

def dyadic(adj):
    for start in adj:
        def dfs(v,d,used):
            for w in adj[v]:
                if w==start:
                    if d in (4,8,16):return True
                elif w>start and w not in used and d<16:
                    if dfs(w,d+1,used|{w}):return True
            return False
        if dfs(start,1,{start}):return True
    return False

def pat(v,nn,high,neg,faces,mark):
    t=sum(v in f for f in faces[:3])
    q=sum(w in high or neg.get(w)==v for w in nn[v])
    length=12+4*t-4*(int(v in high or v in neg)+int(v in mark)+q)
    return length>0 and length not in (4,8,16)

def main():
    stat=Counter(); examples=[]
    for p,q,r,s in product((4,6),(4,6),(6,8),(4,6)):
        a,rs=disk(p,q,0)
        c,ab=disk(r,s,30)
        for gg,edges,nn0,seats,col in templates(a+c,[rs,ab]):
            stat['base geometric']+=1
            high,lo=map(set,seats)
            R,S=seats[0]
            A,B=seats[1]
            eab=edge(A,B)
            ff=[set(f) for f in gg]
            ee0=set.union(*edges)
            free=[x for x in ff[2]-ff[0]-ff[1]-ff[3] if len(nn0[x])==2 and x not in lo]
            conn=bool(set.union(*ff[:2])&set.union(*ff[2:]))
            for u,v in product(free,repeat=2):
                if u==v or col[u]==col[v] or (conn and (col[u]==col[R] or col[v]==col[S])):continue
                if edge(u,v) in edges[2]:continue
                nn={x:set(n) for x,n in nn0.items()}
                for x,y in ((R,u),(S,v)):nn[x].add(y); nn[y].add(x)
                ee=ee0|{edge(R,u),edge(S,v)}
                for a,b in product(sorted(nn[A]-{B}),sorted(nn[B]-{A})):
                    neg={A:a,B:b}
                    if a in high or b in high: continue
                    ll=[]
                    for f in gg:
                        n=len(f)
                        gain=sum(v in high or ((f[(i-1)%n]==neg[v])^(f[(i+1)%n]==neg[v]))
                                 for i,v in enumerate(f) if v in high or v in neg)
                        ll.append(n+2*gain)
                    needs=[t-l for t,l in zip((10,10,10,6),ll)]
                    if any(x not in (0,2) for x in needs):continue
                    on={i for i,x in enumerate(needs) if x}
                    if on:
                        marks=[e for e in ee0-{eab} if not (set(e)&(high|{u,v})) and
                               {i for i,f in enumerate(edges) if e in f}==on]
                    else:
                        opts=[{v for v in ff[i]-set.union(*(f for j,f in enumerate(ff) if j!=i))-high-lo
                               if len(nn[v])==2} for i in range(3)]
                        # If disks were disjoint, their relative color is set by R-u.
                        col2={v: (col[v]^(col[R]==col[u])) if not conn and v in ff[2]|ff[3]
                              else col[v] for v in nn}
                        marks=[edge(x,y) for i,j in ((0,1),(0,2),(1,2))
                               for x,y in product(opts[i],opts[j])
                               if col2[x]!=col2[y] and edge(x,y) not in ee]
                    for mark in marks:
                        stat['marked candidates']+=1
                        if not all(pat(x,nn,high,neg,ff,mark) for x in nn):continue
                        # The two arcs of H between u and v must have lengths 3 and 7.
                        f=gg[2]
                        i,j=f.index(u),f.index(v)
                        if i>j:i,j=j,i
                        arc=f[i:j+1]
                        length=len(arc)-1+2*sum(edge(x,y)==mark for x,y in zip(arc,arc[1:]))
                        length+=2*sum((arc[k-1]==neg[z])^(arc[k+1]==neg[z])
                                     for k,z in enumerate(arc[1:-1],1) if z in neg)
                        if length not in (3,7):continue
                        stat['perimeter and theta survive']+=1
                        if dyadic(physical(ee|{mark},{eab},neg,mark,{R:{S,u},S:{R,v}})):continue
                        raise AssertionError((gg,seats,(u,v),neg,mark))
                        if len(examples)<10:examples.append((gg,seats,(u,v),neg,mark))
    print(dict(stat));assert stat["base geometric"]==1824
    assert stat["marked candidates"]==3884 and stat["perimeter and theta survive"]==4

if __name__=='__main__': main()
