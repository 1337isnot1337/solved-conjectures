#!/usr/bin/env python3
"""Exact four-face interface replay with one three-sector interleaver."""
from itertools import product
from collections import Counter, defaultdict

def edge(x,y): return tuple(sorted((x,y)))
def ring(xs): return list(zip(xs,xs[1:]+xs[:1]))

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
    R,S,x,y=0,1,2,3
    high={R,S}
    for g,h,t in product((4,6),(4,6,8),(4,6)):
        ls=[[R,S,y,x],[S,R]+list(range(10,10+g-2)),[R,x]+list(range(20,20+h-2))]
        long_edges=[{edge(*e) for e in ring(f)} for f in ls]
        for side in (1,2):
            for A,B in ring(ls[side]):
                if {A,B}&{R,S,y}:continue
                eab=edge(A,B)
                for kind in ('marked','singleton'):
                    if (x in eab)!=(kind=='singleton'):continue
                    # Oriented short face starts by using the seam opposite the long face.
                    tt=list(range(30,30+t))
                    E=ring(tt)
                    sides=[i for i in range(3) if i!=side]
                    opts=[[(None,None)]+[(f,g) for f in E[1:] for g in ring(ls[i])]
                          for i in sides]
                    for pairs in product(*opts):
                        mp={30:B,31:A}; back={B:30,A:31}; good=True
                        for f,g in pairs:
                            if f is None:continue
                            for u,v in zip(f,reversed(g)):
                                if v in high or u in mp and mp[u]!=v or v in back and back[v]!=u:
                                    good=False;break
                                mp[u]=v;back[v]=u
                            if not good:break
                        if not good:continue
                        T=[mp.get(z,z) for z in tt]
                        eeT={edge(*e) for e in ring(T)}
                        contacts={side:{eab}}
                        for i,(_,f) in zip(sides,pairs):contacts[i]={edge(*f)} if f else set()
                        if any(eeT&long_edges[i]!=contacts[i] or
                               set(T)&set(ls[i])!=set(sum(list(contacts[i]),()))
                               for i in range(3)):continue
                        gg=ls+[T]
                        faces=[set(f) for f in gg]
                        Es=long_edges+[eeT]
                        ee0=set.union(*Es)
                        nn0=defaultdict(set)
                        for u,v in ee0:nn0[u].add(v);nn0[v].add(u)
                        if len(nn0[R])!=4 or len(nn0[S])!=3:continue
                        if len(nn0[A])!=3 or len(nn0[B])!=3:continue
                        if any(len(n)>3 and z!=R for z,n in nn0.items()):continue
                        stat['base geometric']+=1
                        for u in faces[2]-faces[0]-faces[1]-faces[3]-{A,B}:
                            if len(nn0[u])!=2:continue
                            ee=ee0|{edge(S,u)}
                            nn={v:set(n) for v,n in nn0.items()}
                            nn[S].add(u);nn[u].add(S)
                            col={R:0}; queue=[R]; valid=True
                            for v in queue:
                                for w in nn[v]:
                                    if w not in col:col[w]=1-col[v];queue.append(w)
                                    elif col[w]==col[v]:valid=False;break
                                if not valid:break
                            if not valid:continue
                            assert len(col)==len(nn)
                            for a,b in product(sorted(nn[A]-{B}),sorted(nn[B]-{A})):
                                neg={A:a,B:b}
                                if kind=='singleton' and neg[x]!=R:continue
                                if any(v==S or v==R and z!=x for z,v in neg.items()):continue
                                if kind=='marked' and R in neg.values():continue
                                ll=[]
                                for f in gg:
                                    n=len(f)
                                    gain=sum(v in high or ((f[(i-1)%n]==neg[v])^(f[(i+1)%n]==neg[v]))
                                             for i,v in enumerate(f) if v in high or v in neg)
                                    ll.append(n+2*gain)
                                needs=[z-l for z,l in zip((10,10,10,6),ll)]
                                if any(z not in (0,2) for z in needs):continue
                                on={i for i,z in enumerate(needs) if z}
                                if kind=='marked':
                                    marks=[edge(R,x)] if on=={0,2} else []
                                elif on:
                                    marks=[e for e in ee0-{eab} if not (set(e)&high) and
                                           {i for i,f in enumerate(Es) if e in f}==on]
                                else:
                                    opts=[{v for v in faces[i]-set.union(*(f for j,f in enumerate(faces) if j!=i))-{R,S,A,B}
                                           if len(nn[v])==2} for i in range(3)]
                                    marks=[edge(v,w) for i,j in ((0,1),(0,2),(1,2))
                                           for v,w in product(opts[i],opts[j])
                                           if col[v]!=col[w] and edge(v,w) not in ee]
                                for mark in marks:
                                    stat['marked candidates']+=1
                                    if not all(pat(z,nn,high,neg,faces,mark) for z in nn):continue
                                    stat['perimeter survives']+=1
                                    # At R the opposite spokes are RS and H's last edge;
                                    # at S they are SR and its fourth spoke.
                                    groups={R:{S,ls[2][-1]},S:{R,u}}
                                    if dyadic(physical(ee|{mark},{eab},neg,mark,groups)):continue
                                    raise AssertionError((gg,(A,B),u,neg,mark))
                                    if len(examples)<12:examples.append((gg,(A,B),u,neg,mark))
    print(dict(stat));assert stat["base geometric"]==408
    assert stat["marked candidates"]==5 and not stat["perimeter survives"]
if __name__=='__main__':main()
