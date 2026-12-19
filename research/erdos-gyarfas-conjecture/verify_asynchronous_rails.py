#!/usr/bin/env python3
"""Physical witnesses and independent edge-color extraction for asynchronous rails."""
from collections import defaultdict
from random import Random


def check(path, rungs, n):
    assert len(path) == n and len(set(path)) == n
    for u,v in zip(path,path[1:]+path[:1]):
        assert (u[0]==v[0] and abs(u[1]-v[1])==1) or frozenset((u,v)) in rungs


def advance(path, position):
    x,p=path[-1]
    assert position>p
    path.extend((x,q) for q in range(p+1,position+1))


def cross_test():
    f=lambda p:p+2 if p%4==0 else p-2 if p%4==2 else p
    def rung(p): return frozenset(((0,p),(1,f(p))))
    rungs={rung(p) for p in range(800)}
    count=0
    for desired in range(100,1400,2):
        end=next(p for p in range(20,800) if p+f(p)>desired)
        moves=(end+f(end)-desired)//2
        assert 0<=moves<=2
        paths=[[(0,0)],[(1,2)]]
        for k in range(moves):
            a=4+4*k
            hp=next(P for P in paths if P[-1][0]==0)
            lp=next(P for P in paths if P[-1][0]==1)
            advance(hp,a)
            advance(lp,f(a+2))
            hp.append((1,f(a)))
            lp.append((0,a+2))
        for P in paths:
            advance(P,end if P[-1][0]==0 else f(end))
        check(paths[0]+paths[1][::-1],rungs,desired)
        count+=1
    return count


def three_test():
    def slot(p): return (2,p+2) if p%2 else (1,p+4)
    rungs={frozenset(((0,p),slot(p))) for p in range(800)}
    count=0
    for desired in range(100,1400,2):
        length=lambda p: p+slot(p)[1]+(2 if p%2 else -2)
        end=next(p for p in range(20,800) if length(p)>desired)-1
        k=(desired-length(end))//2
        assert 0<=k<=3
        paths=[[(0,0)],[(1,4)]]
        if end%2:
            advance(paths[0],1); paths[0].append(slot(1))
            advance(paths[1],slot(2)[1]); paths[1].append((0,2))
        P=next(P for P in paths if P[-1][0]==0)
        for j in range(k):
            p=6+4*j+(int(not end%2))
            advance(P,p); P.append(slot(p))
            advance(P,slot(p+2)[1]); P.append((0,p+2))
        for P in paths:
            advance(P, end if P[-1][0]==0 else slot(end)[1])
        check(paths[0]+paths[1][::-1],rungs,desired)
        count+=1
    return count


def extraction():
    g=Random(642150)
    checked=0
    for w in range(2,9):
        for _ in range(25):
            n=4*w+40
            letters=[0]
            for i in range(1,n):
                letters.append((letters[-1]+g.randrange(1,w))%w)
            e={(i,i+1) for i in range(n-1)}
            last={}
            for i,x in enumerate(letters):
                if x in last:
                    e.add((last[x],i))
                last[x]=i
            inc=defaultdict(set)
            for x,y in e:
                inc[0,x].add((x,y)); inc[1,y].add((x,y))
            delta=sum(2-len(inc[1,i]) for i in range(n))
            assert all(len(q)<=2 for q in inc.values())
            colors={}
            for root in sorted(e):
                if root in colors:
                    continue
                colors[root]=0
                q=[root]
                for x,y in q:
                    for f in inc[0,x] | inc[1,y]:
                        if f==(x,y):
                            continue
                        c=1-colors[x,y]
                        if f in colors:
                            assert colors[f]==c
                        else:
                            colors[f]=c
                            q.append(f)
            starts_count=0
            for c in (0,1):
                arcs=[(x,y) for (x,y),val in colors.items() if val==c]
                out=dict(arcs)
                assert len(arcs)==len(out)==len({y for _,y in arcs})
                starts=set(range(n))-{y for _,y in arcs}
                starts_count+=len(starts)
                seen=set()
                for root in starts:
                    while root is not None:
                        assert root not in seen
                        seen.add(root)
                        root=out.get(root)
                assert len(seen)==n
            assert starts_count==delta
            checked+=1
    return checked


if __name__ == "__main__":
    print(f"{extraction()} independent contact-word rail extractions; "
          f"{three_test()} asynchronous +2 witnesses and "
          f"{cross_test()} two-rail crossing witnesses")
