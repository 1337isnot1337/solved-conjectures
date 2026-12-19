#!/usr/bin/env python3
"""Audit the topology and both overlap windows used in the two-ear test."""
from collections import deque
from itertools import combinations, permutations
from verify_two_ear_core_surgery import encode, surgery_sets

MARKS = [(7,2),(6,5),(1,2),(7,1)]  # a,b,c,d


def graph(E,n):
    G=[[] for _ in range(n)]
    for i,(a,b,w) in enumerate(E):
        G[a].append((b,w,i))
        G[b].append((a,w,i))
    return G


def paths(G,a,b):
    def rec(path,d):
        if path[-1]==b:
            yield path,d
        else:
            for v,w,_ in G[path[-1]]:
                if v not in path:
                    yield from rec((*path,v),d+w)
    return list(rec((a,),0))


def cycles(G):
    S=set()
    for a in range(len(G)):
        def rec(path,d,last):
            for v,w,i in G[path[-1]]:
                if i==last:
                    continue
                if v==a:
                    S.add(d+w)
                elif v>a and v not in path:
                    rec((*path,v),d+w,i)
        rec((a,),0,-1)
    return S


def ed(E):
    return [e[:3] for e in E]


def core_family():
    W=[1,7,31,37,3,3,7,3,3]
    C,E,F=encode(W,MARKS,[7,7])
    fixed=[e for e in ed(E) if {e[0],e[1]} not in ({0,5},{1,3})]
    G=graph(fixed,10)
    assert cycles(G)=={12,18,24}
    assert {d for _,d in paths(G,6,7)}=={7,11,15,21}
    assert {d for _,d in paths(G,8,9)}=={7,11,15,21}
    assert {6,12}<={d for _,d in paths(G,6,8)}
    assert {6,12}<={d for _,d in paths(G,7,9)}
    assert any(d+e==20 and not set(P)&set(Q)
               for P,d in paths(G,6,9) for Q,e in paths(G,8,7))
    choices=[]
    for X in range(17,81,2):
        for Y in range(17,81,2):
            W[2:4]=X,Y
            checks=True
            for j in range(2):
                C,E,F=encode(W,MARKS[2*j:2*j+2],[7])
                S=cycles(graph(ed(E+F),8))
                if any(d>=4 and d&(d-1)==0 for d in S):
                    checks=False
                    break
                R=surgery_sets(C,E,F)
                assert len(R)==1
                r=next(iter(R))
                assert len(r)==1 and E[r[0]][2]==5
            if checks:
                choices.append((X,Y))
                if len(choices)>=12:
                    break
        if len(choices)>=12:
            break
    assert len(choices)==12
    return choices


def distance(G,a,b):
    todo=deque([(a,0)])
    seen={a}
    while todo:
        u,d=todo.popleft()
        if u==b:
            return d
        for v in G.get(u,()):
            if v not in seen:
                todo.append((v,d+1))
                seen.add(v)
    return None


def erase(P):
    ans=[]
    for u in P:
        if u in ans:
            ans=ans[:ans.index(u)+1]
        else:
            ans.append(u)
    return ans


def test_pair(A,B):
    m,n=len(A),len(B)
    common=set(A)&set(B)
    if not common:
        return (0,0,0)
    R={v:i+1 for i,v in enumerate(A)}
    S={v:i+1 for i,v in enumerate(B)}
    dG={}
    uG={}
    def arc(a,b):
        dG.setdefault(a,set()).add(b)
        uG.setdefault(a,set()).add(b)
        uG.setdefault(b,set()).add(a)
    def ends(v): return (v,0),(v,1)
    def full(P,a,b):
        seq=[a]+[u for v in P for u in ends(v)]+[b]
        for u,v in zip(seq,seq[1:]):
            arc(u,v)
        return seq
    AP=full(A,"a","b")
    BP=full(B,"c","d")
    L1,L2=distance(dG,"a","d"),distance(dG,"c","b")
    U,V=distance(uG,"a","c")//2,distance(uG,"b","d")//2
    for x in common:
        a,b=R[x],S[x]
        assert (L1-1)//2-n<=a-b<=m-(L2-1)//2
        assert U+1<=a+b<=m+n-V+1
        raw1=AP[:2*a+1]+BP[2*b+1:]
        raw2=BP[:2*b+1]+AP[2*a+1:]
        assert len(raw1)-1==2*(n+a-b)+1
        assert len(raw2)-1==2*(m+b-a)+1
        assert len(erase(raw1))-1>=L1 and len(erase(raw2))-1>=L2
    inverse=[(R[y]-R[x]+S[x]-S[y],x,y) for x,y in permutations(common,2)
             if R[x]<R[y] and S[x]>S[y]]
    if inverse:
        g,x,y=min(inverse)
        P=A[R[x]-1:R[y]]
        Q=B[S[y]-1:S[x]]
        assert set(P)&set(Q)=={x,y}
        Z=[(x,1)]+[u for v in P[1:-1] for u in ends(v)]+list(ends(y))
        Z += [u for v in Q[1:-1] for u in ends(v)]+[(x,0)]
        assert len(set(Z))==len(Z)==2*g
        assert all(v in dG[u] for u,v in zip(Z,Z[1:]+Z[:1]))
        assert 2*g<=2*(m+n)+2-L1-L2
    else:
        for x in common:
            a,b=R[x],S[x]
            raw1=AP[:2*a+1]+BP[2*b+1:]
            raw2=BP[:2*b+1]+AP[2*a+1:]
            assert len(raw1)==len(set(raw1)) and len(raw2)==len(set(raw2))
    if len(common)==1:
        x=next(iter(common))
        a,b=R[x],S[x]
        P=AP[:2*a]+BP[:2*b]  # prefixes up to the common right vertex
        Q=AP[2*a:]+BP[2*b:]  # suffixes from its matching left vertex
        assert set(P).isdisjoint(Q)
    return (1,bool(inverse),len(common)==1)


def route_patterns():
    T=[0,0,0]
    for m,n in product_lengths():
        A=tuple(range(m))
        for k in range(min(m,n)+1):
            for shared in permutations(range(m),k):
                for spots in combinations(range(n),k):
                    B=list(range(m,m+n))
                    for slot,val in zip(spots,shared):
                        B[slot]=val
                    for i,v in enumerate(test_pair(A,tuple(B))):
                        T[i]+=v
    return T


def product_lengths():
    return ((m,n) for m in range(1,6) for n in range(1,6))


if __name__=="__main__":
    pairs=core_family()
    print(f"Core path witnesses and exact one-ear tests passed in {len(pairs)} cases: {pairs[:4]}")
    print("Meeting, reversed-order, and one-block route patterns:",route_patterns())
