#!/usr/bin/env python3
"""Audit core path predicates and the combinatorial two-channel argument."""
from itertools import combinations, permutations, product
from collections import Counter

CELLS=list(product(range(3),repeat=2))


def rook(a,b):
    return a[0]==b[0] or a[1]==b[1]


def core():
    G={}
    def join(x,y):
        G.setdefault(x,set()).add(y)
        G.setdefault(y,set()).add(x)
    for i,j in CELLS:
        arm=[("L",i),("r",i,j),("l",i,j),("R",j)]
        for a,b in zip(arm,arm[1:]):
            join(a,b)
    return G


def lengths(G,u,v):
    out=set()
    def dfs(w,path):
        if w==v:
            out.add(len(path)-1)
        else:
            for z in G[w]-path:
                dfs(z,path|{z})
    dfs(u,{u})
    return out


def core_predicates():
    G=core()
    dyads={4,8,16,32}
    count=0
    for a,b in product(CELLS,repeat=2):
        S=lengths(G,("l",*a),("r",*b))
        assert all(any(h+d in dyads for h in S) for d in (3,5,7))
        assert (1 in S) if a==b else any(h+1 in dyads for h in S)
        if not rook(a,b):
            assert 7 in S
        count+=1
    for color in ("l","r"):
        for a,b in combinations(CELLS,2):
            S=lengths(G,(color,*a),(color,*b))
            assert 18 in S
            assert all(any(h+d in dyads for h in S) for d in (2,4))
            if not rook(a,b):
                assert 6 in S
            if color=="l":
                if a[0]!=b[0]:
                    assert any(h+6 in dyads for h in S)
                else:
                    assert 8 in S
            else:
                if a[1]!=b[1]:
                    assert any(h+6 in dyads for h in S)
                else:
                    assert 8 in S
            count+=1
    return count


def channel_capacity():
    types=[{a} for a in CELLS]+[{a,b} for a,b in combinations(CELLS,2) if a[1]==b[1]]
    templates=[((0,),()),((0,1),()),((0,),(0,)),((0,),(1,)),
               ((0,1),(0,)),((0,1),(2,)),((0,1),(0,1)),((0,1),(0,2)),
               ((0,1),(2,3))]
    stats=Counter()
    for X,Y in templates:
        for values in product(types,repeat=1+max(X+Y)):
            # Short arcs in the same input channel cannot reach an incompatible
            # pair of terminals via two different recipient channels.
            if any(not rook(a,b) for Z in (X,Y) for i,j in combinations(Z,2)
                   for a in values[i] for b in values[j]):
                continue
            # Different input channels reaching distinct recipient channels
            # would give a length-fourteen path for distinct terminal roots.
            if any(a!=b for i in X for j in Y if i!=j for a in values[i] for b in values[j]):
                continue
            reached=set.union(*values)
            assert len(reached)<=3
            if len(reached)==3:
                assert not Y
                assert len({a[1] for a in reached})==1
                assert any(len(S)==2 for S in values)
            stats[len(reached)]+=1
    return dict(sorted(stats.items()))


def hub_placements():
    L=[set((i,j) for j,i in enumerate(ts) if i<3) for ts in product(range(4),repeat=3)]
    R=[set((i,j) for i,j in enumerate(ts) if j<3) for ts in product(range(4),repeat=3)]
    possible=0
    alignments=0
    for A,B in product(L,R):
        if any(a!=b and rook(a,b) for a in A for b in B):
            continue
        possible+=1
        if len(A)==len(B)==3:
            assert A==B and len({a[0] for a in A})==3 and len({a[1] for a in A})==3
            alignments+=1
    assert alignments==6
    return possible,alignments


def closure_orbits():
    G=core()
    cells=list(range(9))
    def r(i): return i//3
    def c(i): return i%3
    def transpose(i): return 3*c(i)+r(i)
    rel=[(i,j) for i,j in product(cells,repeat=2) if r(i)==r(j) or c(i)==c(j)]
    perms=list(permutations(range(3)))
    samples=Counter()
    for (i,j),(k,l) in combinations(rel,2):
        if i==k or j==l or (i==j and k==l):
            continue
        ix=(i,j,k,l)
        if len({r(q) for q in ix})==1 or len({c(q) for q in ix})==1:
            continue
        key=lambda x,y: "".join(str(a) for b in sorted((x,y)) for a in b)
        reps=[]
        for X,Y in product(perms,repeat=2):
            a,b,d,e=[3*X[r(q)]+Y[c(q)] for q in ix]
            reps.extend((key((a,b),(d,e)),key((transpose(b),transpose(a)),(transpose(e),transpose(d)))))
        samples[min(reps)]+=1
    WITNESSES = {"0014":[72,[[["l",0,0],["R",0],["l",2,0],["r",2,0],["L",2],["r",2,2],["l",2,2],["R",2],["l",1,2],["r",1,2],["L",1],["r",1,1]],[["l",0,1],["r",0,1],["L",0],["r",0,0]]]],"0034":[72,[[["l",0,0],["R",0],["l",1,0]],[["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",2,2],["r",2,2],["L",2],["r",2,1],["l",2,1],["R",1],["l",1,1],["r",1,1]]]],"0045":[72,[[["l",0,0],["R",0],["l",2,0],["r",2,0],["L",2],["r",2,1],["l",2,1],["R",1],["l",1,1]],[["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",1,2],["r",1,2]]]],"0114":[36,[[["l",0,0],["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",2,2],["r",2,2],["L",2],["r",2,1],["l",2,1],["R",1],["l",1,1],["r",1,1]],[["l",0,1],["r",0,1]]]],"0125":[72,[[["l",0,0],["R",0],["l",2,0],["r",2,0],["L",2],["r",2,2],["l",2,2],["R",2],["l",0,2]],[["r",0,1],["l",0,1],["R",1],["l",1,1],["r",1,1],["L",1],["r",1,2]]]],"0130":[36,[[["l",0,0],["R",0],["l",1,0]],[["r",0,1],["l",0,1],["R",1],["l",1,1],["r",1,1],["L",1],["r",1,2],["l",1,2],["R",2],["l",0,2],["r",0,2],["L",0],["r",0,0]]]],"0134":[36,[[["l",0,0],["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",1,2],["r",1,2],["L",1],["r",1,0],["l",1,0]],[["r",0,1],["l",0,1],["R",1],["l",1,1],["r",1,1]]]],"0135":[36,[[["l",0,0],["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",1,2],["r",1,2]],[["l",1,0],["r",1,0],["L",1],["r",1,1],["l",1,1],["R",1],["l",0,1],["r",0,1]]]],"0136":[72,[[["l",0,0],["R",0],["l",1,0]],[["r",0,1],["l",0,1],["R",1],["l",1,1],["r",1,1],["L",1],["r",1,2],["l",1,2],["R",2],["l",2,2],["r",2,2],["L",2],["r",2,0]]]],"0143":[36,[[["l",0,0],["R",0],["l",1,0],["r",1,0]],[["l",1,1],["R",1],["l",2,1],["r",2,1],["L",2],["r",2,2],["l",2,2],["R",2],["l",0,2],["r",0,2],["L",0],["r",0,1]]]],"0145":[72,[[["l",0,0],["R",0],["l",2,0],["r",2,0],["L",2],["r",2,1],["l",2,1],["R",1],["l",1,1]],[["r",0,1],["L",0],["r",0,2],["l",0,2],["R",2],["l",1,2],["r",1,2]]]],"0154":[36,[[["l",0,0],["R",0],["l",1,0],["r",1,0],["L",1],["r",1,1]],[["l",1,2],["R",2],["l",2,2],["r",2,2],["L",2],["r",2,1],["l",2,1],["R",1],["l",0,1],["r",0,1]]]],"0158":[36,[[["l",0,0],["r",0,0],["L",0],["r",0,2],["l",0,2],["R",2],["l",2,2],["r",2,2]],[["l",1,2],["r",1,2],["L",1],["r",1,1],["l",1,1],["R",1],["l",0,1],["r",0,1]]]]}
    assert dict(samples)=={k:v[0] for k,v in WITNESSES.items()}
    for k,(_,W) in WITNESSES.items():
        P,Q=[list(map(tuple,w)) for w in W]
        assert len(P)+len(Q)==16 and len(set(P+Q))==16
        for path in (P,Q):
            assert all(y in G[x] for x,y in zip(path,path[1:]))
        i,j,k,l=map(int,k)
        T=[("l",r(i),c(i)),("r",r(j),c(j)),("l",r(k),c(k)),("r",r(l),c(l))]
        assert {P[0],P[-1],Q[0],Q[-1]}==set(T)
        assert {P[0],P[-1]} not in (set(T[:2]),set(T[2:]))
    return sum(samples.values()),len(samples)


def main():
    print(f"Core pair predicates: {core_predicates()}")
    print(f"Admissible two-channel patterns, by output count: {channel_capacity()}")
    print(f"Two-ear closures: {closure_orbits()}")
    possible,align=hub_placements()
    print(f"Compatible hub placements: {possible}; all {align} saturated alignments are permutation transversals.")


if __name__=="__main__":
    main()
