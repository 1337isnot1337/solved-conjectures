#!/usr/bin/env python3
"""Verify the complete segment test and two parametric surgery examples."""
from itertools import combinations


def encode(weights, ports, ears):
    C = [0,0,0,1,1,1] + [d % 2 for _,d in ports]
    E = []
    for arm,w in enumerate(weights):
        marks = sorted((d,6+i) for i,(h,d) in enumerate(ports) if arm==h)
        Q = [(0,arm//3), *marks, (w,3+arm%3)]
        for (s,a),(t,b) in zip(Q,Q[1:]):
            assert s<t
            E.append((a,b,t-s,tuple((arm,d) for d in range(s+1,t))))
    return C,E,[(6+2*i,7+2*i,d,()) for i,d in enumerate(ears)]


def suppression(C, edges):
    adj=[[] for _ in C]
    for i,(a,b,w,_) in enumerate(edges):
        adj[a].append((b,w,i))
        adj[b].append((a,w,i))
    if any(len(v) not in (0,2,3) for v in adj):
        return False
    branch={i for i,v in enumerate(adj) if len(v)==3}
    if len(branch)!=6 or sum(C[i] for i in branch)!=3:
        return False
    used=set(branch)
    for a in branch:
        ends=set()
        for b,w,i in adj[a]:
            local={a}
            while len(adj[b])==2 and b not in local:
                local.add(b)
                used.add(b)
                b,d,i=next(t for t in adj[b] if t[2]!=i)
                w+=d
            if b not in branch or not w%2 or C[a]==C[b] or b in ends:
                return False
            ends.add(b)
        assert len(ends)==3
    return used=={i for i,v in enumerate(adj) if v}


def old_matching(E, keep, used_ears):
    kept=set()
    Hnodes=set()
    real=[]
    for i,(a,b,w,inner) in enumerate(E):
        p=(a,*inner,b)
        assert len(p)==w+1
        Hnodes.update(p)
        real.extend(zip(p,p[1:]))
        if i in keep:
            kept.update(p)
    for a,b,_,_ in used_ears:
        kept.update((a,b))
    rem=Hnodes-kept
    adj={a:set() for a in rem}
    for a,b in real:
        if a in rem and b in rem:
            adj[a].add(b)
            adj[b].add(a)

    def exists(S):
        if not S:
            return True
        a=min(S,key=lambda u:len(adj[u]&S))
        return any(exists(S-{a,b}) for b in adj[a]&S)

    return exists(rem)


def parity_supply(C,E,keep,F):
    live={a for i,e in enumerate(E) if i in keep for a in e[:2]}
    live.update(a for e in F for a in e[:2])
    need=set(range(len(C)))-live
    choices=[]
    for i,(a,b,w,_) in enumerate(E):
        if i in keep:
            continue
        if w%2:
            opts=[set(),{a,b}]
        else:
            opts=[{a},{b}]
        choices.append([x for x in opts if x<=need])
    def go(i,used):
        if i==len(choices):
            return used==need
        return any(go(i+1,used|x) for x in choices[i] if not used&x)
    return go(0,set())


def surgery_sets(C,E,F):
    # Independent full subset enumeration with an actual matching test.
    indices=set(range(len(E)))
    exact=set()
    for mask in range(1<<len(E)):
        keep={i for i in indices if mask>>i&1}
        if suppression(C,[e for i,e in enumerate(E) if i in keep]+F):
            real_supply=old_matching(E,keep,F)
            assert real_supply==parity_supply(C,E,keep,F)
            if real_supply:
                exact.add(tuple(sorted(indices-keep)))

    # The two-topology theorem, without using the full matching test.
    k=len(F)
    predicted=[]
    for rem in combinations(range(len(E)),k):
        if any(not E[i][2]%2 for i in rem):
            continue
        if len({v for i in rem for v in E[i][:2]})==2*k:
            predicted.append(rem)
    if k==2:
        for b in range(6):
            rem=tuple(i for i,e in enumerate(E) if b in e[:2])
            if len(rem)==3 and sum(not E[i][2]%2 for i in rem)==1:
                predicted.append(rem)
    predicted={r for r in predicted
               if suppression(C,[e for i,e in enumerate(E) if i not in r]+F)}
    assert predicted==exact
    return exact


def spectra(edges,n):
    adj=[[] for _ in range(n)]
    for i,(a,b,w,_) in enumerate(edges):
        adj[a].append((b,w,i))
        adj[b].append((a,w,i))
    out=set()
    for start in range(n):
        def walk(v,used,weights,old_id):
            for j,w,k in adj[v]:
                if k==old_id:
                    continue
                if j==start:
                    out.add(weights+w)
                elif j>start and j not in used:
                    walk(j,used|{j},weights+w,k)
        walk(start,{start},0,-1)
    return out


def deleted_pairs(E,R):
    return {frozenset(E[i][:2]) for i in R}


def verify(a,b,star):
    if star:
        W=[3,9,3,3,9,3,9,3*(2*a+1),3]
        P=[(6,6),(1,3),(1,6),(4,3)]
        L=[W[7],3]
        singles=[{2,4},{6,4}]
        joint=[{8,4},{9,4},{2,4}]
        excess=6
    else:
        W=[3,9,3*(2*a+1),3*(2*b+1),3,3,9,9,3]
        P=[(7,6),(6,3),(1,6),(7,3)]
        L=[3,3]
        singles=[{2,7},{6,4}]
        joint=[{0,5},{1,3}]
        excess=W[2]+W[3]-6
    for j in range(2):
        C,E,F=encode(W,P[2*j:2*j+2],L[j:j+1])
        solution=surgery_sets(C,E,F)
        assert len(solution)==1
        rem=next(iter(solution))
        assert deleted_pairs(E,rem)=={frozenset(singles[j])}
        assert sum(E[i][2] for i in rem)==L[j]
    C,E,F=encode(W,P,L)
    sol=surgery_sets(C,E,F)
    target=next(r for r in sol if deleted_pairs(E,r)==set(map(frozenset,joint)))
    assert sum(E[i][2] for i in target)-sum(L)==excess
    S=spectra(E+F,len(C))
    assert S and all(s%3==0 and s&(s-1) for s in S)
    return excess


if __name__=="__main__":
    for fam in (False,True):
        print(("matched star" if fam else "two disjoint segments"),
              [verify(a,b,fam) for a,b in [(1,1),(2,5),(9,14)]])
    print("Full subset enumeration, matching parity and the weighted cycle spectra agree.")
