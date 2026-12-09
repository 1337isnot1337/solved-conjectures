"""Verify the two-pivot permutation and its criterion on explicit packings."""
from itertools import combinations
from collections import Counter
from test_full_donor_stars import common_endpoint_paths

def build(m):
    p=common_endpoint_paths(m)
    a={};b={}
    for t,es in enumerate(p):
        for u,v in es:
            if u==0 and v<m-1: b[v]=t
            if v==m-1 and u>0: a[u]=t
    binv={c:v for v,c in b.items()}
    return {v:binv[c] for v,c in a.items()}

def cycles(pi):
    rem=set(pi)
    out=[]
    while rem:
        a=min(rem)
        cyc=[a]; rem.remove(a)
        u=pi[a]
        while u!=a:
            cyc.append(u); rem.remove(u); u=pi[u]
        out.append(cyc)
    return out

def verify(m):
    pi=build(m); U=set(pi)
    assert pi=={w:1+(2*(w-1))%(m-2) for w in U}
    cycs=cycles(pi)
    subset_lengths={0}
    for c in cycs: subset_lengths|={x+len(c) for x in subset_lengths}
    for sz in range(m-1):
        cap=max(len(U-(set(S)|{pi[v] for v in S})) for S in combinations(sorted(U),sz))
        assert cap==len(U)-sz-int(sz not in subset_lengths)
    return sorted(map(len,cycs))

if __name__=='__main__':
    for m in range(5,20,2):
        print(m,verify(m))
