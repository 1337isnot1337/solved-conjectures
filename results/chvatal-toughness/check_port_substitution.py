from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random

def graph(n, edges):
    adj=[0]*n
    for u,v in edges:
        adj[u]|=1<<v;adj[v]|=1<<u
    return tuple(adj)

def comps(A,M):
    ans=[]
    while M:
        s=M&-M; M^=s; C=s
        while s:
            x=s&-s;s^=x
            z=A[x.bit_length()-1]&M
            M^=z;s|=z;C|=z
        ans.append(C)
    return ans

def tough(A,t):
    full=(1<<len(A))-1
    for S in range(full+1):
        k=len(comps(A,full^S))
        if k>=2 and F(S.bit_count())<t*k:
            return False
    return True

def rooted(A,i):
    old=[j for j in range(len(A)) if j!=i]
    B=graph(len(old),[(u,v) for u,v in combinations(range(len(old)),2)
                     if A[old[u]]>>old[v]&1])
    P=sum(1<<j for j,u in enumerate(old) if A[i]>>u&1)
    return B,P

def expand(J,items):
    E=[]; first=[]; k=0
    for B,P in items:
        first.append(k)
        E.extend((k+i,k+j) for i,j in combinations(range(len(B)),2) if B[i]>>j&1)
        k+=len(B)
    for i,j in combinations(range(len(J)),2):
        if J[i]>>j&1:
            B,P=items[i]; C,Q=items[j]
            E.extend((first[i]+u,first[j]+v)
                     for u,v in product(range(len(B)),range(len(C)))
                     if P>>u&1 and Q>>v&1)
    return graph(k,E)

def weighted(J,items,t):
    sig=[]
    for A,P in items:
        full=(1<<len(A))-1
        sig.append(min(S.bit_count()-t*len(comps(A,full^S))
                       for S in range(full+1) if S&P==P))
    for D in range(1<<len(J)):
        c=len(comps(J,((1<<len(J))-1)^D))
        if c>=2 and sum(s for i,s in enumerate(sig) if D>>i&1)<t*c:
            return False
    return True

def connected_graphs(n):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        A=graph(n,[e for i,e in enumerate(pairs) if mask>>i&1])
        if len(comps(A,(1<<n)-1))==1: yield A

def spectra(A,P):
    # Enumerate all simple paths whose endpoints are terminal, then disjointly cover.
    paths=set()
    def extend(v,M):
        if P>>v&1: paths.add(M)
        for w in range(len(A)):
            if A[v]>>w&1 and not (M>>w&1): extend(w,M|1<<w)
    for p in range(len(A)):
        if P>>p&1: extend(p,1<<p)
    @lru_cache(None)
    def f(M):
        if not M:return frozenset({0})
        a=M&-M
        return frozenset(k+1 for C in paths if C&a and M&C==C for k in f(M^C))
    return f((1<<len(A))-1)

def main():
    js=[j for n in (2,3,4) for j in connected_graphs(n)]
    rng=Random(752)
    accepted=rejected=0
    for t in (F(1),F(3,2),F(2)):
        pool=sorted({rooted(G,i) for n in (3,4,5) for G in connected_graphs(n)
                     if tough(G,t) for i in range(n)})
        fallback=[h for h in pool if len(h[0])<=3]
        assert fallback
        for J in js:
            # Deterministic heterogeneous cases; keep exhaustive physical cuts small.
            records=[tuple(rng.choice(fallback) for _ in J) for _ in range(4)]
            records += [tuple(rng.choice(pool) for _ in J)]
            for items in records:
                pred=weighted(J,items,t)
                assert pred==tough(expand(J,items),t),(J,items,t)
                accepted+=int(pred);rejected+=int(not pred)
    # Complete root graphs remain t-tough even when their size is below t+1.
    K3=graph(3,list(combinations(range(3),2)))
    K4=graph(4,list(combinations(range(4),2)))
    for J in js:
        items=tuple(rooted(K3 if i%2 else K4,0) for i in range(len(J)))
        for t in (F(3),F(7,2),F(9)):
            assert weighted(J,items,t)==tough(expand(J,items),t)
    from math import gcd
    for mask in range(1,64):
        R={i+1 for i in range(6) if mask>>i&1}
        m=min(R); d=0
        for r in R: d=gcd(d,r-m)
        sums=[{0}]
        for k in range(20): sums.append({p+r for p in sums[-1] for r in R})
        for h in (1,2,3):
            forbidden=(not d) or ((h*m)%d!=0)
            if forbidden: assert all(not sums[a]&sums[a+h] for a in range(1,17))
    print('Additional checks: small complete blocks at high t and modularly forbidden shore balances')
    assert accepted and rejected
    print(f'Physical cut comparisons: {accepted+rejected}; accepted {accepted}, rejected {rejected}')
    P=graph(10,[(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)] +
                [(i+5,((i+2)%5)+5) for i in range(5)])
    A,T=rooted(P,0)
    ss=spectra(A,T)
    assert 1 not in ss and ss
    G=expand(graph(2,[(0,1)]),[(A,T),(A,T)])
    assert tough(P,F(4,3)) and tough(G,F(4,3))
    print('Petersen terminal path counts:',sorted(ss),'; two-copy lift remains 4/3-tough.')

if __name__=='__main__': main()
