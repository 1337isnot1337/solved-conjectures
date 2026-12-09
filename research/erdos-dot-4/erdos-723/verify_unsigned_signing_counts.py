#!/usr/bin/env python3
from itertools import combinations,product
from math import comb,prod
from collections import Counter
from verify_two_line_modular_words import plane

def main():
    n=4
    I,L=plane(2,n)
    lmask=[sum(1<<p for p in pts) for pts in L]
    options=[]
    for d in range(n+1):
        ans=[]
        for k in (0,2,4):
            for group in combinations(range(d*n,d*n+n),k):
                m=0
                for l in group:m^=lmask[l]
                ans.append((group,m))
        options.append(ans)
    hist=Counter()
    total=full=0
    for choices in product(*options):
        v=0
        groups=[]
        for U,m in choices:
            groups.append(U)
            v^=m
        U=set(l for group in groups for l in group)
        if v or not U:continue
        t=prod(comb(len(g),len(g)//2) for g in groups)
        cand=[p for p,row in enumerate(I) if sum(l in U for l in row)==n]
        if len(cand)==n*n:
            wanted=n*comb(n,n//2) if len(U)==n*n and any(not g for g in groups) else 0
        elif 0<len(cand)<n and len(cand)%2==0:
            lines=set.intersection(*(set(I[p]) for p in cand))
            if len(lines)==1:
                m=next(iter(lines))
                guess={l for p in cand for l in I[p] if l//n!=m//n}
                wanted=comb(len(cand),len(cand)//2) if guess==U else 0
            else:
                wanted=0
        else:
            wanted=0
        actual=0
        for picks in product(*(list(combinations(g,len(g)//2)) for g in groups)):
            pos=set(l for group in picks for l in group)
            if all(sum((2*(l in pos)-1) for l in row if l in U)%n==0 for row in I):
                actual+=1
        assert wanted==actual
        total+=t;full+=actual;hist[actual]+=1
    assert sum(hist.values())==1023 and total==76536
    print(f'Patterns={sum(hist.values())}, signings={total}, full lifts={full}, nonlifts={total-full}')
    print(f'Patterns grouped by full-lift count: {dict(sorted(hist.items()))}')

def collisions(p,n,w):
    if p==n:
        I=[tuple(i*n+(y+i*x)%n for i in range(n))+(n*n+x,)
           for x,y in product(range(n),repeat=2)]
    else:
        I,_=plane(p,n)
    groups=[list(combinations(range(i*n,(i+1)*n),w)) for i in range(n+1)]
    H=Counter()
    for selection in product(*groups):
        S=set(l for g in selection for l in g)
        H[tuple(sum(l in S for l in row)%n for row in I)]+=1
    exact=sum(v*v for v in H.values())
    predicted=comb(n,w)**(n+1)+n*(n+1)*comb(n,w)*sum(
       comb(n,2*k)*comb(2*k,k)*comb(n-2*k,w-k)**n
       for k in range(1,min(w,n-w)+1))
    assert exact==predicted
    if w==1:
        a=n*(n+1)*(n-1)
        assert Counter(H.values())==Counter({n*n:1,n:a,1:n**(n+1)-n*n-a*n})
    print(f'n={n}, w={w}: ordered collisions={exact}; fiber histogram={dict(sorted(Counter(H.values()).items()))}')

if __name__=='__main__':
    main()
    for p,n,w in ((3,3,1),(2,4,1),(2,4,2),(5,5,1)):
        collisions(p,n,w)
