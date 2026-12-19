"""Finite exact homology and physical vertex-cover comparisons."""
from random import Random
from itertools import combinations

def cover(n,E):
    for k in range(n+1):
        for C in combinations(range(n),k):
            if all(u in C or v in C for u,v in E):return k
    raise AssertionError()

def matching(E):
    best=0
    for mask in range(1<<len(E)):
        V=set()
        for j,(u,v) in enumerate(E):
            if not (mask>>j&1):continue
            if u in V or v in V:break
            V.update((u,v))
        else: best=max(best,len(V)//2)
    return best

def rank(cols):
    piv={}
    for a in cols:
        while a:
            i=a.bit_length()-1
            if i in piv:a^=piv[i]
            else:
                piv[i]=a;break
    return len(piv)

def eta(n,conflicts):
    fs=[[] for _ in range(n+1)]
    for mask in range(1<<n):
        if all(mask&c!=c for c in conflicts):fs[mask.bit_count()].append(mask)
    last=0
    for k in range(n+1):
        enc={a:i for i,a in enumerate(fs[k])}
        nxt=rank(sum(1<<enc[a^(1<<i)] for i in range(n) if a>>i&1) for a in fs[k+1]) if k<n else 0
        if len(fs[k])-last-nxt:
            return k
        last=nxt
    return float("inf")

def main():
    r=Random(978156)
    finite=0
    for _ in range(460):
        n=r.randint(2,8)
        E=list(combinations(range(n),2))
        r.shuffle(E)
        E=E[:r.randint(0,min(10,len(E)))]
        C=[(1<<i)|(1<<j) for i,j in combinations(range(len(E)),2)
           if set(E[i])&set(E[j]) and r.random()<.85]
        q=eta(len(E),C)
        finite+=q!=float("inf")
        assert 3*q>=cover(n,E),(E,C,q)
        assert 2*q>=matching(E),(E,C,q)
    print(f"Checked 460 literal mod-two homology/cover/matching comparisons ({finite} finite connectivity).")

if __name__=="__main__":
    main()
