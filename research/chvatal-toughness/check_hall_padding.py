from functools import lru_cache
from itertools import combinations, product
from random import Random

def matrix(n, edges):
    rows=[0]*n
    for u,v in edges:
        rows[u]|=1<<v
        rows[v]|=1<<u
    return rows

def hall(A,b):
    n=len(A)
    for mask in range(1<<n):
        near=0
        for i in range(n):
            if mask>>i&1: near|=A[i]
        if mask&near:continue
        if sum(b[i] for i in range(n) if mask>>i&1)>sum(b[i] for i in range(n) if near>>i&1):
            return False
    return True

def residual(A,b):
    n=len(A)

    @lru_cache(None)
    def solve(deg):
        u=next((i for i,d in enumerate(deg) if d),n)
        if u==n:return True
        z=list(deg)
        z[u]-=1
        for v in range(n):
            if deg[v] and A[u]>>v&1:
                z[v]-=1
                if solve(tuple(z)):return True
                z[v]+=1
        return False
    return solve(tuple(2*x for x in b))

def main():
    cases={}
    def check(n,es,b):
        A=matrix(n,es)
        yes=hall(A,b)
        assert yes==residual(A,b),(n,es,b,yes)
        cases[yes]=cases.get(yes,0)+1

    for n in range(1,5):
        E=list(combinations(range(n),2))
        for v in range(1<<len(E)):
            es=[e for i,e in enumerate(E) if v>>i&1]
            for b in product(range(3),repeat=n):
                check(n,es,b)
    rng=Random(20261214)
    for _ in range(500):
        n=rng.randrange(5,8)
        es=[(u,v) for u,v in combinations(range(n),2) if rng.random()<.45]
        check(n,es,tuple(rng.randrange(4) for _ in range(n)))
    assert all(cases.values()) and len(cases)==2
    print('Exact Hall/direct residual degree comparisons:',sum(cases.values()),cases)

if __name__=='__main__':main()
