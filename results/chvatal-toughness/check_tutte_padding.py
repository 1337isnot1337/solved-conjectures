from functools import lru_cache
from itertools import combinations, product
from random import Random
from check_port_substitution import graph, comps

def residual_certificate(J,b):
    full=(1<<len(J))-1
    for D in range(full+1):
        owed=0
        for C in comps(J,full^D):
            s=sum(x for i,x in enumerate(b) if C>>i&1)
            owed+=s if C.bit_count()==1 else s%2
        if sum(x for i,x in enumerate(b) if D>>i&1)<owed:
            return False
    return True

def physical_matching(J,b):
    v=[i for i,m in enumerate(b) for _ in range(m)]
    A=graph(len(v),[(i,j) for i,j in combinations(range(len(v)),2) if J[v[i]]>>v[j]&1])

    @lru_cache(None)
    def solve(mask):
        if not mask:return True
        x=mask&-mask
        mask^=x
        ns=A[x.bit_length()-1]&mask
        while ns:
            y=ns&-ns;ns^=y
            if solve(mask^y):return True
        return False
    return (not len(v)%2) and solve((1<<len(v))-1)

def main():
    ans={True:0,False:0}
    def one(J,b):
        v=residual_certificate(J,b)
        assert v==physical_matching(J,b),(J,b)
        ans[v]+=1
    for n in range(1,5):
        E=list(combinations(range(n),2))
        for m in range(1<<len(E)):
            J=graph(n,[e for j,e in enumerate(E) if m>>j&1])
            for b in product(range(1,4),repeat=n):one(J,b)
    rng=Random(816203)
    for _ in range(300):
        n=rng.choice((5,6,7))
        J=graph(n,[e for e in combinations(range(n),2) if rng.random()<.5])
        one(J,tuple(rng.randint(1,3) for _ in range(n)))
    for k in (2,3,4):
        n=max(6,2*((2*k-1+2*k-4)//(2*k-3))+2)
        J=graph(n,[e for e in combinations(range(n),2) if e!=(0,n-1)])
        # Caterpillar with one branch and three leaves in the input graph.
        T=graph(n,[(i,i+1) for i in range(n-2)]+[(2,n-1)])
        b=tuple(2*k-x.bit_count() for x in T)
        assert residual_certificate(J,b) and physical_matching(J,b)
    print("Full-fibre Tutte versus physical matching:",sum(ans.values()),ans)

if __name__=="__main__":main()
