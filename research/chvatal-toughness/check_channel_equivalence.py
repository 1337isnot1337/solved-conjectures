"""Independent exact checks of the channel equivalences and Petersen endpoint."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from random import Random

def match(A,B,E):
    R={}
    def aug(a,V):
        for b in B:
            if (a,b) not in E or b in V:continue
            V.add(b)
            if b not in R or aug(R[b],V):
                R[b]=a
                return True
        return False
    for a in A:aug(a,set())
    return [(a,b) for b,a in R.items()]

def cc(n,E,remove=0):
    p=list(range(n))
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    for a,b in E:
        if not(remove>>a&1 or remove>>b&1):p[root(a)]=root(b)
    return len({root(i) for i in range(n) if not(remove>>i&1)})

def tough(n,E):
    best=None
    for rem in range(1<<n):
        c=cc(n,E,rem)
        if c>=2:
            q=Fraction(rem.bit_count(),c)
            if best is None or q<best:best=q
    return best

def edge_conn(n,E):
    return min(sum((D>>u^D>>v)&1 for u,v in E) for D in range(1,(1<<n)-1))

def ham(n,E):
    A=[0]*n
    for i,j in E:A[i]|=1<<j;A[j]|=1<<i
    @lru_cache(None)
    def rec(v,S):
        if S==(1<<n)-1:return bool(A[v]&1)
        b=A[v]&~S
        while b:
            z=b&-b;b^=z
            if rec(z.bit_length()-1,S|z):return True
        return False
    return rec(0,1)

def super_euler(n,E):
    for D in range(1<<len(E)):
        F=[e for i,e in enumerate(E) if D>>i&1]
        odd=0
        for i,j in F:odd^=(1<<i)|(1<<j)
        if not odd and cc(n,F)==1:return True
    return False

def main():
    rng=Random(990771)
    checked=happy=0
    for _ in range(300):
        d=rng.randint(2,4)
        R=[];n=0
        for i in range(d):
            m=rng.randint(2,4)
            R.append(list(range(n,n+m)));n+=m
        E=[e for C in R for e in combinations(C,2)]
        ports={(i,j):[] for i in range(d) for j in range(d) if i!=j}
        for i in range(d):
            for v in R[i][1:]:
                j=rng.choice([x for x in range(d) if x!=i])
                ports[i,j].append(v)
        Q=[]
        for i,j in combinations(range(d),2):
            A,B=ports[i,j],ports[j,i]
            F={(a,b) for a in A for b in B if rng.random()<.75}
            E+=list(F);Q +=[(i,j)]*len(match(A,B,F))
        if cc(d,Q)!=1 or n>12:continue
        assert tough(n,E)==Fraction(edge_conn(d,Q),2),(R,E,Q)
        h=ham(n,E)
        assert h==super_euler(d,Q),(R,E,Q)
        checked+=1;happy+=h
    # Outer pentagon, inner pentagram, spokes.
    E=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    assert edge_conn(10,E)==3 and not ham(10,E)
    print(f"Checked {checked} literal private-channel toughness/Hamiltonicity pairs ({happy} Hamiltonian) and the Petersen quotient.")

if __name__=="__main__":
    main()
