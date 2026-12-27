"""Exact rational spot checks on random examples. They do not replace the proofs.
1. COEFFICIENTS.md, Lemma 2: for M_i = |y_i|^2 - (gamma_i . y)^2 in triangular form and x with n > 0
   positive entries, sum x_i M_i has at least n+1 positive eigenvalues, and likewise for negative entries.
2. SPLITTING.md, Theorem 5: (sum_J t_J |det A_J|)^2 <= det(sum t_i A_i A_i^T).
Usage: python3 check_patterns.py"""
import itertools
import random
from fractions import Fraction as F


def inertia(S):
    S=[r[:] for r in S]; n=len(S); idx=list(range(n)); p=q=0
    while idx:
        k=next((i for i in idx if S[i][i]!=0),None)
        if k is None:
            pr=next(((i,j) for i in idx for j in idx if i<j and S[i][j]!=0),None)
            if pr is None: break
            i,j=pr                      # hyperbolic: add row/col j to i
            for t in range(n): S[i][t]+=S[j][t]
            for t in range(n): S[t][i]+=S[t][j]
            k=i
        d=S[k][k]; p+=d>0; q+=d<0; idx.remove(k)
        for a in idx:
            f=S[a][k]/d
            if f:
                for b in idx: S[a][b]-=f*S[k][b]
                S[a][k]=F(0)
        for a in idx: S[k][a]=F(0)
    return p,q


def det(M):
    M=[list(map(F,r)) for r in M]; n=len(M); d=F(1)
    for k in range(n):
        p=next((i for i in range(k,n) if M[i][k]!=0),None)
        if p is None: return F(0)
        if p!=k: M[k],M[p]=M[p],M[k]; d=-d
        d*=M[k][k]
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            if f: M[i]=[a-f*b for a,b in zip(M[i],M[k])]
    return d


def check_inertia():
    random.seed(11); tight=0; n=0; worst=9
    for _ in range(6000):
        r=random.randint(1,5); x=[F(random.randint(-4,4),random.randint(1,3)) for _ in range(r)]
        S=[[F(0)]*(2*r) for _ in range(2*r)]
        for i in range(r):
            g=[F(random.choice((0,0,1,-1,2,-3,5))) if k<2*i else F(0) for k in range(2*r)]
            S[2*i][2*i]+=x[i]; S[2*i+1][2*i+1]+=x[i]
            for a in range(2*r):
                for b in range(2*r): S[a][b]-=x[i]*g[a]*g[b]
        p,q=inertia(S); P=sum(v>0 for v in x); Q=sum(v<0 for v in x)
        if P: assert p>=P+1; tight+=(p==P+1 and P>1); n+=1
        if Q: assert q>=Q+1; n+=1
    print('exact inertia cases',n,'violations 0, equality with n>1:',tight)


def check_determinants():
    random.seed(7); n=eq=0
    for _ in range(1500):
        r=random.choice((1,2,2,3)); N=random.randint(r,r+3); A=[[[random.randint(-3,3) for _ in range(2)] for _ in range(2*r)] for _ in range(N)]
        if random.random()<.4 and N>1: A[1]=[[a+random.choice((0,0,1)) for a in q] for q in A[0]]
        t=[F(random.randint(1,6),random.randint(1,4)) for _ in range(N)]; l=F(0)
        for S in itertools.combinations(range(N),r):
            w=F(1)
            for i in S: w*=t[i]
            l+=w*abs(det([sum((A[i][p] for i in S),[]) for p in range(2*r)]))
        R=det([[sum(t[i]*(A[i][p][0]*A[i][q][0]+A[i][p][1]*A[i][q][1]) for i in range(N)) for q in range(2*r)] for p in range(2*r)])
        assert l*l<=R,(r,N); n+=1; eq+=(l*l==R)
    print('exact cases',n,'equalities',eq,'violations 0')


if __name__ == "__main__":
    check_inertia()
    check_determinants()
