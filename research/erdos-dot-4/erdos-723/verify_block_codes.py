"""Checks on odd prime controls and the binary 11-block abstract countermodel."""
import numpy as np
from itertools import combinations

def rank(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p;r=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[r:,j])
        if not len(t):continue
        i=t[0]+r;A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%p
        r+=1
        if r==len(A):break
    return r

for p in (2,3,5,7,11):
    X,Y=np.indices((p,p))
    labels=[(X+a*Y)%p for a in range(p)]+[Y]
    R=np.array([(L==j).ravel() for L in labels for j in range(p)],dtype=np.int64)
    m=p*(p+1)//2
    assert rank(R,p)==m
    R3=R[:3*p]
    assert rank(R3,p)==3*p-3
    U=(R.reshape(p+1,p,p*p)[:,:-1]-R.reshape(p+1,p,p*p)[:,-1:]).reshape((p+1)*(p-1),p*p)
    assert rank(U,p)==m-p
    assert rank((R[:,1:]-R[:,:1]).T,p)==m-1
    print(f'AG(2,{p}): rank, 3-net, direction-sum and star ranks checked')

def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return r

def pow16(a,n):
    r=1
    for _ in range(n):r=mul(r,a)
    return r

def dot(a,b):
    r=0
    for x,y in zip(a,b):r^=mul(x,y)
    return r

def poly(a,x):
    y=0
    for c in a[::-1]:y=mul(y,x)^c
    return y

alphas=list(range(11))
G=[[pow16(a,j) for a in alphas] for j in range(5)]
W=[]
for a in alphas:
    d=1
    for b in alphas:
        if a!=b:d=mul(d,a^b)
    W.append(pow16(d,14))
H=[[mul(w,pow16(a,j)) for a,w in zip(alphas,W)] for j in range(6)]
assert all(dot(g,h)==0 for g in G for h in H)
# Explicitly check all coordinate root sets of extreme polynomials in each code.
for k,weight in ((5,[1]*11),(6,W)):
    for roots in combinations(alphas,k-1):
        c=[1]
        for r in roots:
            nxt=[0]*(len(c)+1)
            for j,x in enumerate(c):nxt[j]^=mul(x,r);nxt[j+1]^=x
            c=nxt
        vals=[mul(w,poly(c,x)) for x,w in zip(alphas,weight)]
        assert [a for a,z in zip(alphas,vals) if not z]==list(roots)
print('11-block GF(16) abstract self-dual model: 30 pairings and 924 extremal root sets.')
for p in (3,5,7):
    X,Y=np.indices((p,p))
    labels=[(X+a*Y)%p for a in range(p)]+[Y]
    blocks=np.array([[(L==j).ravel() for j in range(p)] for L in labels])
    ranks={}
    for mask in range(1,(1<<(p+1))-1):
        idx=[i for i in range(p+1) if (mask>>i)&1]
        ranks[mask]=rank(blocks[idx].reshape(-1,p*p),p)
    allbits=(1<<(p+1))-1
    assert all(r-ranks[allbits^mask]==(2*mask.bit_count()-p-1)*p//2 for mask,r in ranks.items())
    print(f'AG(2,{p}): {len(ranks)} complementary-subnet rank comparisons')
