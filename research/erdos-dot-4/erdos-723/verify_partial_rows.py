"""Small exact sanity checks for the sharp-prime prescribed-row criterion."""
from itertools import product
from math import isqrt
import numpy as np

def rank(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p
    r=0
    for j in range(M.shape[1]):
        tail=np.flatnonzero(M[r:,j])
        if len(tail):
            i=r+tail[0]
            M[[i,r]]=M[[r,i]]
            M[r]=M[r]*pow(int(M[r,j]),-1,p)%p
            m=M[r+1:,j].copy()
            M[r+1:]=(M[r+1:]-m[:,None]*M[r])%p
            r+=1
            if r==len(M):break
    return r

def plane(p):
    v=[a for a in product(range(p),repeat=3) if next((i for i in a if i),0)==1]
    V=np.array(v,dtype=np.int64)
    return (V@V.T%p==0).astype(np.int64)

def rational_center_rows(B,n):
    v=n*n+n+1
    return v*B-(n+1)

def obstruction(B,n,p):
    t=len(B);v=n*n+n+1
    if (t-v)%p:return False,False
    Y=rational_center_rows(B,n)
    s=Y.sum(axis=0)
    if np.any(s%p):return False,False
    return True,rank(np.vstack((Y,s//p)),p)==rank(Y,p)

def pencil(n):
    v=n*n+n+1
    B=np.zeros((n+1,v),dtype=np.int64)
    B[:,0]=1
    for i in range(n+1):B[i,1+i*n:1+(i+1)*n]=1
    return B

for p in (2,3,5):
    P=plane(p);v=len(P)
    flags=0; trials=0
    if p<5:
        subsets=([i for i in range(v) if (j>>i)&1] for j in range(1,2**v-1))
    else:
        rng=np.random.default_rng(723)
        subsets=(rng.choice(v,int(rng.integers(1,v)),replace=False) for _ in range(3000))
    for idx in subsets:
        flagged,blocked=obstruction(P[idx],p,p)
        assert not blocked
        flags+=flagged;trials+=1
    print(f'PG(2,{p}): {trials} subsets checked, {flags} exceptional relations, none blocked')
for n,p in [(10,2),(10,5),(12,3),(15,3),(15,5),(18,2),(20,5),(24,3),(26,2),(26,13)]:
    assert obstruction(pencil(n),n,p)==(True,False)
print('Ten synthetic full pencils: exceptional relation present, never blocks a lift.')

# Search equation v=t(k-r+r/s) for synthetic constant-size non-singleton blocks.
# Interiors comprise the blocks of a Steiner 2-(t,s,1) design; singleton
# replication fills the remaining row weight, and all columns stay covered.
for n in range(6,201,4): # n=2 mod 4; test p=2 sharply dividing n
    v=n*n+n+1;k=n+1
    for s in range(3,k+1,2):
        D=(s*k+1)**2-4*s*v
        if D<0:continue
        b=isqrt(D)
        if b*b!=D:continue
        for sign in (-1,1):
            two_t=s*k+1+sign*b
            if two_t%2:continue
            t=two_t//2
            if t%2==0 or not s<t<v or (t-1)%(s-1):continue
            r=(t-1)//(s-1)
            if r<=k and t*r%s==0:print(f'candidate synthetic design n={n}, t={t}, s={s}, r={r}')
