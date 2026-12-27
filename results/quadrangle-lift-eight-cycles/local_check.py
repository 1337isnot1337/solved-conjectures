"""Compare W_r in parameters.md, equation (4), with the original one-digit sums.

Usage: python3 local_check.py (needs numpy, about two seconds). For primes below 60 the
equation W_r=0 is compared with S_r*A_0=A_r*S_0. Then every pair a>=b>=1, a+b<=d, is
tested directly from those sums for each prime from 5 to 199, using S_0=A_0 or -A_0
and each r from 1 to 4 with 2r<d-a.
"""
import numpy as np, time
from math import comb
t0=time.time()
def ri(x,n,p):
    z=1
    for i in range(n): z=z*(x+i)%p
    return z
def W(r,x,y,p):
    h=(p+1)//2; C=(x+y-1)%p; s=0
    for i in range(r+1):
        for j in range(r+1):
            s+=(-1)**(i+j)*comb(r,i)*comb(r,j)*ri(x+r-h,i,p)*ri(y+r-h,j,p)*ri(x+i,r-i,p)*ri(y+j,r-j,p)*ri(C+i+j,2*r-i-j,p)*(ri(C-h,i+j,p)-(-1)**r*ri(x-h,i,p)*ri(y-h,j,p))
    return s%p
pr=[p for p in range(5,200) if all(p%i for i in range(2,int(p**.5)+1))]
tested=0; surv=[]; near=[]
for p in pr:
    d=(p-1)//2
    B=np.zeros((p,p),dtype=np.int64); B[:,0]=1
    for n in range(1,p): B[n,1:]=(B[n-1,1:]+B[n-1,:-1])%p
    val={}
    for r in range(5):
        k=2*d-2*r
        if k<=0: continue
        i=np.arange(k+1); M=B[d:p,:][:,i]*B[d:p,:][:,k-i]%p      # rows a=0..d
        sg=1-2*(i%2); val[r]=(M@M.T%p,(M*sg)@M.T%p)
    S0,A0=val[0]
    for a in range(1,d):
        for b in range(1,min(a,d-a)+1):
            lam=d-a; ok=S0[a,b] in (A0[a,b],-A0[a,b]%p); all_=ok
            for r in range(1,5):
                if 2*r>=lam or r not in val: continue
                z=(S0[a,b]*val[r][1][a,b]-A0[a,b]*val[r][0][a,b])%p==0
                if p<60:
                    assert z==(W(r,a+1,b+1,p)==0),(p,a,b,r); tested+=1
                all_&=z
            if ok: near.append((p,a,b))
            if all_: surv.append((p,a,b))
print('formula comparisons',tested,'pairs passing r=0',len(near),'surviving all r',surv,round(time.time()-t0,1))
assert surv==[(11,3,2)] and tested==3191
