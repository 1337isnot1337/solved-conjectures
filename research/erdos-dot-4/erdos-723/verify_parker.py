"""Exact sharp-prime obstruction witnesses in Parker product nets."""
import numpy as np
from itertools import product

def witness(p,q):
    n=p*q;k=n+1;v=n*n+n+1
    t=(p+1)*n+1
    pts=np.array(list(product(range(p),range(p),range(q),range(q))),dtype=np.int64)
    x,y,u,w=pts.T
    B=np.zeros((t,v),dtype=np.int64)
    coeff=np.zeros(t,dtype=np.int64)
    for d in range(p+1):
        f,g=((x+d*y)%p,(u+d*w)%q) if d<p else (y,w)
        B[d*n+f*q+g,np.arange(n*n)]=1
        B[d*n:(d+1)*n,n*n+d]=1
        for a in range(p):coeff[d*n+a*q:d*n+(a+1)*q]=-pow(a,p-1,p)
    B[-1,n*n:]=1
    coeff[:n]+=1
    assert t<v
    assert np.all(B.sum(axis=1)==k)
    assert np.array_equal(B@B.T,n*np.eye(t,dtype=np.int64)+1)
    Y=v*B-k
    s=Y.sum(axis=0)
    assert (t-v)%p==0 and np.all(s%p==0)
    assert np.array_equal(s//p%p,coeff@Y%p)
    print(f'n={n}, p={p}, prescribed rows={t}: exact blocked sharp-prime pattern')
for p,q in [(2,5),(2,13),(3,5),(5,7)]:
    witness(p,q)
