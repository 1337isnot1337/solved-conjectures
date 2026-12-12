import numpy as np
import itertools
from math import factorial
from functools import lru_cache
@lru_cache(None)
def vals(n,k):
 if n==1:return [(k,)]
 return [(i,)+s for i in range(k+1) for s in vals(n-1,k-i)]
@lru_cache(None)
def mk(n):
 d0=[(0,)*n]
 msk=[]
 for k in range(1,n+1):
  data=vals(n,k)
  D={s:i for i,s in enumerate(data)}
  msk.append(np.array([[D[x[:j]+(x[j]+1,)+x[j+1:]] for x in d0] for j in range(n)]))
  d0=data
 X=np.array(data)
 f=np.array([factorial(k) for k in range(n+1)])
 v=f[n]/n**n/f[X].prod(1)
 h=D[(1,)*n]
 return X,msk,v,h
def calc(a):
 n=len(a);X,msk,v,h=mk(n)
 p=np.ones(1)
 for d,m in zip(a,msk):
  p=np.bincount(m.ravel(),(d[:,None]*p[None,:]).ravel())
 f=p/v;l=np.log(f.clip(1e-250))
 kl=p@l;ren=np.log(p@f)
 return kl,ren,l[h],l.max(),X[l.argmax()]
def rds(n,g):
 if g.random()<.5:
  a=np.zeros((n,n));k=g.integers(2,n+2)
  for w in g.dirichlet(np.ones(k)*.7):a[np.arange(n),g.permutation(n)]+=w
 else:
  a=np.exp(g.normal(size=(n,n))*g.uniform(.35,2.2))
  for _ in range(150):
   a/=a.sum(1)[:,None];a/=a.sum(0)
  if max(abs(1-a.sum(1)))>1.e-7:return rds(n,g)
 return a
if __name__=='__main__':
 g=np.random.default_rng(100)
 for n in range(3,10):
  s=10**5//n**2 if n<8 else 100
  r=[];L=-1
  for i in range(s):
   a=rds(n,g);kl,d,p,m,e=calc(a)
   r.append([d/kl,kl/p,m/p,d/p])
   if m/p>L:B=a;E=e;L=m/p
  print(n,s,np.min(r,0),np.max(r,0),flush=True)
  if L>1.0001:print(E,np.round(B,2),flush=True)
