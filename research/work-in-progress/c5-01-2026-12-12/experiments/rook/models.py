import numpy as np
from functools import lru_cache
from scipy.optimize import minimize
from math import exp
@lru_cache(None)
def masks(n):
 M=np.arange(2**n)
 return np.array([M[((M>>j)&1)==0] for j in range(n)])
def fg(a):
 m,n=a.shape
 m0=masks(n)
 x=1-a.sum(1);y=1-a.sum(0)
 d=np.zeros((m+1,2**n));d[0,0]=1
 for i in range(m):
  d[i+1]=d[i]*x[i]
  for j,C in enumerate(m0): d[i+1,C+(1<<j)]+=d[i,C]*a[i,j]
 u=np.ones(2**n)
 for j,C in enumerate(m0):u[C]*=y[j]
 F=d[m]@u
 v=np.zeros((m,n))
 for j,C in enumerate(m0):v[:,j]=F-d[m,C]@u[C+(1<<j)]
 for i in range(m-1,-1,-1):
  v[i]-=d[i]@u
  prev=u*x[i]
  for j,C in enumerate(m0):
   h=u[C+(1<<j)]
   prev[C]+=h*a[i,j]
   v[i,j]+=d[i,C]@h
  u=prev
 c=np.exp(a.sum())
 return F*c,v*c
def explore(n,r,g):
 def score(x):
  M=x.reshape(n,n)
  t=np.linalg.norm(M)
  a=M*r/t
  f,d=fg(a)
  return f,(d*r/t-M*((d*M).sum()*r/t**3)).ravel()
 for i in range(15):
  x=g.normal(size=(n,n)); x/=np.linalg.norm(x)
  res=minimize(score,x.ravel(),jac=True,method='BFGS',options={'maxiter':130,'gtol':1e-9})
  a=res.x.reshape(n,n);a*=r/np.linalg.norm(a);q=fg(a)
  print(n,r,i,round(q[0],8),np.round((q[1]*a).sum(),7), np.round(np.linalg.svd(a,compute_uv=False),3),np.round(np.sort(a.ravel())[:4],3),flush=True)
  if q[0]<1:print(a)
if __name__=='__main__':
 g=np.random.default_rng(11)
 for n in range(2,6):
  for x in [1.0,0.84]:
   explore(n,x,g)
