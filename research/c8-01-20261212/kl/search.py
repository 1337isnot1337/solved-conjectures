import numpy as np
from scipy.optimize import least_squares,nnls,minimize
from time import time
import sys
def system(n,g=1,sd=0,nc=1,na=2):
 indices=np.arange(n*na*nc,dtype=int).reshape(na,nc,n)
 a=np.arange(n)
 x=[];z=[]
 if g==1 or g==2:
  for i in range(na):
   for j in range(i,na):
    for t in (range(1,n//2+1 if g==1 else n) if i==j else range(n)):
     b=(a+t)%n if g==1 else a^t
     x.append(indices[i].ravel());z.append(indices[j][:,b].ravel())
 for i in range(na):
  x.append(indices[i].ravel());z.append(np.full(n*nc,n*na*nc,dtype=int))
 return np.array(x),np.array(z)
def opt(n,N,g=1,nc=1,na=2):
 start=time()
 x,z=system(n,g,nc=nc,na=na)
 m=x.shape[0]; d=n*nc*na
 M=(np.eye(d+1)[x]-np.eye(d+1)[z])[:,:,:-1]
 def fun(v):
  v=np.append(v,0)
  return np.abs(v[x]-v[z]).sum(axis=1)-1
 def jac(v):
  v=np.append(v,0)
  return np.einsum('ijk,ij->ik',M,np.sign(v[x]-v[z]))
 def refine(v):
  y=np.append(v,0)
  a=np.argsort(np.argsort(y))
  b=np.abs((a[x][:,None,:] >= np.arange(1,d+1)[:,None]).astype(float)-(a[z][:,None,:]>=np.arange(1,d+1)[:,None])).sum(axis=2)
  u,r=nnls(b,np.ones(m),maxiter=5*d)
  w=np.append([0.],np.cumsum(u))[a]
  return w[:-1]-w[-1],r
 rng=np.random.default_rng(n*1234+g);best=50.
 for l in range(N):
  v=rng.standard_normal(d)*10**rng.uniform(-1,0)*rng.exponential(1,size=d)**rng.uniform(0,2)
  v=v/np.sum(abs(v))*2.
  for k in range(2):
   sol=least_squares(fun,v,jac,method="lm",max_nfev=40,ftol=1e-8,xtol=1e-8)
   v,ob=refine(sol.x)
   if ob<best-1e-7:
    best=ob
    print("order",n,l,k,"res",round(ob,9),"sec",round(time()-start,1),np.round(v,4).tolist(),flush=True)
    if best<1e-7:return
   v+=rng.standard_normal(d)*.02/n
 print("done",n,round(best,7),round(time()-start,1),flush=True)
for n in map(int,sys.argv[2:]):
 opt(abs(n),int(sys.argv[1]),1 if n>0 else 2)
