from par import *
import sys
from functools import lru_cache
@lru_cache(None)
def degree(m,n):
 d=np.array([i.bit_count() for i in range(1<<(m+n))])
 return d
def grad(x,weight):
 m,n=x.shape;a=x/2;c=coeff(a);s=weight@np.square(c)
 g=weight*c
 z=np.empty_like(x)
 e=[]
 for i in range(m+n):
  u=c.reshape(-1,2,1<<i)
  e.append(np.array([-u[:,1],u[:,0]-2*u[:,1]]).swapaxes(0,1).reshape(-1))
 for i in range(m):
  for j in range(n):
   v=m+j
   d=e[i].reshape(-1,2,1<<v)
   w=g.reshape(-1,2,1<<v)
   z[i,j]=(d[:,0]*w[:,1]-d[:,1]*(w[:,0]+2*w[:,1])).sum()
 return s,z
def test(m,n,k=0):
 g=np.random.default_rng(54281);d=degree(m,n)
 d1=(d==1);d2=(d>=2)&(d%2==0);d3=(d>=3)&(d%2==1)
 def score(x,ret=False):
  M=x.reshape(m,n);t=np.linalg.norm(M);a=M/t
  c=coeff(a/2);z=c*c
  u=float(d1@z);v=float(d2@z);w=float(d3@z);q=z[0]-1
  if ret:return np.round([q,u,v,w],5),a
  num,den=[
    (d1,d==0),(d3,d2),(d1|d3,d%2==0),(d3, (d==2)), (d3.astype(float)-d2,d==0), (d1.astype(float)-0.5*d2,d==0), (d3,d==0)
  ][k]
  A=num@z;D=den@z-den[0].astype(float)
  r,y=grad(a,num/D-den*(A/D**2))
  return -A/D,(-(y-a*(y*a).sum())/t).ravel()
 best=1e10
 for l in range(12):
  x=g.normal(size=m*n)
  if l%3==0:x=np.abs(x)
  elif l%3==1:x=-np.abs(x)
  res=minimize(score,x/np.linalg.norm(x),jac=True,method='BFGS',options={'maxiter':70,'gtol':2e-7})
  if res.fun<best:best=res.fun;st,a=score(res.x,True)
 print(m,n,k,round(-best,5),st,np.round(np.sort(a.ravel()[np.abs(a.ravel())>.005]),3)[:12],flush=True)
if __name__=='__main__':
 for m,n in [(2,2),(2,3),(3,3),(3,5),(5,5)]:
  for k in [0,1,2,3,4,5,6]:test(m,n,k)
