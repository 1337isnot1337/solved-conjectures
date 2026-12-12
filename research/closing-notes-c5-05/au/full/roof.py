import numpy as np
from scipy.optimize import minimize
def power(X,p):
 d,U=np.linalg.eigh(X);return (U*np.maximum(0,d[...,None,:])**p)@U.swapaxes(-1,-2)
def scalarmx(r,c,m,k):
 # t=k/m; solve λ x^(r-1) = [ [[x+k, sqrt(k(m-k))],[..,m-k]]^(r-1)]_11
 l=0*m; h=m*np.maximum(2.,2./(c**(1/(r-1))-1))
 for _ in range(42):
  x=(h+l)/2
  e=np.sqrt((x-m)**2+4*x*k)
  a=(x+m+e)*.5;b=np.maximum(0,(x+m-e)*.5)
  test=.5*(a**(r-1)+b**(r-1)+(x+2*k-m)*(a**(r-1)-b**(r-1))/e)-c*x**(r-1)
  l=np.where(test>0,x,l);h=np.where(test>0,h,x)
 return a**r+b**r-c*x**r
def gen(n,seed=18):
 rng=np.random.default_rng(seed)
 def ps():
  X=rng.normal(size=(n,2,2))
  return X@X.swapaxes(1,2)
 return ps(),ps()
def roof(r,c,X,Y):
 th=np.linspace(0,np.pi*.5,501)
 u=np.stack([np.cos(th),np.sin(th)],axis=-1)
 v=np.stack([-np.sin(th),np.cos(th)],axis=-1)
 def score(e):
  return scalarmx(r,c,np.einsum('ti,nij,tj->nt',e,X+Y,e),np.einsum('ti,nij,tj->nt',e,X,e))
 return (score(u)+score(v)).max(axis=1)
def full(r,c,X,Y):
 # optimization A; use analytic gradient
 L=np.vstack([power(X,.5),power(Y,.5)])
 K=L@L.T
 def f(u):
  A=u.reshape(2,2)
  P=A@A.T
  T=K.copy();T[:2,:2]+=P
  H=power(T,r-1);J=power(P,r-1)
  return (c*(P*J).sum()-(T*H).sum(),(2*r*(c*J-H[:2,:2])@A).ravel())
 t=minimize(f,np.eye(2).ravel(),jac=True,method='BFGS',options={'gtol':1.e-10})
 return -t.fun
if __name__=='__main__':
 for r,c in [(1.4,1.5),(1.3,1.15),(1.12,1.05),(1.5,2.),(1.9,4.)]:
  X,Y=gen(75)
  b=roof(r,c,X,Y)
  a=np.array([full(r,c,x,y) for x,y in zip(X,Y)])
  print(r,c,np.percentile(a/b-1,[0,25,50,75,100]),flush=True)
