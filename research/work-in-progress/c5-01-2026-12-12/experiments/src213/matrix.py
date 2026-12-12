import numpy as np
from scipy.optimize import minimize
def param(C):
 u,v,vh=np.linalg.svd(C,full_matrices=False)
 B=(u.T[:,:,None]*vh[:,None,:])
 return v,B,C
def eval(x,M,hpow=None):
 sig,W,C=M;m,n=C.shape;d=round((x.size/(m*n))**.5)
 T=x.reshape(m,d,n,d)
 w,t,v=np.linalg.svd(T.transpose(0,2,1,3),full_matrices=False)
 U,S,V=np.linalg.svd(T.reshape(m*d,n*d),full_matrices=False)
 B=sig[:,None,None,None]*t[None,:,:,:]/C[None,:,:,None]
 if hpow:
  h=lambda y:y**hpow
  dh=lambda y:hpow*y**(hpow-1)
 else:
  h=lambda y:y-np.log1p(y)
  dh=lambda y:y/(1+y)
 rhs=(W[:,:,:,None]*h(B)*C[None,:,:,None]/sig[:,None,None,None]).sum()
 der=(W[:,:,:,None]*dh(B)).sum(0)
 dr=((w*der[...,None,:])@v).transpose(0,2,1,3).ravel()
 lhs=h(S).sum()
 dl=((U*dh(S))@V).ravel()
 return (lhs-rhs)/lhs,(dl*rhs/lhs-dr)/lhs
g=np.random.default_rng(999)
for d,n in ((1,2),(2,2),(2,3),(3,2)):
 best=1
 for i in range(35):
  C=np.exp(g.normal(size=(2,n)))
  M=param(C)
  X=np.kron(C,g.normal(size=(d,d)))
  X+=g.normal(size=X.shape)*np.exp(g.uniform(-5,2))
  X*=np.exp(g.uniform(-1,5))
  res=minimize(eval,X.ravel(),args=(M,),jac=True,method='BFGS',options={'maxiter':150,'gtol':1e-10})
  if res.fun<best:
   print(d,n,i,res.fun,res.nit,flush=True)
   if res.fun< -1e-7:print(C,res.x.reshape(X.shape),flush=True)
   best=res.fun
