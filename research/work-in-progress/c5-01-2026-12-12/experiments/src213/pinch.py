import numpy as np
from scipy.optimize import minimize
def pw(M,a):
 eig,V=np.linalg.eigh(M)
 return (V*np.maximum(eig,1.e-20)**a)@V.T
def score(vec,s,mode='svd',detail=False):
 a=1/s;j=s/(s-1)
 n=2;k=2*n
 r=vec[:k*k].reshape(k,k)
 R=r@r.T/(r*r).sum()
 F=vec[k*k:].reshape(k,n)
 F/=np.linalg.norm(F)
 # Y12 diagonal
 if mode=='svd':
  U,_,V=np.linalg.svd(F[:n]@F[n:].T)
  F[:n]=U.T@F[:n];F[n:]=V@F[n:]
 if mode=='graph':
  F1=F@pw(F.T@F,-.5)
  U,_,V=np.linalg.svd(F1[:n])
  Vt,_,V2=np.linalg.svd(F1[n:])
  F[:n]=U.T@F[:n];F[n:]=Vt[:,::-1].T@F[n:]
 Y=F@F.T;A=Y[:n,:n];B=Y[n:,n:]
 cost=np.vstack((pw(A,j).diagonal(),pw(B,j).diagonal()))**(.5/j)
 den=0
 for i in range(n):
  C=pw(R[i::n,i::n],a)
  den+=cost[:,i]@abs(C)@cost[:,i]
 lhs=np.sum(pw(R,a)*Y)
 if detail: print(np.round(Y,4),np.round(R,4),den,lhs)
 return den/lhs
if __name__=='__main__':
 g=np.random.default_rng(2)
 for mode in ['svd','graph']:
  for s in [2.,1.5,1.2,3]:
   best=2
   for t in range(4):
    z=minimize(score,g.normal(size=24),args=(s,mode),method='BFGS',options={'maxiter':80,'gtol':1e-6})
    if z.fun<best-1.e-6:
     print(mode,s,z.fun,flush=True);best=z.fun
     if z.fun<.99999:
      score(z.x,s,mode,True);break
