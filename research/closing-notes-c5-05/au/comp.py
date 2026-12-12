import numpy as np
from scipy.optimize import minimize
def pow(X,p):
 e,U=np.linalg.eigh(X)
 return (U*np.maximum(e,0)**p)@U.T
def opt(X,Y,C,r,L,stats=False):
 n=len(C)
 A=pow(X,.5/r); D=pow(Y,.5/r)
 def fg(v):
  B=v.reshape(n,n)
  S=np.block([[A,C],[B,D]])
  P=pow(S@S.T,r-1)@S
  N=L*pow(B@B.T,r-1)@B
  f=(S*P).sum()+(B*N).sum()
  return f,2*r*(P[n:,:n]+N).ravel()
 h=minimize(fg,np.zeros(X.size),jac=True,tol=1e-10,method='BFGS',options={'maxiter':250})
 if stats:return h.fun,np.linalg.norm(h.jac)
 return h.fun
def test(r,L,n=2,m=200):
 rng=np.random.default_rng(42)
 def pos():
  A=rng.normal(size=(n,n))
  return A@A.T*np.exp(rng.uniform(-3,3))
 neg=0;worst=0
 for _ in range(m):
  X,Y,X1,Y1=pos(),pos(),pos(),pos()
  C=pow(pos(),1/(2*r))
  if _%2:C*=.12
  res=opt((X+X1)/2,(Y+Y1)/2,C,r,L)-(opt(X,Y,C,r,L)+opt(X1,Y1,C,r,L))/2
  if res<-1e-8:neg+=1;worst=min(worst,res)
 print(r,L,n,neg,worst,flush=True)
if __name__=='__main__':
 for r in [2.,3.,7.,1.2,1.55]:
  for L in [0,1,50]:
   test(r,L,2,40)
