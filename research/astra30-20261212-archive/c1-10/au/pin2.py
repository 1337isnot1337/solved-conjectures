import numpy as np
g=np.random.default_rng(23212)
def func(x,y,k,u,v,s):
 z=np.hypot(x-y,2*k)
 plus=((x+y+z)/2)**(1/s);minus=((x+y-z)/2)**(1/s)
 a=0.5*(plus+minus+(x-y)*(plus-minus)/z);b=plus+minus-a;c=k*(plus-minus)/z
 lo=np.full_like(k,-40.);hi=-lo
 for i in range(45):
  m=.5*(lo+hi)
  score=np.log(u/v)+2*m+(s-1)*np.log((a+c*np.exp(m))/(b+c*np.exp(-m)))
  lo,hi=np.where(score<0,m,lo),np.where(score>0,m,hi)
 return u*(a+c*np.exp(m))**s+v*(b+c*np.exp(-m))**s
from scipy.optimize import minimize
def mpow(a,p):
 v,u=np.linalg.eigh(a)
 return (u*np.maximum(v,1e-17)**p)@u.T
def hpos(Z,s,a,b):
 X=Z[:2,:2];Y=Z[2:,2:];K=Z[:2,2:]
 def fg(x):
  R=np.array([[np.exp(x[0]),0],[x[1],np.exp(x[2])]])
  L=R@R.T;J=np.linalg.solve(L,K)
  H,T=X+L,Y+K.T@J
  A,B=a*mpow(H,s-1),b*mpow(T,s-1)
  gr=2*s*((A-J@B@J.T)@R)
  return np.sum(A*H+B*T),np.array([gr[0,0]*R[0,0],gr[1,0],gr[1,1]*R[1,1]])
 x=np.linalg.cholesky(mpow(K@K.T,.5)*(b/a)**(1/(s+1)))
 r=minimize(fg,[np.log(x[0,0]),x[1,0],np.log(x[1,1])],jac=True,method='BFGS',tol=1e-10)
 return r.fun
def angbasis(W):
 u,_,v=np.linalg.svd(W[:2,2:])
 return u,v.T
def hp(W,u,v,s,a,b):
 x=np.diag(u.T@W[:2,:2]@u)
 y=np.diag(v.T@W[2:,2:]@v)
 k=abs(np.diag(u.T@W[:2,2:]@v))
 return func(x,y,k,a,b,s).sum()
for s in [1.6,2,1.1,3,5]:
 bad=np.zeros(4);m=0
 for i in range(500):
  x,y=np.exp(g.normal(size=(2,2))*1.6)
  # large imbalances with small off diagonal or coherence
  k=g.uniform(size=2)*np.sqrt(x*y)*10.**(-g.uniform(0,2))
  X,Y=np.diag(x),np.diag(y)
  r=10.**(-g.uniform(.2,2.2))
  X[0,1]=X[1,0]=r*g.normal()*np.sqrt(np.prod(x))
  Y[0,1]=Y[1,0]=r*g.normal()*np.sqrt(np.prod(y))
  K=np.diag(k)
  Z=np.block([[X,K],[K,Y]])
  if np.linalg.eigvalsh(Z).min()<1e-6:continue
  a,b=np.exp(g.normal(size=2)*2)
  W=mpow(Z,s)
  z=hpos(Z,s,a,b)
  f=np.array([hp(W,*angbasis(mpow(Z,d)),s,a,b) for d in (1,s,.5*(s+1))])
  ratio=np.r_[f,max(f)]/z
  bad+=ratio<.99999999
  if ratio[-1]<1-m-1e-10:m=1-ratio[-1];np.savez(f'badn{s}.npz',Z=Z,a=a,b=b)
 print(s,bad,m,flush=True)
