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
import glob
from scipy.optimize import differential_evolution
for f in ['badn2.npz','badn5.npz']:
 d=np.load(f); Z=d['Z'];a,b=d['a'],d['b']
 s=float(f[:-4].replace('bad','').replace('n',''));W=mpow(Z,s);z=hpos(Z,s,a,b)
 def rot(x,t):
  c=np.cos(x);h=np.exp(1j*t)*np.sin(x)
  return np.array([[c,-h.conj()],[h,c]])
 def fn(inp):
  u,v=rot(*inp[:2]),rot(*inp[2:])
  x=np.diag(u.conj().T@W[:2,:2]@u).real
  y=np.diag(v.conj().T@W[2:,2:]@v).real
  k=abs(np.diag(u.conj().T@W[:2,2:]@v))
  return -func(x,y,k,a,b,s).sum()/z
 rr=differential_evolution(fn,[(0,np.pi/2),(-np.pi,np.pi)]*2,seed=943,polish=True,tol=1e-9)
 print(f,-rr.fun,rr.x,flush=True)
