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
def rot(x):
 return np.array([[np.cos(x),-np.sin(x)],[np.sin(x),np.cos(x)]])
def frame(x):
 r=x[::2].reshape(-1,2)
 valued,unit=np.linalg.eigh(r.T@r)
 return (r@unit/np.sqrt(valued)@unit.T).T
def foo(x):
 r=x.reshape(2,-1,2)
 r=[np.linalg.qr(v)[0].T for v in r]
 return -hp(W,*r,s,a,b)/z
for f in sorted(glob.glob("bad*.npz")):
 d=np.load(f); Z=d['Z'];a,b=d['a'],d['b']
 s=float(f[:-4].replace('bad','').replace('n',''));W=mpow(Z,s);z=hpos(Z,s,a,b)
 u,v=angbasis(W)
 def fni(x):
  return -hp(W,u@rot(x[0]),v@rot(x[1]),s,a,b)/z
 t=np.pi*np.arange(100)/100
 U=u@np.stack([np.cos(t),np.sin(t)])
 V=v@np.stack([np.cos(t),np.sin(t)])
 x=np.diag(U.T@W[:2,:2]@U)
 y=np.diag(V.T@W[2:,2:]@V)
 k=abs(U.T@W[:2,2:]@V)
 pp=func(x[:,None],y[None,:],k,a,b,s)
 ind=np.unravel_index(np.argmax(pp+np.roll(pp,(50,50),(0,1))),pp.shape)
 rr=minimize(fni,[t[ind[0]],t[ind[1]]],method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-11))
 print(f,-fni([0.,0.]),-rr.fun,rr.x,flush=True)
 if -rr.fun<1.00000005:
  np.set_printoptions(precision=5)
  print("Z",Z,a,b,flush=True)
  for i in range(3):
   r=np.concatenate([np.concatenate([x,0.15*g.normal(size=(2,2))],axis=1).T for x in (u@rot(rr.x[0]),v@rot(rr.x[1]))])
   rr2=minimize(foo,r.ravel(),method='BFGS',tol=1e-8,options={'maxiter':100})
   print(-rr2.fun,rr2.nit,flush=True)
