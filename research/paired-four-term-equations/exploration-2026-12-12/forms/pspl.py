import numpy as np
from scipy.optimize import minimize
def prof(m,r,x,y,d=0,n=500):
 k=np.arange(1,m+1,2)
 lam=2-2*np.cos(np.pi*k/(m+1))
 res=4/(m+1)*np.sin(np.pi*k/(m+1))**2
 z=np.linspace(0,1,n)
 t=z+1e-14
 p=x-y*z
 K=sum(v/(l-p) for v,l in zip(res,lam))
 L=x-y+2/(r*t)
 u=np.sqrt(x/L)
 fac=2*np.arctanh(u)
 W=r*r*x/(8*u)*np.tanh((m-1)*fac/2)
 return z,K,W
def best(m,r):
 L=2-2*np.cos(np.pi/(m+1))
 def obj(xy):
  x,y=xy
  if x>=L or x<=0 or y>2/r:return 4.
  _,k,w=prof(m,r,x,y)
  return max(k/w)
 a=[.77*L,.74*(2/r)]
 z=minimize(obj,a,method='Nelder-Mead',tol=1e-6)
 print(m,r,np.round(z.x,6),round(z.fun,5),flush=True)
for m in range(6,17):
 best(m,m-1)
for r in [5.6,5.75,5.8,5.9,6.1,6.25,6.5]:
 best(int(r)+1,r)
