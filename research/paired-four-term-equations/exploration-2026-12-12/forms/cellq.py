import numpy as np
from math import pi,cos
from scipy.optimize import minimize
def fit(l,r,prt=True):
 m=l+1
 s=np.linspace(0,1,151)+1e-14
 def cap(q,u):
  P=1.;Q=2-u
  for i in range(2,q+1):P,Q=Q,(2-u)*Q-P
  return Q/(P+1.)
 def vals(x):
  a,b,c,d,k=x
  h=c+d*s/(1+k*s)
  t=a-b+2/(r*s)
  y=np.sqrt(a/t)
  W=r*r*a/(8*y)*np.tanh(l*np.arctanh(y))
  return h,1/W,cap(l,a-b*s),cap(m,a-b*s)
 def test(x,detail=False):
  a,b,c,d,k=x
  if min(x)<0 or b>2/m or a>=2-2*cos(pi/(m+1)):return 3.
  h,cost,z0,z1=vals(x)
  errs=[max(cost/h)-1,max(h/z0)-1,max(h/z1)-1]
  if detail:return errs
  return max(errs)
 a=6.5/(l+2)**2
 seeds=[[a,1.55*a,.3,1.6,1],[a,1.6*a,.28,2.35,1.6],[a*1.05,1.76*a,.32,2.5,1.5]]
 def tryone(p):
  for smooth in [40.,180.,900.]:
   def fn(x):
    a,b,c,d,k=x
    if min(x)<0 or b>2/m or a>=2-2*cos(pi/(m+1)):return 10+np.linalg.norm(x)
    h,cost,z0,z1=vals(x)
    z=np.r_[cost/h,h/z0,h/z1]
    top=max(z)
    return top+np.log(np.exp((z-top)*smooth).mean())/smooth
   p=minimize(fn,p,method='Nelder-Mead',options={'maxiter':210,'xatol':1e-7}).x
  p=minimize(test,p,method='Nelder-Mead',options={'maxiter':350}).x
  return test(p),list(p)
 val,p=min(tryone(p)for p in seeds[:1])
 if prt:print(l,r,round(val,6),np.round(p,6),np.round(test(p,True),5),flush=True)
 return p
if __name__=='__main__':
 for l,r in [(5,5.75),(6,6.1),(7,7),(8,8),(5,5.9),(6,6.2),(5,5.66),(6,6.05),(6,6),(5,5.6),(7,7.5),(6,6.4)]:fit(l,r)
