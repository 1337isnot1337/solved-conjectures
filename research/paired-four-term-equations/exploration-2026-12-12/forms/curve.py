import numpy as np
from math import cos,pi
from scipy.optimize import minimize
def fit(l,r,p,steps=120,prt=True):
 m=l+1
 s=np.linspace(0,1,121)
 # even l. for odd, relaxation by shortening to l-1 if flag.
 L=l-(l%2)
 wt=np.sin(np.pi*np.arange(L)/L)**2
 def cap(q,u):
  P=1.;Q=2-u
  for i in range(2,q+1):P,Q=Q,(2-u)*Q-P
  return Q/(P+1.)
 def vals(x):
  a,b,g,c,d,k=x
  h=c+d*s/(1+k*s)
  cost=1/a
  for w in wt[1:]:
   cost=cost+s/((a-b*w-g*w*w)*s+2*w/r)
  cost*=8/(r*r*L)
  v=a-b*s-g*s*s
  return h,cost,cap(l,v),cap(m,v)
 def ok(x):
  a,b,g,c,d,k=x
  return min(x)>0 and b+g<2/m and a<2-2*cos(pi/(m+1)) and b+g-a<1/m
 def test(x,detail=False):
  if not ok(x):return 3.
  h,cost,z0,z1=vals(x)
  errs=[max(cost/h)-1,max(h/z0)-1,max(h/z1)-1]
  if detail:return errs
  return max(errs)
 for smooth in [75.,350.,1200.]:
  def fn(x):
   if not ok(x):return 10+np.linalg.norm(x)
   h,cost,z0,z1=vals(x)
   z=np.r_[cost/h,h/z0,h/z1]
   top=max(z)
   return top+np.log(np.exp((z-top)*smooth).mean())/smooth
  p=minimize(fn,p,method='Nelder-Mead',options={'maxiter':steps,'xatol':1e-7}).x
 p=minimize(test,p,method='Nelder-Mead',options={'maxiter':220}).x
 if prt:print(l,r,round(test(p),6),np.round(p,6),np.round(test(p,True),6),flush=True)
 return p
if __name__=='__main__':
 for l,r,p in [(6,6,[.126,.132,.123,.28,1.34,.53]),(5,5.65,[.16,.18,.128,.29,1.22,.42]),(5,5.55,[.16,.18,.128,.29,1.22,.42])]:
  fit(l,r,p)
