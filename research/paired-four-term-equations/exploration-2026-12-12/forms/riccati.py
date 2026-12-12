import numpy as np
def solve(s,T=60,printing=False):
 w=np.arange(8192)/8192
 theta=w*np.pi
 k=np.arange(1,s+1)
 lam=s*s*(2-2*np.cos(np.pi*k/(s+1)))
 v=8/(s+1)*np.sin(np.pi*k/(s+1))**2*(k%2)
 def alpha(t):
  out=0
  for l,p in zip(lam,v):
   if p>0:out=out+p/(l+t)
  return out
 H=(s*np.sin(theta))**2/np.maximum(1e-22,np.sin(s*theta)**2)
 H[0]=1
 # inductive upper bound c < A + lam1. T(c)=A- needed shift for cost.
 A=2/s*H
 c=A+lam[0]
 for step in range(T):
  d=sum(np.interp((w+j)/s,w,1/c,period=1)for j in range(s))
  lo=np.zeros_like(w)-lam[0]
  hi=np.ones_like(w)*8000
  for j in range(40):
   mid=(lo+hi)*.5
   mask=4*s*d*alpha(mid)>1
   lo[mask]=mid[mask]
   hi[~mask]=mid[~mask]
  c=A-hi
  if printing and step in [0,1,2,3,4,6,10,15,19,T-1]:
   print(s,step,"min",c.min(), "vals", np.round(c[:4097:512],2),"RHS",np.round((1/d)[:4097:512],2),flush=True)
  if c.min()<=0:
   print("negative",s,step,c.min(),w[np.argmin(c)],flush=True);break
 else: print("works",s,c.min(),flush=True)
for s in [4,5,6,7,8,9,10,11,12,13,14,15]:
 solve(s,20,s<6)
