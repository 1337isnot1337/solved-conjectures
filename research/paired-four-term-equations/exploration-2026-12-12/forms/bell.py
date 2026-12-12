import numpy as np
from math import ceil
def bell(a,b,n=512,it=20,plus=0,zoom=False):
 r=b/a;m=ceil(r)+plus
 k=np.arange(1,m+1,2)
 lam=2-2*np.cos(np.pi*k/(m+1))
 res=4/(m+1)*np.sin(np.pi*k/(m+1))**2
 def inv(p):
  out=0
  for l,v in zip(lam,res):out+=v/(l-p)
  return out
 z=np.arange(n)/n
 t=(z[:,None]+np.arange(b)[None,:])/b
 t=np.minimum(t,1-t)
 v=(np.sinc(a*t)/np.sinc(t))**2
 ratio=2*r*(np.sin(np.pi*a*t)**2)/(np.sin(np.pi*z[:,None])**2+1e-20)
 ratio[0,0]=2/r
 ph=(a*t%1)*n;idx=np.floor(ph).astype(int);sh=ph-idx;idx%=n
 p=np.zeros(n)+lam[0]
 for j in range(it):
  curr=p[idx]*(1-sh)+p[(idx+1)%n]*sh
  denom=ratio+r*r*curr
  if denom.min()<=0:
   print(a,b,round(r,4),'fail',j,round(denom.min(),3),flush=True)
   return None
  B=(v/denom).sum(axis=1)
  goal=r/(8*B)
  hi=lam[0]*np.ones(n); lo=-np.ones(n)*100
  for _ in range(25):
   mid=(hi+lo)*.5; mask=inv(mid)<goal
   lo=np.where(mask,mid,lo); hi=np.where(mask,hi,mid)
  p=lo
  if zoom and j in [0,1,2,3,4,5,9,19]:print(j,np.round(p[:n//2+1:n//16],4))
 print(a,b,round(r,4),'works',np.round(p[:n//2+1:n//16],4),flush=True)
 return p
for a,b in [(1,5),(2,9),(2,11),(3,13),(3,14),(4,17),(4,19),(5,21),(5,23),(5,24),(10,41),(10,43),(10,47),(10,49),(10,51),(19,81),(19,87),(19,89),(19,91),(19,93),(19,94),(19,96),(3,16),(10,53),(9,50),(9,53),(1,6)]:
 bell(a,b,256,it=35)
