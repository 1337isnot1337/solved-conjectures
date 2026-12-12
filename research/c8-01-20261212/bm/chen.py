from core import *
import sys,time
from flint import fmpz
def test(nmax,K):
 t=time.monotonic()
 a=[B(n)(2+2*x) for n in range(nmax+1)]
 for k in range(1,K+1):
  a=[a[j-1]*a[j+1]-a[j]*a[j] for j in range(1,len(a)-1)]
  worst=1; ind=(-1,-1); total=0
  for j,g in enumerate(a):
   n=j+k
   v=list(g)
   if len(v)!=2**k*n+1: print('degree wrong',k,n,len(v));return
   for i,u in enumerate(v):
    if u<0:print("NEGATIVE",k,n,i,str(u)[:120]);return
    if 0<i<len(v)-1:
     p=v[i-1]*v[i+1]
     d=u*u
     if d<p:print('NOTLC',k,n,i,str((p-d))[:120]);return
     if d and (d-p)*1000000000000<int(worst*1e12)*d:
      worst=(d-p)*1000000000000//d/1e12 if False else int((d-p)*1000000000000//d)/1e12
      ind=n,i
    total+=1
  print(k,k,nmax-k,total,'gap',worst,'where',ind,'time',round(time.monotonic()-t,2),flush=True)
if __name__=="__main__":test(*map(int,sys.argv[1:]))
