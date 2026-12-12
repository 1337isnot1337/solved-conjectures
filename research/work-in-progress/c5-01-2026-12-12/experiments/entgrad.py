from itertools import combinations,permutations
import numpy as np
from functools import lru_cache
from math import factorial
@lru_cache(None)
def permind(n):
 return np.array(list(permutations(range(n)))),np.arange(n)
def cof(a):
 n=len(a)
 p,r=permind(n)
 w=np.prod(a[r,p],axis=1)
 c=np.stack([np.bincount(p[:,i],w,minlength=n) for i in r],0)
 return c/w.sum()/a,w.sum()
def dif(b):
 n=len(b)
 cf,p=cof(b); a=b*cf; g=a@a.T
 cg,q=cof(g)
 H=a.T@np.log(cf)
 G=a.T@cg@a
 def d(M):
  u=M.diagonal()
  return (u[:,None]+u[None,:]-M-M.T)[np.triu_indices(n,1)]
 h=d(H); f=d(G)
 pot=np.log(p)-np.sum(a*np.log(b/a))-.5*np.log(q*factorial(n)/(n**n))
 return h,f,pot,a
if __name__=='__main__':
 rng=np.random.default_rng(21)
 for n in range(3,9):
  loc=avg=neg=maxloss=0
  mins=[100]*3
  for it in range(8000//factorial(max(n-5,0))):
   b=np.exp(rng.normal(size=(n,n))*rng.uniform(.15,7))
   if it%2==1:
    b=rng.random((n,n))
    b[rng.random((n,n))<rng.uniform(.1,.9)]*=10**(-rng.uniform(1,9))
   h,f,pot,a=dif(b)
   loc+=min(h-f)<-1e-6
   avg+=np.mean(h-f)<-1e-6
   neg+=max(h-f)<-1e-6
   if pot<0:maxloss=min(maxloss,pot)
   for j,t in enumerate([min(h/f),h.sum()/f.sum(),max(h/f)]):
    if t<mins[j]:
     mins[j]=t
     np.savez(f'ent{n}-{j}',b=b,a=a,pot=pot,h=h,f=f)
  print(n,loc,avg,neg,maxloss,mins,flush=True)
