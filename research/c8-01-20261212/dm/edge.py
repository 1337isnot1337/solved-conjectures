from math import comb,factorial
from functools import lru_cache
from fractions import Fraction as F
from flint import fmpz_mat
def partitions(n,r=None):
 if n==0:
  yield ()
 else:
  for i in range(min(r,n) if r else n,0,-1):
   for u in partitions(n-i,i):yield (i,)+u
@lru_cache(None)
def smaller(l,k):
 ans=[]
 def f(prefix,k):
  j=len(prefix)
  if k==0:
   u=prefix+l[j:]
   ans.append(u[:-1] if u and u[-1]==0 else u)
   return
  if j>=len(l) or k>l[j]:return
  a=l[j]
  b=l[j+1] if j+1<len(l) else 0
  for r in range(max(b,a-k),a+1):
   f(prefix+(r,),k-(a-r))
 f((),k)
 return tuple(ans)
@lru_cache(None)
def kostka(l,mu):
 if not mu:return int(not l)
 if len(l)>len(mu) or l[0]<mu[0]:return 0
 return sum(kostka(u,mu[1:]) for u in smaller(l,mu[0]))
@lru_cache(None)
def A(k,e):
 if k<0 or k%2:return 0
 n=k//2
 return comb(4*n,2*n)*comb(2*n,n)**(1+e)
def schur(l,e):
 d=len(l)
 val=int(fmpz_mat([[A(l[i]+j-i,e) for j in range(d)] for i in range(d)]).det())
 if not val:return F(0)
 denom=1
 for i,k in enumerate(l):
  for j in range(k):denom*=1+2*j-2*i
 return F(val,denom)
def mono(h,e):
 P=list(partitions(2*h))
 B=[(l,schur(l,e)) for l in P]
 B=[(l,c) for l,c in B if c]
 # normalize per coefficient x^mu by coefficient x^mu of (p1)^(2h)
 norm=factorial(2*h)
 a=[]
 for mu in P:
  val=sum(c*kostka(l,mu) for l,c in B)
  v=val/norm
  for t in mu:v*=factorial(t)
  a.append((v,mu))
 return a
if __name__=='__main__':
 import sys
 for h in range(1,int(sys.argv[1])+1):
  for e in [0,1]:
   a=mono(h,e)
   print(h,e,len(a),'neg',sum(v<0 for v,u in a),'min',float(min(a)[0]),min(a)[1][:12],'max',float(max(a)[0]),max(a)[1][:12],flush=True)
   if h<=3:print('  ',[(u,str(v)) for v,u in a])
  kostka.cache_clear()
  smaller.cache_clear()
