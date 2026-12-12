from functools import cache
from collections import Counter,defaultdict
@cache
def parts(n,m=None):
 if n==0:return [()]
 return [(a,)+b for a in range(min(m or n,n),0,-1) for b in parts(n-a,a)]
@cache
def chi(lam,mu):
 if not mu:return 1
 B={l-i for i,l in enumerate(lam)}
 k=mu[0];z=0
 for i in B:
  j=i-k
  if j in B or j<=-len(lam):continue
  l=tuple(m for r,v in enumerate(sorted(B-{i}|{j},reverse=True)) if (m:=r+v))
  z+=(-1)**sum(j<h<i for h in B)*chi(l,mu[1:])
 return z
def words(n,lam=(),w=()):
 if not n:
  yield w,lam
 else:
  for i,t in enumerate(lam+(0,)):
   if i and lam[i-1]==t:continue
   yield from words(n-1,lam[:i]+(t+1,)+lam[i+1:],w+(t-i,))
@cache
def good(w):
 return max(w)-min(w)+1==len(w)==len(set(w)) and all(y==x+1 or y<x for x,y in zip(w,w[1:]))
def family(w,m=100):
 if not w:return ((),)
 return tuple((a,)+b for a in range(min(m,len(w)),0,-1) if good(w[:a]) for b in family(w[a:],a))
if __name__=='__main__':
 import sys
 for n in range(2,int(sys.argv[1])+1):
  fam={};bad=Counter()
  for w,l in words(n):
   f=family(w)
   if f not in fam:
    fam[f]=[(nu,k) for nu in reversed(parts(n)) if (k:=sum(chi(nu,m) for m in f))<0]
    if fam[f]:
     if sum(bad.values())<2:print('bad',w,l,f,fam[f][:3])
     bad.update(nu for nu,k in fam[f])
  print(n,len(fam),sum(bad.values()),bad.most_common(2))
