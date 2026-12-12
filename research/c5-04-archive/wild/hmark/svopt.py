from math import comb,prod,factorial as F
import numpy as np
from collections import Counter,defaultdict
from functools import cache
import scipy.sparse as sp
from scipy.optimize import linprog
import sys
def parse(path):
 with open(path)as f:
  for line in f:
   h,*p,q=line.split()
   n=int(next(f));w={}
   for _ in range(n):
    z,*v=next(f).split()
    w[int(z)]=tuple(map(float,v))
   yield tuple(map(int,p)),float(q),w
@cache
def freeblock(l,x):
 if not x:return (0,1)
 v=[i for i in range(l)if x>>i&1]
 a={sum(1<<((j-i if j%2 else j+i)%l)for i in v)for j in range(l)}
 return min(a),len(a)
@cache
def forced(p):
 cnt=Counter();s=0
 for k in p:
  for j in range(0,2*k,2):
   if s+j:cnt[2+(1<<(s+j))+(1<<(s+j+1))]+=1
   if s or j+2<2*k:cnt[(1<<(2*p[0]-1))+(1<<(s+j+1))+(1<<(s+(j+2)%(2*k)))]+=1
  s+=2*k
 assert sum(cnt.values())==38
 return cnt
def change(p,x):
 s=2*p[0];v=x%(1<<s);size=1
 tmp=[]
 for j in range(1,len(p)):
  l=2*p[j];b,w=freeblock(l,(x>>s)% (1<<l));s+=l
  size*=w;tmp.append(b)
  if j==len(p)-1 or p[j+1]!=p[j]:
   size*=F(len(tmp))//prod(F(r)for r in Counter(tmp).values())
   for i,k in enumerate(sorted(tmp)):v+=k<<(s-l*(len(tmp)-i))
   tmp.clear()
 return v,size
def features(p,w):
 fixed=forced(p);n=len(w)
 names={};q=[];b=[];c=[];order=[];sizes=[];m=[]
 for j,k in enumerate(w):
  d,e=change(p,k)
  assert d==k
  m.append(fixed[k]);sizes.append(e)
  k0=k
  while k0:
   t=k0&-k0;k0-=t
   r,h=change(p,t^k)
   i=names.setdefault(r,len(names))
   q.append(i);b.append(j);c.append(float(e)/h)
 assert sum(sizes)==comb(39,3)
 assert sum(u*v for u,v in zip(sizes,m))==38
 return sp.csr_matrix((c,(q,b)),shape=(len(names),n)),np.array(m),np.array(sizes)
def single(p,z,w,a=.57):
 M,b,x=features(p,w)
 if b.max()>1:return None
 H,Q,R,S=np.array(list(w.values())).T
 n=len(x)
 e=39*38;scale=10/comb(39,3)
 co=e*scale*x*((a*a-2*a)*H+a*a*9/comb(36,3)*Q)
 m=linprog(-1e7*co,A_eq=M,b_eq=3*np.ones(M.shape[0]),bounds=np.stack((b,np.ones(n)),axis=1),method="highs-ds",options={'threads':1})
 if not m.success:raise ValueError(m.message)
 y=m.x@co
 combo=e*z+y
 d=m.x*x
 print(p,len(d),'raw',round(z*e,8),'joint',round(combo,8),'tot',round(combo+.01583735,8),'terms',round(d@H*e/741,7),round(d@Q*e/(741*578),7),'frozen',round(combo+.027805*.0,7),flush=True)
 return combo
if __name__=='__main__':
 for p,z,w in parse(sys.argv[1]):single(p,z,w)

