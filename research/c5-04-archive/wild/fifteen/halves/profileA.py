from anchor import *
from collections import Counter
from functools import cache
import numpy as np
from math import comb

X=range(12)
def bits(S,k):return [sum(1<<v for v in u) for u in combinations(S,k)]
L=bits(X,6)
J=bits(X,3)
pairs=bits(X,2)
tri=np.array([[J.index(a)for a in J if t&a==a]for t in L])
comp=np.array([[J.index(t^J[i])for i in z]for t,z in zip(L,tri)])
def mats():
 A=np.array([[(t&s).bit_count() for t in L]for s in L])
 H=np.stack([np.array([comb(v,r)for v in range(7)])[A]for r in range(7)]).astype(float)
 for r in range(7):
  for j in range(r):H[r]-=comb(6-j,r-j)*comb(12-r-j,6-r)*H[j]
  H[r]/=comb(12-2*r,6-r)
 return H
def profile(name,cc,pr):
 x,y=cuts(cc)
 col=[[]for _ in range(15)]
 for c,(a,b)in zip(cc,EDGES):col[c-1].append((1<<a)+(1<<b))
 r=Counter(sum(v)for row in col for v in combinations(row[1:],3))
 e=Counter(sum(v)for row in col for v in combinations(row,2))
 counts=[]
 for a in bits(POINTS,3):
  if a in x:continue
  V=[i for i in POINTS if a>>i&1==0]
  q=np.zeros(1<<12,dtype=int)
  for i,v in enumerate(V):q[1<<i:2<<i]=q[:1<<i]+(1<<v)
  f=np.array([s in x or s|a in y for s in q[J]])
  w=np.array([int(0 if s in x else 1)for s in q[J]])
  m=np.array([r[j]for j in q[L]])
  M=m+m[::-1]
  assert sum(M)==192
  g=(~f[tri]&~f[comp]).sum(axis=1)/2
  h=g*g[::-1]
  counts.append(np.stack([g,h,M,np.minimum(M,1.),f[tri].sum(axis=1)]))
 C=np.stack(counts,axis=2)
 A=C.swapaxes(1,2)@pr if False else (pr@C.transpose(1,0,2).reshape(924,-1)).reshape(7,924,5,-1).transpose(0,2,1,3)
 E=(A*A).sum(axis=2)/2
 print(name,"N",C.shape[2],"mins",flush=True)
 print('survive',np.min(C[1].sum(axis=0)/6),'Mmax',np.max((C[2]*C[1]).sum(axis=0)/2),'gap',np.min(C[1].sum(axis=0)/6-(C[2]*C[1]).sum(axis=0)/2),flush=True)
 for j in (0,1,2,3,4):print(j,'avg',E[:,j].mean(axis=1).round(2),'max',E[:,j].max(axis=1).round(2),flush=True)
 for j in (2,3):
  u=np.sqrt(E[:,1]*E[:,j])
  print(j,'CS dif',np.min(C[1].sum(axis=0)/6-u.sum(axis=0)),u.mean(axis=1).round(2))
  print('cov',((A[:,1]*A[:,j]).sum(axis=1)/2).mean(axis=1).round(2))
if __name__=='__main__':
 pr=mats()
 for name,cc in examples():profile(name,cc,pr)

