from hmcheck import *
from itertools import product
def markpaths(typ,x,y):
 z=[(1,1 if j==0 else 2 if x>>j&1 else 8 if y>>j&1 else 0)for j in range(40)]
 r=0;P=[];c=[]
 for q in typ:
  L=q*2;a=[j for j in range(L)if z[r+j][1]]
  if not a:c.append(L)
  for i,b in enumerate(a):
   e=a[(i+1)%len(a)]
   t=(e-b-1)%L
   u=z[r+b][1];v=z[r+e][1]
   P.append((t,(0 if b%2 else u)+(v if e%2 else 0),(u if b%2 else 0)+(0 if e%2 else v)))
  r+=L
 return P,c
from functools import cache
def evalk(A,P,c):
 def run(Q):
  if not Q:return A
  if Q in run.cache:return run.cache[Q]
  z=run(Q[:-1]);k=Q[-1]
  B=z[k:]+z[:-k];run.cache[Q]=B
  return B
 run.cache=seen
 A=run(tuple(c))
 u=np.zeros(1,int)
 for t,i,j in P:
  u=np.r_[u,u+1024*t+A.shape[2]*i+j]
 return A[u>>10,(u%1024)//A.shape[2],u%A.shape[2]].sum()
if __name__=='__main__':
 for s,L in ((2,2),(8,4)):
  C=Cases(s,L)
  m=get(C,False).sum(axis=(1,2))
  p=(s//2,)+(L//2,)*C.num
  off=0
  for q in range(3):
   B=2*4**q
   A=np.fromfile('sv%d.raw'%q,dtype=np.float64).reshape(-1,B,B)
   V=C.view(3*int(q>0),3*int(q==2))
   M=m[off:off+len(V)]
   off+=len(V);seen={}
   n=0.
   for j,v in enumerate(V):
    x,y=C.blades(v)
    a=evalk(A,*markpaths(p,x,y))
    n=max(n,abs(a-M[j]))
    if n>1e-9:
     print('mismatch',s,q,j,v,a,M[j]);raise ValueError
   print('matched',s,q,len(V),n,flush=True)

