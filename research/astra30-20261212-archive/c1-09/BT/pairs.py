from edge import *
from time import time
idx={X:i for i,X in enumerate(orientations)}
def apply(F,p):return tuple(sorted(perm(x,p)for x in F))
def table():
 A=np.empty((720,1024),np.int32)
 for u,p in enumerate(perms):
  m=np.arange(1024)
  x=np.zeros_like(m)
  for k,h in enumerate(Q[:10]):
   t=perm(h,p)
   b=Q.index(t)
   x|=((m>>(9-k))&1^(b>=10))<<(9-min(b,19-b))
  A[u]=x
 for u in range(0,720,87):
  for i in range(0,1024,37):assert A[u,i]==idx[apply(orientations[i],perms[u])]
 return A
A=table()
B=A[np.array([p[5]==5 for p in perms])]
R=np.zeros(1024,dtype=np.int32)
for t,(F,m)in enumerate(orbits()):R[A[:,idx[F]]]=t
live=np.flatnonzero(~np.isin(R,[0,1,3]))
def reps():
 V=np.full((1024,1024),-1,dtype=np.int32)
 T=[]
 for i in live:
  for j in live[live>=i]:
   if V[i,j]!=-1:continue
   V[B[:,i],B[:,j]]=V[B[:,j],B[:,i]]=len(T)
   T.append((i,j))
 return np.array(T),V
T,V=reps()
if __name__=='__main__':
 import sys
 path=sys.argv[1]
 order=np.random.default_rng(152).permutation(len(T));t=time()
 print(len(T),len(live),flush=True)
 from pathlib import Path
 done=set(int(x.split()[0])for x in Path(path).read_text().splitlines())if Path(path).exists() else set()
 with open(path,'a')as f:
  for u,k in enumerate(order):
   if k in done:continue
   i,j=T[k];F=orientations[i];G=orientations[j]
   b=round(edgeLP(F,G,5,.001),7)
   print(k,i,j,R[i],R[j],len(set(F)&set(G)),b,file=f,flush=True)
   if u%100==0:print('step',u,'t',round(time()-t,1),flush=True)
