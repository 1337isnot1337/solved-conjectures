import numpy as np,scipy.sparse as sp,scipy.linalg as la
from time import time
from commute2 import matrices
N=np.load('five_need.npy')
def solve(A,T,Y,tag,goal=.1,iterations=2300):
 s=1/np.sqrt(A.power(2).sum(1).A1)
 B=(sp.diags(s)@A).tocsr();R=B.T.tocsr()
 mass=np.sqrt(1/R.power(2).sum(1).A1)
 G=sp.diags(mass)@R
 H=G[T].tocsr()
 d,V=la.eigh((H@H.T).toarray(),driver='evd')
 r=d>1.e-9;F=(V[:,r]/d[r])@V[:,r].T
 print(tag,len(d),sum(~r),sum(N&~T),min(d[r]),flush=True)
 def proj(v):return v-H.T@(F@(H@v))
 y=proj(Y/s);prev=y;it=0;step=.1;st=time()
 target=goal*mass
 for i in range(iterations+1):
  if i in [0,1,10,50,100,250,iterations] or i%500==0:
   g=R@y
   print(i,round(time()-st,1),sum(g<-1.e-8),'%.6g %.2g %.5g minerr %.5g'%(min(g[~T]),max(abs(g[T])),sum(g[N]),np.linalg.norm(np.maximum(target-G@y,0)[~T])),flush=True)
   np.save('face'+tag+'y',s*y);np.save('face'+tag+'g',g)
   if min(g[~T])>goal*.01:return True
  it+=1;z=y+(it-1)/(it+2.)*(y-prev)
  w=target-G@z;l=np.maximum(w,0);l[T]=0
  v=proj(G.T@l);u=G@v;step=min(2,step*1.1)
  k=v@v
  while True:
   a=np.maximum(0,w-u*step);a[T]=0
   if a@a-l@l+2*step*k<=1.12*step*k+1.e-20:break
   step*=.58
  prev=y;y=proj(z+step*v)
  if v@(y-prev)<0:it=0
if __name__=='__main__':
 A=sp.vstack(matrices()[:2],format='csr')
 g=np.load('cs20123.npy');Y=np.load('cv20123.npy')
 T=g<.99999
 solve(A,T,Y,'cm504')
