from comm5 import *
import scipy.linalg as la
from scipy.sparse.linalg import lsmr
T=np.load('TW.npy')>0
N=np.load('five_need.npy')
def solve(tag,iters=4500,extra=True):
 A,C,cls=matrices()
 B=sp.vstack((A,C[np.isin(cls,list(map(int,tag)))]),format='csr')
 scale=1./np.sqrt(B.power(2).sum(1).A1);E=sp.diags(scale)@B;R=E.T.tocsr()
 mass=np.sqrt(1/R.power(2).sum(1).A1)
 G=sp.diags(mass)@R
 L=G[T].toarray()
 K=np.flatnonzero(np.any(L!=0,axis=0))
 Q,e,_=la.svd(L[:,K].T,full_matrices=False)
 Q=Q[:,e>1.e-8]
 print(tag,'rk',Q.shape,flush=True)
 def pr(v):
  z=v[K]
  v[K]=z-Q@(Q.T@z)
  return v
 y=np.zeros(G.shape[1]);p=y.copy();start=time()
 step=.05;it=0
 target=mass.copy()
 if not extra:target[~N]=0
 target[T]=0
 for k in range(iters+1):
  it+=1
  z=y+(it-1)/(it+2.)*(y-p)
  w=target-G@z
  h=np.maximum(w,0);h[T]=0;v=pr(G.T@h);t=G@v;t[T]=0
  a=v@v
  step=min(2,step*1.1)
  while True:
   x=np.maximum(0,w-step*t);x[T]=0
   if x@x-h@h+2*step*a<=1.08*step*a+1.e-23:break
   step*=.58
  p=y;y=pr(z+step*v)
  if v@(y-p)<0:it=0
  if k in (0,10,25,50,100,200,iters) or k%500==0:
   w=R@y
   print(tag,k,round(time()-start,1),sum(w[~T]<.01),'%.7g %.5g %.5g %.3g'%(min(w[~T]),max(w),np.linalg.norm(h),max(abs(w[T]))),flush=True)
   np.save('cv2'+tag,y*scale);np.save('cs2'+tag,w)
   if min(w[~T])>.04:return True
if __name__=='__main__':solve('0123')
