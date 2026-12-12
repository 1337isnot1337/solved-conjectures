from orbit import *
import scipy.sparse as sp
import os
from time import time
def mode(a,b):
 return np.where((a<3)&(b<3),0,np.where((a>=3)&(b>=3),1,np.where(a%3==b%3,2,3)))
def make():
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10);N=len(Z)
 pp=6**np.arange(7,-1,-1,dtype=np.int32)
 # unordered endpoints and singleton extension, marked parent canonicalization
 sy=sym(5);E=[e for p,g,e in sy if g==list(range(6)) and p[0]<p[1] and p[2]<p[3]];assert len(E)==30
 X=Z[:,np.array(E)[:,:8]].reshape(-1,8)
 u=np.full(len(X),6**8,dtype=np.int32);v=u.copy()
 for p,a,e in sy:
  if p[4]!=4 or max(p[:2])>1:continue
  Y=np.array(a,dtype=np.int32)[X[:,e[:8]]]
  k=Y@pp;h=k+5*(Y[:,7]-Y[:,6])
  u=np.minimum(u,k);v=np.minimum(v,h)
 s=np.sign(v-u)
 U=np.minimum(u,v)
 keys,inv=np.unique(U[s!=0],return_inverse=True)
 C=sp.csr_matrix((s[s!=0].astype(np.int32),(inv,np.flatnonzero(s)//30)),shape=(len(keys),N))
 C.eliminate_zeros();good=C.getnnz(1)>0;C=C[good];keys=keys[good]
 cls=mode((keys//6)%6,keys%6)
 print('matrix',C.shape,C.nnz,np.bincount(cls),flush=True)
 sp.save_npz('C5.npz',C);np.save('C5keys',keys)
def matrices():
 if not os.path.exists('C5.npz'):make()
 A=sp.load_npz('five_A.npz');C=sp.load_npz('C5.npz')
 K=np.load('C5keys.npy');cls=mode((K//6)%6,K%6)
 return A,C,cls
def solve(tag='0123',n=2000):
 A,C,cls=matrices()
 B=sp.vstack((A,C[np.isin(cls,list(map(int,tag)))]),format='csr')
 scale=1./np.sqrt(B.power(2).sum(1).A1)
 B=sp.diags(scale)@B
 R=B.T.tocsr();mass=np.sqrt(1/R.power(2).sum(1).A1)
 G=sp.diags(mass)@R
 y=np.zeros(G.shape[1]);p=y.copy();start=time()
 step=.04;it=0
 for k in range(n+1):
  it+=1
  z=y+(it-1)/(it+2.)*(y-p)
  w=mass-G@z
  h=np.maximum(w,0);v=G.T@h;t=G@v
  a=v@v
  step=min(2,step*1.1)
  while True:
   x=np.maximum(0,w-step*t)
   if x@x-h@h+2*step*a<=1.15*step*a+1.e-19:break
   step*=.58
  p=y;y=z+step*v
  if v@(y-p)<0:it=0
  if k in (0,10,25,50,100,200,n) or k%500==0:
   w=R@y
   print(tag,k,round(time()-start,1),sum(w<.01),'%.6f %.4f %.4f'%(min(w),max(w),np.linalg.norm(h)),flush=True)
   if min(w)>1.e-3:
    np.save('cert'+tag,y*scale);break
if __name__=='__main__':solve()
