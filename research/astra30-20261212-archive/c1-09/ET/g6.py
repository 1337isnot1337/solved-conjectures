from ss import *
from itertools import permutations
from time import time
import scipy.sparse as sp
Z=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10)
sz=len(Z)
def autmap():
 L=np.fromfile('auts.dat',dtype=np.uint16).tolist()
 P=[(p,a+(a[0]+3,a[1]+3,a[2]+3))for p in permutations(range(5))for a in permutations(range(3))]
 k=0;T=np.arange(30*sz).reshape(sz,5,6)
 for j in range(sz):
  n=L[k];k+=1
  assert L[k]==0
  if n>1:
   R=T[j].copy()
   for b in L[k+1:k+n]:
    p,a=P[b]
    for x in range(5):
     for y in range(6):
      # V[p[x], y] equals V[x,a[y]]
      T[j,x,a[y]]=min(T[j,x,a[y]],R[p[x],y])
  k+=n
 H=T.ravel()
 assert np.all(H[H]==H)
 return H
if not os.path.exists('autmap.npy'):np.save('autmap',autmap())
H=np.load('autmap.npy')
m=(H!=np.arange(len(H)))
I=np.flatnonzero(m|(np.bincount(H,minlength=len(H))>1))
p,iv,c=np.unique(H[I],return_inverse=True,return_counts=True); iv=iv.ravel()
def proj(v):
 v=v.ravel()
 v[I]=(np.bincount(iv,weights=v[I])/c)[iv]
 a=v.reshape(-1,6)
 a-=a.mean(axis=1,keepdims=True)
 return a.ravel()
F=(np.arange(6**5,dtype=np.int32)[:,None]//(6**np.arange(4,-1,-1)))%6+(6*np.arange(5))
F=F.astype(np.int32)
def gamma_matrix(idx):
 a=X[idx].astype('int32')[:,:,None]*30+F[U[idx]]
 n=len(idx)
 v=np.ones(30*n)
 v[np.repeat((W[X[idx]]>0).ravel(),5)]=0
 G=sp.csr_matrix((v,a.ravel(),np.arange(n+1,dtype=np.int32)*30),shape=(n,30*sz))
 G.eliminate_zeros()
 return G
def calc(y):
 Y=y.reshape(-1,30);z=np.zeros(len(X))
 for j in range(6):
  k=X[:,j]
  for i in range(5):z+=Y[k,F[U[:,j],i]]
 return z
def solve(g,tag='lift',initial=None,niter=2000,delta=.0002):
 scores=g[X].sum(1);scores[mask]=0
 y=np.zeros(30*sz) if initial is None else initial.copy();prev=y.copy()
 active=(scores<.007)&~mask
 begin=time()
 step=.003;mom=0;cnt=0
 for t in range(niter+1):
  if t%100==0 or t in (10,25,50):
   full=scores+calc(y);loss=np.maximum(delta-full,0);loss[mask]=0
   active|=(full<delta*2)&~mask
   idx=np.flatnonzero(active)
   G=gamma_matrix(idx);b=delta-scores[idx]
   print('i',t,'t',round(time()-begin,1),'act',len(idx),'bad',sum(full<-1.e-9),'loss %.5g min %.5g step %.4g norm %.4g'%(np.linalg.norm(loss),min(full[~mask]),step,np.linalg.norm(y)),cnt,flush=True)
   np.save(tag,y)
   if min(full[~mask])>delta/3:break
  mom+=1
  z=y+(mom-1)/(mom+2.)*(y-prev)
  r=b-G@z
  l=np.maximum(r,0)
  v=proj(G.T@l);a=G@v
  k=np.linalg.norm(v)**2
  step=min(.1,step*1.12)
  while True:
   h=np.maximum(0,r-step*a)
   diff=h@h-l@l+2*step*k
   if diff<=1.22*step*k+1.e-23:break
   step*=max(.25,min(.65,k*step/diff))
  prev=y;y=z+step*v
  if v@(y-prev)<0:mom=0;cnt+=1
if __name__=='__main__':
 g=np.load('fastg.npy')
 np.save('init6',g)
 solve(g)
