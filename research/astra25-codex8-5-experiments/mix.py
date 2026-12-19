import numpy as np
from itertools import combinations_with_replacement as cq
from flint import nmod_mat
import sys
p=1009
rng=np.random.default_rng(1192)
def kernel(M,cols,cut,show=True):
 M=nmod_mat((M%p).tolist(),p)
 # column order reversed? pivots in low degree, solutions with higher-degree free column.
 F,dim=M.nullspace()
 C={};out=[]
 for j in range(dim):
  vec={c:int(F[i,j]) for i,c in enumerate(cols) if F[i,j]}
  deg=max(len(c[2]) for c in vec)
  C[deg]=C.get(deg,0)+1
  if deg>=cut:out.append({k:(v+p//2)%p-p//2 for k,v in vec.items()})
 print('kernel',M.nrows(),M.ncols(),dim, 'top',C,flush=True)
 if show:
  for v in out[:5]: print(' '.join('%d*g%d%d_%s'%(v[k],k[0],k[1],''.join(map(str,k[2]))) for k in v),flush=True)
 return out
def features(x,n,d):
 cols=[];M=[]
 for ell in range(1,d+1):
  for mon in cq(range(x.shape[-1]),ell):
   u=np.prod(x[...,mon],axis=-1)%p
   for i in range(3):
    for j in range(n.shape[-1]):
     M.append(u[:,i]*n[:,j]);cols.append((i,j,mon))
 return np.array(M,dtype=np.int64).T,cols
def run(d=3,m=710,Dtype=0):
 u,v,S=rng.integers(0,p,(3,m,3),dtype=np.int64)
 D=np.array([0,0,1])
 n=np.cross(S,v+D)%p
 def M(t):
  t=np.asarray(t)
  U=(u-t*v-((t*t)%p*((p+1)//2)%p)*S)%p
  V=(v+t*S)%p
  X=np.stack([(U-V+S)%p,U,(U+V+S)%p],axis=1)
  return features(X,n,d)
 A,cols=M(0);B,_=M(1);t=rng.integers(2,p,(m,1));C,_=M(t)
 return kernel((C-A)-t*(B-A),cols,3)
if __name__=='__main__':
 for d in (3,4,5):run(d,500+120*d)
