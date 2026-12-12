import os
import numpy as np
from itertools import combinations, permutations
from scipy import sparse as sp
from scipy.optimize import linprog
from time import time
from ss import *
pairs=list(combinations(range(5),2));colors=list(combinations(range(6),2))
def make():
 L=np.fromfile('auts.dat',dtype=np.uint16).tolist()
 sym=[(p,a+(a[0]+3,a[1]+3,a[2]+3))for p in permutations(range(5))for a in permutations(range(3))]
 def rule(u,v):
  return (1 if u<v else -1)*(pairs.index(tuple(sorted((u,v))))+1)
 perm=np.empty((720,150),dtype=np.int32)
 for e,(p,a)in enumerate(sym):
  # transform variable for f(p(i),p(j);u,v) to f(i,j;a(u),a(v))
  b=[p.index(i)for i in range(5)]
  for k,(i,j)in enumerate(pairs):
   r=rule(b[i],b[j])
   for l,(u,v)in enumerate(colors):
    c=colors.index(tuple(sorted((a[u],a[v]))))
    perm[e,k*15+l]=np.sign(r)*(1 if a[u]<a[v] else -1)*((abs(r)-1)*15+c+1)
 H=np.zeros((6222,150),dtype=np.int32);k=0
 for j in range(6222):
  n=L[k];p=perm[L[k+1:k+1+n]];k+=n+1
  v=np.min(abs(p),axis=0)
  low=np.any(p==-v,axis=0);high=np.any(p==v,axis=0)
  H[j]=(v+j*150)*(high.astype(int)-low.astype(int))
 np.save('pairmap',H)
def pairdict():
 F=np.arange(6**5)[:,None]//(6**np.arange(4,-1,-1))%6
 D=np.zeros((6,6),int)
 for k,(a,b) in enumerate(colors):
  D[a,b]=k+1;D[b,a]=-k-1
 T=np.stack([D[F[:,i],F[:,j]] for i,j in pairs],axis=1)
 R=np.sign(T)*(abs(T)+np.arange(10)*15)
 return R.astype(np.int32)
if not os.path.exists('pairmap.npy'):make()
P=np.load('pairmap.npy')
R=pairdict();N=np.load('TW.npy')
def func(index,enable):
 a=X[index].astype(np.int32)
 c=R[U[index]]
 H=P[a[:,:,None],abs(c)-1]*np.sign(c)*enable[a[:,:,None]]
 Fp=sp.csr_matrix((np.sign(H).astype(float).ravel(),abs(H.ravel()),np.arange(len(index)+1)*60),shape=(len(index),150*6222+1))
 Fp.sum_duplicates();Fp.eliminate_zeros();return Fp
def solve(tag='cs20123',maxit=1000,delta=.02):
 g=np.load(tag+'.npy')
 h=g[X].sum(1);Z=(N[X]>0).all(axis=1)
 print('no corrections',sum(Z),np.min(h[Z]),np.max(h[Z]),sum(h< -1e-8),flush=True)
 en=N==0
 # persistent active set, centred projection by invariant orbits
 a=(h<2)&~Z
 y=np.zeros(150*6222+1)
 start=time();prev=y.copy();step=.004;mom=0
 for k in range(maxit+1):
  if k in [0,5,15,30,50] or k%100==0 or k==maxit:
   t=h.copy()
   change=(np.max(abs(y[1:].reshape(-1,150)),axis=1)>1e-12)[X].any(axis=1)
   idx=np.flatnonzero(change)
   for j in range(0,len(idx),18000):
    l=idx[j:j+18000];t[l]+=func(l,en)@y
   a|=(t<.25)&~Z
   I=np.flatnonzero(a);G=func(I,en)
   support=np.unique(G.indices);G=G[:,support].tocsr()
   b=delta-h[I]
   print(k,round(time()-start,1),sum(t< -1e-8),min(t[~Z]),sum(change),G.shape,step,flush=True)
   np.save('l6'+tag,y)
   np.save('ls6'+tag,t)
   if min(t[~Z])>delta*.2:break
   x=y[support];xp=prev[support]
  mom+=1;z=x+(mom-1)/(mom+2.)*(x-xp);l=b-G@z
  r=np.maximum(0,l);v=G.T@r;u=G@v
  obj=v@v
  step=min(.1,step*1.1)
  while True:
   e=np.maximum(l-step*u,0)
   if e@e-r@r+2*step*obj<1.1*obj*step+1.e-18:break
   step*=.5
  xp=x;x=z+step*v
  if v@(x-xp)<0:mom=0
  y[support]=x;prev[support]=xp
if __name__=='__main__':solve()
