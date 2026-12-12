import numpy as np,scipy.sparse as sp
import ctypes,os
from time import time
Z=np.fromfile('O5.dat',np.uint8).reshape(-1,10)
n=len(Z);m=30*n
def automorphisms():
 with open('auts.dat','rb')as f:
  for i in range(n):
   q=int.from_bytes(f.read(2),'little')
   P=np.frombuffer(f.read(11*q),dtype=np.uint8).reshape(q,11).astype(np.int32)
   yield P[:,:5],P[:,5:]
  assert not f.read(1)
def makeH():
 z=np.arange(m).reshape(n,5,6)
 for i,(P,A)in enumerate(automorphisms()):
  V=30*i+6*P[:,:,None]+np.argsort(A,axis=1)[:,None,:]
  z[i]=V.min(axis=0)
 H=z.ravel()
 assert np.all(H[H]==H)
 return H
H=makeH()
I=np.flatnonzero((H!=np.arange(m))|(np.bincount(H,minlength=m)>1))
k,iv,ct=np.unique(H[I],return_inverse=True,return_counts=True);iv=iv.ravel()
def proj(v):
 v=v.ravel().copy()
 v[I]=(np.bincount(iv,weights=v[I])/ct)[iv]
 a=v.reshape(-1,6)
 a-=a.mean(axis=1,keepdims=True)
 return a.ravel()
D=np.zeros((n,30))
for i in range(5):
 for j in range(i):
  h=Z[:,i*(i-1)//2+j]
  for a in [i,j]:D[np.arange(n),a*6+h]+=1
D-=2./3
def defect(y):
 return np.einsum('ij,ij->i',D,y.reshape(n,30))
F=(np.arange(6**5,dtype=np.int32)[:,None]//(6**np.arange(4,-1,-1)))%6+(6*np.arange(5))
F=F.astype(np.int32)
S=np.fromfile('S6.dat',np.uint16).reshape(-1,6,2);X=S[:,:,0];U=S[:,:,1]
cp=np.fromfile('parts.dat',np.uint8)
N=len(S);assert len(cp)==N
L=ctypes.CDLL('./adj.so')
for f in [L.calc,L.adj]:f.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p]
def score(y,alpha=0.):
 v=np.ascontiguousarray(y,dtype=np.float64);g=np.empty(N)
 L.calc(N,S.ctypes.data,v.ctypes.data,g.ctypes.data)
 if alpha:g+=alpha*defect(y)[X].sum(axis=1)
 return g
def adj(g,alpha=0.):
 v=np.ascontiguousarray(g,dtype=np.float64);y=np.zeros(m)
 L.adj(N,S.ctypes.data,v.ctypes.data,y.ctypes.data)
 if alpha:y+=alpha*(np.bincount(X.ravel(),weights=np.repeat(v,6),minlength=n)[:,None]*D).ravel()
 return y
def mat(j,alpha=0.):
 col=X[j].astype(np.int32)[:,:,None]*30+F[U[j]]
 L=sp.csr_matrix((np.ones(len(j)*30),col.ravel(),np.arange(len(j)+1,dtype=np.int32)*30),shape=(len(j),m))
 if alpha:
  md=sp.csr_matrix((D.ravel(),np.arange(m),np.arange(n+1)*30),shape=(n,m))
  entries=sp.csr_matrix((np.ones(len(j)*6),X[j].ravel(),np.arange(len(j)+1)*6),shape=(len(j),n))
  L+=alpha*(entries@md)
 return L
if __name__=='__main__':
 print('dim',N,n,m,len(np.unique(H)),np.bincount(cp))
 R=np.random.default_rng(552)
 y=proj(R.normal(size=m));print('sym',np.max(abs(y[H]-y)),max(abs(proj(D.ravel())-D.ravel())))
 for alpha in [0,1/620,1/8]:
  t=time()
  g=score(y,alpha);a=adj(np.maximum(g,0.),alpha)
  print(alpha,'t',time()-t,'range',min(g),max(g),'err',a@y-g@np.maximum(0.,g))
  j=np.arange(0,N,7)
  A=mat(j,alpha)
  print('jk',max(abs(A@y-g[j])))
