from base import *
from math import sqrt,asin,pi
def code(r,signed=True):
 h=G&((1<<(r*(r-1)//2))-1)
 return (h<<r)|((S&((1<<r)-1)) if signed else 0)
def canon(r,signed=True,mark=1):
 a,b=np.unique(code(r,signed),return_inverse=True)
 g=a>>r;s=a&((1<<r)-1)
 t=np.minimum.reduce([(permute(g,tuple(range(mark))+u)<<r)|pcolor(s,tuple(range(mark))+u) for u in it.permutations(range(mark,r))])
 _,k=np.unique(t,return_inverse=True)
 return k[b]
ry=canon(5)
I=ind[(S<32)&(G<1024)]
wy=np.bincount(ry[I])
DY=len(wy)
proj=mat(ry)
note('mark',DY,'pr',proj.nnz)
def markmat(r,sel=I,v=1,n=None):
 if n is None:n=max(r)+1
 return sp.coo_matrix((v/wy[ry[sel]],(r,ry[sel])),shape=(n,DY)).tocsr()
def marginal(v,r=4,s=True,mark=1):
 return markmat(canon(r,s,mark)[I],I,v[I])
def GW(p,mm=.08):
 t=.69
 return t+sqrt(1-t*t)*(pi*(.5-mm/p)-asin(t))
def eq(p,mm=.08,reg=True):
 yield sp.csr_matrix(np.ones((1,DY)))
 for i in (0,1):
  yield marginal(M(i,4)-mm,4,False,i+1)
  if reg:yield marginal(E(i,4)-p,4,True,i+1)
 yield marginal(M(3,4)-mm,3)
 yield marginal(E(3,4)-p,3)
def iq(p,mm=.08):
 for i in (0,1):
  yield marginal(E(i,4)-2*M(i,4),4,True,i+1)
def basic():
 for r in (1,3):
  typ=code(r)
  for i in np.unique(typ[I]):
   ix=I[typ[I]==i]
   if r==3 and i>(permute(i>>3,(0,2,1))<<3|pcolor(i&7,(0,2,1))):continue
   k=(5-r)//2
   a=np.arange(r,r+k)
   b=a+k
   vals,ij=np.unique(np.r_[ff(r,a,ix),ff(r,b,ix)],return_inverse=True)
   n=len(vals)
   yield n,vals,markmat(ij[:len(ix)]*n+ij[len(ix):],ix,1,n*n)
def rooted_nbr(r):
 if r==0:
  yield 0,ind;return
 p=tuple(range(1,r+1))
 h=permute(G,p)<<r|pcolor(S,p)
 for x,_ in rooted(r):
  yield x,ind[h==x]
def flag(r,v,ext,sel):
 flip=Z(1 if r else v)[sel]
 def t(q):
  a=0
  for i in range(1,r+1):
   for j in (v,)+q:a=2*a+E(i,j)[sel]
  if r:a=2*a+(Z(v)[sel]^flip)
  for i,j in it.combinations((v,)+q,2):a=2*a+E(i,j)[sel]
  for j in q:a=2*a+(Z(j)[sel]^flip)
  return a
 return np.minimum.reduce([t(q) for q in it.permutations(ext)])
def operator(p,lam=.59):
 for r in (0,2,4):
  k=(4-r)//2
  a=np.arange(1+r,1+r+k)
  b=a+k
  for h,sel in rooted_nbr(r):
   fi=flag(r,0,a,sel);fj=flag(r,5,b,sel)
   diag=(G[sel]<1024)&(S[sel]<32)
   J=sel[diag];fk=flag(r,0,b,J)
   vals=np.unique(fi);n=len(vals)
   i=np.searchsorted(vals,fi);j=np.searchsorted(vals,fj);l=np.searchsorted(vals,fk)
   assert np.all(vals[j]==fj) and np.all(vals[l]==fk)
   u=markmat(i[diag]*n+l,J,1,n*n)
   for z in ([1,1-2*Z(5)[sel]] if r==0 else [1]):
    A=mat(i*n+j,sel,E(0,5)[sel]*z/p,n*n)
    B=mat(i*n+j,sel,z,n*n)
    yield r,n,vals,u,A,B
if __name__=='__main__':
 x=np.load("av29.npy")[:D]
 y=proj@x
 from scipy.linalg import eigvalsh
 note('Q',GW(.29),np.sum(y))
 for a in eq(.29):note(a.shape,np.linalg.norm(a@y))
 for n,u,a in basic():
  v=(a@y).reshape(n,n)
  assert np.max(abs(v-v.T))<1.e-11
 for r,n,u,lam,A,B in operator(.29):
  v=(lam@y).reshape(n,n)
  assert np.max(abs(v-v.T))<1.e-11
  H=(A@x).reshape(n,n)
  assert np.max(abs(H-H.T))<1.e-11
  z=eigvalsh(v*GW(.29)+H)[0]
  t=eigvalsh(.59*v+.41*(B@x).reshape(n,n)-H)[0]
  if min(t,z)<-1e-9:note(r,n,z,t)

