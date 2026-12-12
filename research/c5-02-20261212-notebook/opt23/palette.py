from functools import cache
import itertools as it
import numpy as np
import scipy.sparse as sp
from base import tf,permute,note,edgeid
N=6
def zperm(k,p,q):
 return sum(q[(k//(3**j))%3]*3**i for i,j in enumerate(p))
def init():
 g=tf(N)
 l=[];t=[]
 for x in range(3**N):
  m=sum(1<<edgeid(i,j) for i,j in it.combinations(range(N),2) if (x//(3**i))%3==(x//(3**j))%3)
  gs=g[(g&m)==0]
  l.append(gs);t.append(np.full_like(gs,x))
 G=np.concatenate(l);S=np.concatenate(t)
 note('color labelled',len(G))
 lookup=np.full((3**N,1<<(N*(N-1)//2)),-1,'i')
 lookup[S,G]=np.arange(len(G),dtype='i')
 perms=[]
 for i in range(N+1):
  p=list(range(N));q=np.arange(3)
  if i<N-1:p[i],p[i+1]=i+1,i
  else:
   j=i-N+1;q[j],q[j+1]=j+1,j
  P=lookup[zperm(S,p,q),permute(G,p)]
  assert np.all(P>=0)
  perms.append(P)
 a=np.arange(len(G),dtype='i')
 while True:
  old=a.copy()
  for P in perms:np.minimum(a,a[P],out=a)
  if np.all(a==old):break
 _,r,c,w=np.unique(a.ravel(),return_inverse=True,return_counts=True,return_index=True)
 return G,S,c.astype('i').ravel(),w,r
G,S,c,w,rep=init()
D=len(w)
ind=np.arange(len(G))
note('color orbits',D)
@cache
def E(i,j):return (G>>edgeid(i,j))&1
@cache
def Z(i):return (S//(3**i))%3
def lin(v):return np.bincount(c,weights=v,minlength=D)/w
def mat(r,sel=ind,v=1,n=None):
 if n is None:n=int(r.max())+1
 return sp.coo_matrix((v/w[c[sel]],(r,c[sel])),shape=(n,D)).tocsr()
p=lin(E(0,1))
def hcode(r):
 return (G&((1<<(r*(r-1)//2))-1))*3**r+S%(3**r)
@cache
def rootmap(r,distinguished=False):
 h=hcode(r)
 keys,h=np.unique(h,return_inverse=True)
 a=keys//3**r;b=keys%3**r
 rt=keys.copy()
 for q in it.permutations(range(3)):
  q=np.array(q)
  for per in it.permutations(range(r)):
   if distinguished and per[0]!=0:continue
   np.minimum(rt,permute(a,per)*3**r+zperm(b,per,q),out=rt)
 return keys,rt,h
def rooted(r):
 if r==0:yield 0,ind;return
 keys,rt,h=rootmap(r)
 for ix in np.nonzero(keys==rt)[0]:
  yield int(keys[ix]),np.nonzero(h==ix)[0]
def flags(root,extras,ids):
 v=0
 for r in root:
  for e in extras:v=2*v+E(r,e)[ids]
 for i,j in it.combinations(extras,2):v=2*v+E(i,j)[ids]
 for e in extras:v=3*v+Z(e)[ids]
 return v
def ff(r,extra,ids):
 return np.minimum.reduce([flags(range(r),p,ids) for p in it.permutations(extra)])
def gram(r,k,sel,weights=[1]):
 assert r+2*k<=N
 a=np.arange(r,r+k);b=a+k
 i=ff(r,a,sel);j=ff(r,b,sel)
 vals,ij=np.unique(np.r_[i,j],return_inverse=True);n=len(vals)
 i,j=ij[:len(i)],ij[len(i):]
 for v in weights:
  if np.ndim(v)>0:v=v[sel]
  p=mat(n*i+j,sel,v,n*n)
  yield (n,vals,p)
def locally(r,weights,distinguished=False):
 keys,rt,h=rootmap(r,distinguished)
 _,u=np.unique(rt,return_inverse=True)
 u=u[h]
 for v in weights:yield mat(u,v=v)
def boundrows(lo=.2486,hi=.3197,mm=.08):
 yield from locally(N-2,[E(4,5)-lo,hi-E(4,5)])
 yield from locally(N-1,[.5-E(0,5),E(0,5)-2*mm,.5-(Z(0)==Z(5))],True)
 for r in [4]:
  for x,ids in rooted(r):
   for k in range(3):
    yield mat(np.zeros(len(ids),int),ids,(E(r,r+1)*((Z(r)!=k)&(Z(r+1)!=k))-mm)[ids],1)
    yield mat(np.zeros(len(ids),int),ids,(.5-(Z(r)==k))[ids],1)
def psd(lo=.2486,hi=.3197,mm=.08):
 for r in (0,2,4):
  for root,ids in rooted(r):
   for n,u,a in gram(r,(N-r)//2,ids):
    yield 'core',n,u,a
 for r in (0,2):
  for root,ids in rooted(r):
   for n,u,a in gram(r,(N-r)//2-1,ids,[E(4,5)-lo,hi-E(4,5)]+[E(4,5)*((Z(4)!=k)&(Z(5)!=k))-mm for k in range(3)]):
    yield 'p',n,u,a
 for r in (1,3):
  for root,ids in rooted(r):
   for x in range(r):
    for n,u,a in gram(r,(N-r-1)//2,ids,[.5-E(x,5),E(x,5)-2*mm]):
     yield 'degree',n,u,a
   for x in range(3):
    for n,u,a in gram(r,(N-r-1)//2,ids,[.5-(Z(5)==x)]):
     yield 'class',n,u,a
def cuts(mm=.08):
 for r in (0,1,2,3,4):
  for key,ids in rooted(r):
   t=E(r,r+1)
   (_,_,a),(n,u,b)=gram(r,1,ids,[t,2*mm-t])
   yield key,n,u,a,b
if __name__=='__main__':
 from collections import Counter
 for rows in [boundrows(),psd(),cuts()]:
  e=list(rows)
  if not isinstance(e[0],tuple):print(sp.vstack(e).shape)
  else:note(Counter((t if len(e[0])==4 else '',n) for t,n,u,a,*_ in e),sum(a.nnz for t,n,u,a,*_ in e))

