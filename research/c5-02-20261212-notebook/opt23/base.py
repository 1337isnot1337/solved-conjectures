import itertools as it
import numpy as np
import scipy.sparse as sp
import time,os
T=time.process_time
start=T()
def note(*a):print(round(T()-start,3),*a,flush=True)
N=6
def permutations(n):return it.permutations(range(n))
def tf(n):
 if n==1:return np.array([0],int)
 g=tf(n-1)
 l=[]
 for mask in range(1<<(n-1)):
  edges=sum(1<<(j*(j-1)//2+i) for i,j in it.combinations([i for i in range(n-1) if mask>>i&1],2))
  l.append(g[(g&edges)==0]+(mask<<((n-1)*(n-2)//2)))
 return np.concatenate(l)
def edgeid(i,j):return max(i,j)*(max(i,j)-1)//2+min(i,j)
def permute(g,p):
 return sum(((g>>edgeid(p[i],p[j]))&1)<<edgeid(i,j) for i,j in it.combinations(range(len(p)),2))
def pcolor(s,p):
 t=sum(((s>>j)&1)<<i for i,j in enumerate(p))
 return t^((t&1)*((1<<len(p))-1))
def init():
 g=tf(N); s=np.arange(0,1<<N,2,dtype=int)
 ri=np.zeros(1<<(N*(N-1)//2),int);ri[g]=np.arange(len(g))
 a=np.arange(len(g)*len(s),dtype='i').reshape(len(g),len(s))
 for j in range(1,N):
  for i in range(j):
   p=list(range(N));p[i],p[j]=j,i
   u=ri[permute(g,p)];v=pcolor(s,p)//2
   for k in range(j):
    np.minimum(a,a[u[:,None],v[None,:]],out=a)
 # close missing cases with adjacent swaps
 while True:
  old=a.copy()
  for j in range(1,N):
   p=list(range(N));p[j-1],p[j]=j,j-1
   np.minimum(a,a[ri[permute(g,p)][:,None],pcolor(s,p)[None,:]//2],out=a)
  if np.all(a==old):break
 r,c,w=np.unique(a.ravel(),return_inverse=True,return_counts=True)
 c=c.astype('i').ravel()
 G=np.repeat(g,len(s));S=np.tile(s,len(g))
 return G,S,c,w,r
G,S,c,w,rep=init()
D=len(w)
ind=np.arange(len(G))
note('labelled',len(G),'orbits',D)
def E(i,j):return (G>>edgeid(i,j))&1
def Z(i):return S>>i&1
def M(i,j):return E(i,j)&(Z(i)==Z(j))
def lin(v):return np.bincount(c,weights=v,minlength=D)/w
def mat(r,sel=ind,v=1,n=None):
 if n is None:n=max(r)+1
 return sp.coo_matrix((v/w[c[sel]],(r,c[sel])),shape=(n,D)).tocsr()
def rooted(r,signed=True):
 if r==0:
  yield 0,ind;return
 h=((G&((1<<(r*(r-1)//2))-1))<<r) | ((S&((1<<r)-1)) if signed else 0)
 keys=np.unique(h)
 seen=set()
 for x in keys:
  if x in seen:continue
  g=int(x)>>r;s=int(x)&((1<<r)-1)
  for p in permutations(r):
   seen.add((permute(g,p)<<r)|pcolor(s,p))
  yield x,np.nonzero(h==x)[0]
def flags(root,extras,ids,flip=0,full=True):
 k=len(extras)
 v=0
 for r in root:
  for e in extras:v=2*v+E(r,e)[ids]
 for i,j in it.combinations(extras,2):v=2*v+E(i,j)[ids]
 if full:
  for e in extras:v=2*v+(Z(e)[ids]^flip)
 return v
def ff(r,extra,ids,flip=0,full=True):
 return np.minimum.reduce([flags(range(r),p,ids,flip,full) for p in it.permutations(extra)])
def gram(r,k,sel,weights=[1],full=True,cut=False):
 assert r+2*k<=N
 a=np.arange(r,r+k);b=a+k
 fl=[0,1] if r==0 and full else [0]
 i=np.concatenate([ff(r,a,sel,f,full) for f in fl])
 j=np.concatenate([ff(r,b,sel,f,full) for f in fl])
 vals,ij=np.unique(np.r_[i,j],return_inverse=True); n=len(vals)
 i,j=ij[:len(i)],ij[len(i):]
 for v in weights:
  if np.ndim(v)>0:v=np.tile(v[sel],len(fl))
  p=mat(n*i+j,np.tile(sel,len(fl)),v/len(fl),n*n)
  yield (n,vals,p)
p=lin(E(0,1));m=lin(M(0,1))
def locally(r,signed,weights):
 # use root with distinguished first vertex in all positions
 h=((G&((1<<(r*(r-1)//2))-1))<<r) | ((S&((1<<r)-1)) if signed else 0)
 keys,h=np.unique(h,return_inverse=True)
 a=keys>>r;b=keys&((1<<r)-1)
 rt=np.minimum.reduce([(permute(a,(0,)+q)<<r)|pcolor(b,(0,)+q) for q in it.permutations(range(1,r))])
 _,u=np.unique(rt,return_inverse=True)
 u=u[h]
 for v in weights:yield mat(u,v=v)
def boundrows(lo=.2486,hi=.3197,mm=.08,zz=None):
 if zz is None:zz=mm
 yield from locally(N-2,True,[E(4,5)-lo,hi-E(4,5)])
 if zz>mm:yield from locally(N-2,True,[M(4,5)-mm,zz-M(4,5)])
 yield from locally(N-1,True,[E(0,5)-2*M(0,5),.5-E(0,5),E(0,5)-2*mm])
 if zz>mm:yield from locally(N-1,False,[M(0,5)-mm,zz-M(0,5)])
def equals(mm=.08):
 yield from locally(N-1,False,[M(0,5)-mm])
 yield from locally(N-2,True,[M(4,5)-mm])
def psd(lo=.2486,hi=.3197,mm=.08):
 for r in (0,2,4):
  for root,ids in rooted(r):
   for n,u,a in gram(r,(N-r)//2,ids):
    yield 'core',n,u,a
 for r in (0,2):
  for root,ids in rooted(r):
   for n,u,a in gram(r,(N-r)//2-1,ids,[E(4,5)-lo,hi-E(4,5)]):
    yield 'p',n,u,a
 for r in (1,3):
  for root,ids in rooted(r):
   for x in range(r):
    for n,u,a in gram(r,(N-r-1)//2,ids,[E(x,5)-2*M(x,5),.5-E(x,5),E(x,5)-2*mm]):
     yield 'degree',n,u,a
def cuts():
 for r in (1,2,3,4):
  for root,ids in rooted(r):
   for n,u,a in gram(r,1,ids,[E(r,r+1)*(1-2*M(r,r+1))]):
    yield 'cut',n,u,a
if __name__=='__main__':
 from collections import Counter
 for rows in [equals(),boundrows(),psd(),cuts()]:
  e=list(rows)
  if not isinstance(e[0],tuple):print([v.shape for v in e])
  else:note(Counter((t,n) for t,n,u,a in e),sum(a.nnz for t,n,u,a in e))

