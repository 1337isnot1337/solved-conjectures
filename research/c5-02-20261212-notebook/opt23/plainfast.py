from base import np,it,sp,T,note,edgeid,permutations,permute,tf
import base as s
import os
from pathlib import Path
N=int(os.getenv('PLAIN_SIZE',8))
def trep(n):
 import pynauty as na
 if n==1:return [0]
 kinds={}
 for g in trep(n-1):
  adj={i:[j for j in range(n-1) if j!=i and g>>edgeid(i,j)&1] for i in range(n-1)}
  for mask in range(1<<(n-1)):
   if any(mask>>i&1 and mask>>j&1 for i,l in adj.items() for j in l):continue
   adj[n-1]=[i for i in range(n-1) if mask>>i&1]
   a=na.Graph(n,adjacency_dict=adj)
   kinds[na.certificate(a)]=g+(mask<<edgeid(0,n-1))
 return sorted(kinds.values())
def init(n):
 prefix='pl'+str(n)
 if Path(prefix+'.npz').exists():
  d=np.load(prefix+'.npz')
  return [d[a] for a in ('G','c','w','rep')]
 rep=np.array(trep(n),np.int32)
 note('unlab',n,len(rep))
 q=list(permutations(n))
 P=np.array(q,dtype=np.int16).T
 vals=[]
 for j in range(1,n):
  for i in range(j):
   a,b=np.minimum(P[i],P[j]),np.maximum(P[i],P[j])
   vals.append(1<<((b.astype(np.int32)*(b-1))//2+a))
 allg=[]
 for u in rep:
  v=sum(x for i,x in enumerate(vals) if u>>i&1)
  allg.append(np.unique(v).astype(np.int32).ravel())
 w=np.array([len(a) for a in allg])
 G=np.concatenate(allg)
 c=np.repeat(np.arange(len(w),dtype=np.int16),w)
 np.savez(prefix,G=G,c=c,w=w,rep=rep)
 return G,c,w,rep
G,c,w,rep=init(N);D=len(w)
note('plain',N,len(G),D)
I=np.arange(len(G),dtype=np.int32)
def E(i,j,g=G):return (g>>edgeid(i,j))&1
def lin(v):return np.bincount(c,weights=v,minlength=D)/w
p=lin(E(0,1))
def mat(r,sel=I,v=1,n=None):
 if n is None:n=int(r.max())+1
 a=c[sel]
 return sp.coo_matrix((v/w[a],(r,a)),shape=(n,D)).tocsr()
def hh(r,g=G):return g&((1<<((r*(r-1))//2))-1)
def canonical(r,g,dist=False):
 h=hh(r,g)
 if r<=2:return h
 # values include every relabelling of a triangle-free r-graph
 b=1<<edgeid(0,r)
 ix=np.zeros(b,dtype=np.int32)
 ix[h]=np.arange(len(h),dtype=np.int32)
 swaps=[]
 for i in range(int(dist),r-1):
  p=list(range(r));p[i:i+2]=p[i:i+2][::-1]
  swaps.append(ix[permute(h,p)])
 x=h.copy()
 for t in range(r+1):
  y=x.copy()
  for s0 in swaps:np.minimum(x,x[s0],out=x)
  if np.array_equal(y,x):return x
 raise ValueError()
def locally(r,values,dist=False):
 a=hh(r)
 d=np.bincount(a)
 t=np.nonzero(d)[0]
 b=canonical(r,t,dist)
 keys,z0=np.unique(b,return_inverse=True)
 z=np.zeros(len(d),np.int32)
 z[t]=z0
 z=z[a]
 for v in values:yield mat(z,v=v)
def link(r=6):
 a=hh(r,s.G)
 keys,z=np.unique(a,return_inverse=True)
 t=canonical(r,keys)
 k,d=np.unique(t,return_inverse=True)
 return s.mat(d[z]), next(locally(r,[1]))
def rooted(r):
 if r==0:yield 0,I;return
 a=hh(r)
 v=np.nonzero(np.bincount(a))[0]
 ids=v[v==canonical(r,v)]
 ix=np.argsort(a,kind='stable').astype(np.int32)
 b=a[ix]
 for key in ids:
  yield int(key),ix[np.searchsorted(b,key):np.searchsorted(b,key,'right')]
def flags(r,ex,g):
 u=0
 for a in range(r):
  for b in ex:u=2*u+E(a,b,g)
 for a,b in it.combinations(ex,2):u=2*u+E(a,b,g)
 return u
def ff(r,ex,g):
 if len(ex)==1:return flags(r,ex,g)
 x=flags(r,ex,g)
 # permute the packed extra bits via a lookup
 k=len(ex)
 d=k*r+k*(k-1)//2
 seq=[(a,r+b) for a in range(r) for b in range(k)]+[(r+a,r+b) for a,b in it.combinations(range(k),2)]
 idx={e:d-1-i for i,e in enumerate(seq)}
 v=np.arange(1<<d,dtype=np.int32)
 t=v.copy()
 for p in it.permutations(range(r,r+k)):
  a=[*range(r),*p]
  z=sum(((v>>idx[tuple(sorted((a[i],a[j])))])&1)<<idx[i,j] for i,j in seq)
  np.minimum(t,z,out=t)
 return t[x]
def gram(r,k,sel,vfunc):
 a=range(r,r+k);b=range(r+k,r+2*k)
 g=G[sel]
 i=ff(r,a,g);j=ff(r,b,g)
 vals=np.nonzero(np.bincount(i))[0]
 z=np.zeros(int(vals.max())+1,np.int32);z[vals]=np.arange(len(vals))
 n=len(vals);ij=z[i]*n+z[j];del i,j
 for v in vfunc(g):yield n,vals,mat(ij,sel,v,n*n)
def psd(lo,hi,mm=.08,fixed=0,reg=False,degree=True):
 for r in (0,2,4,6):
  for key,sel in rooted(r):
   for n,u,a in gram(r,(N-r)//2,sel,lambda g:[1]):
    yield ('core',r,key),n,u,a
   if r<=4 and not fixed:
    for t,(n,u,a) in enumerate(gram(r,(N-r)//2-1,sel,lambda g:[E(N-2,N-1,g)-lo,hi-E(N-2,N-1,g)])):
     yield ('p',r,key,t),n,u,a
 if not reg and degree:
  for r in (1,3,5):
   for key,sel in rooted(r):
    def dfunc(g):
     for j in range(r):
      yield E(j,N-1,g)-2*mm
      yield .5-E(j,N-1,g)
    for t,(n,u,a) in enumerate(gram(r,(N-r-1)//2,sel,dfunc)):
     yield ('deg',r,key,t),n,u,a
def cb(mm=.08):
 for r in (1,2,3,4,5,6):
  for key,sel in rooted(r):
   (n,u,a),(_,_,b)=gram(r,1,sel,lambda g:[E(r,r+1,g),2*mm-E(r,r+1,g)])
   yield r,key,n,u,a,b
def upper(mm=.08,lo=.16,hi=.32,fixed=0,reg=False):
 if not fixed:yield from locally(N-2,[E(N-2,N-1)-lo,hi-E(N-2,N-1)])
 if not reg:
  yield from locally(N-1,[E(0,N-1)-2*mm,.5-E(0,N-1)],True)
if __name__=='__main__':
 note('counts',np.sum(w),w.min(),w.max())
 import collections
 for t in range(5,7):note(t,len(list(rooted(t))))
 note('link',list(a.shape for a in link()))
 for mode in [True,False]:
  total=collections.Counter()
  for t,n,u,a in psd(.16,.32,fixed=.29,reg=mode):
   total[t[:2]]+=a.nnz
  note('gram',mode,total)
 a=list(cb())
 note('cuts',len(a),sum(z[4].nnz+z[5].nnz for z in a))
