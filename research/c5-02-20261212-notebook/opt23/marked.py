from base import np,note,tf,permute,sp,it,edgeid
from functools import cache
from pathlib import Path
import pickle,os
N=int(os.environ.get('MN',6))
prefix='marked%d'%N
def init():
 f=Path(prefix+'.npz')
 if f.is_file():
  a=np.load(f)
  return [a[k] for k in ('G','S','c','w','rep')]
 g=tf(N).astype(np.int32)
 l=[];t=[]
 # colors 0 in I, 1/2 on D, swap last two
 C=list(it.product(range(3),repeat=N))
 for a in C:
  mask=sum(1<<edgeid(i,j) for i,j in it.combinations(range(N),2) if a[i]==a[j]==0)
  gs=g[(g&mask)==0]
  l.append(gs);t.append(np.full(len(gs),sum(x<<(2*i) for i,x in enumerate(a)),np.int16))
 G=np.concatenate(l);S=np.concatenate(t)
 del l,t
 note('labelled marked',len(G))
 z=np.arange(1<<(2*N))
 b=((z[:,None]>>np.arange(0,2*N,2))&3)
 ok=(b!=3).all(1)
 ri=np.zeros(len(z),np.int32)
 ri[ok]=np.arange(np.sum(ok))
 ii=np.zeros(1<<(N*(N-1)//2),np.int32);ii[g]=np.arange(len(g))
 key=ri[S]*len(g)+ii[G];ix=np.zeros(key.max()+1,np.int32);ix[key]=np.arange(len(key))
 A=np.arange(len(G),dtype=np.int32)
 swap=lambda x:np.where(x==0,0,3-x)
 ts=[]
 for i in range(N):
  p=list(range(N))
  if i<N-1:p[i],p[i+1]=i+1,i
  v=permute(g,p)
  code=(b[:,p] if i<N-1 else swap(b))@(1<<np.arange(0,2*N,2))
  ts.append(ix[ri[code[S]]*len(g)+ii[v[ii[G]]]])
 for k in range(N+1):
  old=A.copy()
  for u in ts:np.minimum(A,A[u],out=A)
  if np.array_equal(old,A):break
 else:raise ValueError()
 rep,c,w=np.unique(A,return_inverse=True,return_counts=True)
 c=c.astype(np.int32)
 np.savez(f,G=G,S=S,c=c,w=w,rep=rep)
 return G,S,c,w,rep
G,S,c,w,rep=init();D=len(w)
ind=np.arange(len(G),dtype=np.int32)
note('marked',N,len(G),D)
def E(i,j,x=ind):return ((G if x is ind else G[x])>>edgeid(i,j))&1
def Z(i,x=ind):return ((S if x is ind else S[x])>>(2*i))&3
def I(i,x=ind):return Z(i,x)==0
def F(i,j,x=ind):return E(i,j,x)*((Z(i,x)==Z(j,x))&(~I(i,x)))
def lin(v):return np.bincount(c,weights=v,minlength=D)/w
def mat(r,sel=ind,v=1,n=None):
 if n is None:n=int(r.max())+1
 z=c[sel]
 return sp.coo_matrix((v/w[z],(r,z)),shape=(n,D)).tocsr()
p=lin(E(0,1));alpha=lin(I(0));mono=lin(F(0,1))
def hcode(r,hide=False):
 h=(G&((1<<(r*(r-1)//2))-1))<<(2*r)
 u=S&((1<<(2*r))-1)
 if hide:u=(u&0x5555)|((u&0x2aaa)>>1)
 return h|u
def rt(r,keys,dist=False,hide=False):
 if r==0:return keys
 g=keys>>(2*r);t=keys&((1<<(2*r))-1)
 to=[]
 for i in range(1 if dist else 0,r-1):
  p=list(range(r));p[i:i+2]=p[i:i+2][::-1]
  z=sum(((t>>(2*j))&3)<<(2*k) for k,j in enumerate(p))
  to.append(np.searchsorted(keys,(permute(g,p)<<(2*r))|z))
 if not hide:
  q=np.array([0,2,1]);z=sum(q[(t>>(2*j))&3]<<(2*j) for j in range(r))
  to.append(np.searchsorted(keys,(g<<(2*r))|z))
 y=keys.copy()
 for it0 in range(r+3):
  old=y.copy()
  for z in to:np.minimum(y,y[z],out=y)
  if np.array_equal(old,y):return y
 raise ValueError()
def rooted(r,hide=False):
 if r==0:yield 0,ind;return
 h=hcode(r,hide);sizes=np.bincount(h);edges=np.cumsum(sizes)
 keys=np.nonzero(sizes)[0]
 r0=rt(r,keys,False,hide)
 idx=np.argsort(h,kind='stable').astype(np.int32)
 for key in keys[keys==r0]:yield int(key),idx[edges[key]-sizes[key]:edges[key]]
def flags(r,ex,x):
 z=np.zeros(len(x),np.int32)
 for i in range(r):
  for j in ex:z=2*z+E(i,j,x)
 for i,j in it.combinations(ex,2):z=2*z+E(i,j,x)
 for j in ex:z=4*z+Z(j,x)
 return z
def ff(r,ex,x):
 p0=it.permutations(ex);u=flags(r,next(p0),x)
 for t in p0:np.minimum(u,flags(r,t,x),out=u)
 return u
def gram(r,k,x,fun):
 a=ff(r,range(r,r+k),x);b=ff(r,range(r+k,r+2*k),x)
 vals=np.nonzero(np.bincount(a))[0]
 d=np.zeros(vals.max()+1,np.int32);d[vals]=np.arange(len(vals))
 n=len(vals);ij=d[a]*n+d[b];del a,b
 for v in fun(x):yield n,vals,mat(ij,x,v,n*n)
def local(r,fun,dist=False,hide=False):
 h=hcode(r,hide)
 keys,d=np.unique(h,return_inverse=True)
 u=rt(r,keys,dist,hide)
 z=np.unique(u,return_inverse=True)[1][d].astype(np.int32)
 del h,d
 for v in fun():yield mat(z,v=v)
def build(kind):
 if kind=='local':
  def loc():
   yield 1;yield E(0,N-1);yield I(N-1)
   yield F(0,N-1);yield E(0,N-1)*I(N-1)
   yield I(0)
  def basal():
   yield 1;yield E(N-2,N-1)
   yield E(N-2,N-1)*(~I(N-2))*(~I(N-1))
   yield I(N-2)
  def expected():
   yield 1;yield F(N-2,N-1);yield I(N-2)
  yield list(local(N-1,loc,True))
  yield list(local(N-2,basal))
  yield list(local(N-2,expected,False,True))
  yield list(local(N-1,loc,True,True))
 elif kind=='core':
  for r in range(N%2,N-1,2):
   for key,x in rooted(r):
    n,u,a=next(gram(r,(N-r)//2,x,lambda x:[1]))
    yield r,key,n,u,a
 elif kind=='cuts':
  for r in range(N-1):
   for key,x in rooted(r):
    (n,u,a),(_,_,b)=gram(r,1,x,lambda x:[E(r,r+1,x),1])
    yield r,key,n,u,a,b
 elif kind=='degree':
  for r in range((N-1)%2,N-2,2):
   for key,x in rooted(r):
    def fields(x):
     yield 1
     yield I(N-1,x)
     for j in range(r):
      yield E(j,N-1,x)
      yield F(j,N-1,x)
    it0=gram(r,(N-r-1)//2,x,fields);n,u,a=next(it0)
    yield r,key,n,u,a,[z for _,_,z in it0]
 elif kind=='p':
  for r in range(N%2,N-3,2):
   for key,x in rooted(r):
    def cuts(x):
     yield 1
     e=E(N-2,N-1,x)
     yield e
     yield e*(~I(N-2,x))*(~I(N-1,x))
    it0=gram(r,(N-r-2)//2,x,cuts);n,u,a=next(it0)
    yield r,key,n,u,a,[z for _,_,z in it0]
 elif kind=='station':
  for r in (1,3):
   for key,x in rooted(r,True):
    if key%4==0:continue
    # unsigned features at distinct vertices, single degree
    k=(N-1-r)//2
    u,v=range(r,r+k),range(r+k,r+2*k)
    def flags(ex):
     z=np.zeros(len(x),np.int32)
     for i in range(r):
      for j in ex:z=2*z+E(i,j,x)
     for i,j in it.combinations(ex,2):z=2*z+E(i,j,x)
     for j in ex:z=2*z+I(j,x)
     return z
    i,j=flags(u),flags(v)
    vals=np.unique(i);n=len(vals)
    d=np.zeros(vals.max()+1,np.int32);d[vals]=np.arange(len(vals))
    ij=d[i]*n+d[j]
    # root colors must be hidden here
    yield r,key,n,vals,[mat(ij,x,z,n*n) for z in (1,F(0,N-1,x),E(0,N-1,x)*I(N-1,x))]
def get(kind):
 f=Path(prefix+'-'+kind)
 if f.exists():
  with open(f,'rb') as a:return pickle.load(a)
 note('build',kind)
 v=list(build(kind))
 with open(f,'wb') as a:pickle.dump(v,a,protocol=5)
 note(kind,len(v))
 return v
if __name__=='__main__':
 for k in ('local','core','cuts','p','degree','station'):
  q=get(k)
  if k=='core':note('core',max(n for r,key,n,u,a in q),sum(a.nnz for r,key,n,u,a in q))
  if k=='local':note('local',[y[0].shape for y in q])
  del q
