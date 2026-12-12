from base import np,note,tf,permute,sp,it,edgeid
from functools import cache
import os
from pathlib import Path
import pickle
N=6
K=4
def init():
 if Path('four.npz').exists():
  a=np.load('four.npz')
  return [a[k] for k in ('G','S','c','w','rep')]
 # canonical colour representatives using restricted growth strings
 g=tf(N)
 def labels(a,k):
  if len(a)==N:yield a;return
  for x in range(min(K,k+1)):
   yield from labels((*a,x),max(k,x+1))
 C=list(labels((),0))
 values={a:i for i,a in enumerate(C)}
 gs=[]
 for a in C:
  mask=sum(1<<edgeid(i,j) for i,j in it.combinations(range(N),2) if a[i]==a[j])
  gs.append(g[(g&mask)==0])
 A=np.concatenate(gs)
 m=np.repeat(np.arange(len(gs)),[len(q) for q in gs])
 ix=np.zeros((len(C),1<<15),np.int32)
 ix[m,A]=np.arange(len(A))
 ts=[]
 for i in range(N-1):
  p=list(range(N));p[i:i+2]=p[i:i+2][::-1]
  z=[]
  for a in C:
   d={}
   z.append(values[tuple(d.setdefault(a[j],len(d)) for j in p)])
  ts.append(ix[np.array(z)[m],permute(A,p)])
 a=np.arange(len(A),dtype=np.int32)
 for _ in range(N+1):
  b=a.copy()
  for z in ts:np.minimum(a,a[z],out=a)
  if np.array_equal(a,b):break
 else:raise ValueError()
 uq,v=np.unique(a,return_inverse=True)
 v=v.astype(np.int32)
 note('restricted',len(C),len(A),len(uq))
 gs2=[];ss=[];cc=[]
 for q in it.permutations(range(K)):
  code=np.array([sum(q[x]<<(2*i) for i,x in enumerate(col)) if list(q[max(col)+1:])==sorted(q[max(col)+1:]) else -1 for col in C])[m]
  ok=code>=0
  gs2.append(A[ok].astype(np.int16));ss.append(code[ok].astype(np.int16));cc.append(v[ok].astype(np.int16))
 G,S,c=map(np.concatenate,(gs2,ss,cc));w=np.bincount(c);rep=uq
 np.savez('four.npz',G=G,S=S,c=c,w=w,rep=rep)
 return G,S,c,w,rep
G,S,c,w,rep=init()
D=len(w);ind=np.arange(len(G),dtype=np.int32)
note('four',len(G),D)
def E(i,j,x=ind):
 return (G if x is ind else G[x])>>edgeid(i,j)&1
def Z(i,x=ind):return (S if x is ind else S[x])>>(2*i)&3
def lin(v):return np.bincount(c,weights=v,minlength=D)/w
def mat(r,sel=ind,v=1,n=None):
 if n is None:n=int(r.max())+1
 z=c[sel]
 return sp.coo_matrix((v/w[z],(r,z)),shape=(n,D)).tocsr()
p=lin(E(0,1))
def hcode(r):
 return (G.astype(np.int32)&((1<<(r*(r-1)//2))-1))<<(2*r) | S&((1<<(2*r))-1)
def rt(r,keys,dist=False):
 if r==0:return keys
 g=keys>>(2*r);t=keys&((1<<(2*r))-1)
 to=[]
 for i in range(1 if dist else 0,r-1):
  p=list(range(r));p[i:i+2]=p[i:i+2][::-1]
  z=sum(((t>>(2*j))&3)<<(2*k) for k,j in enumerate(p))
  to.append(np.searchsorted(keys,(permute(g,p)<<(2*r))|z))
 for i in range(3):
  q=np.arange(K);q[i:i+2]=q[i:i+2][::-1]
  z=sum(q[(t>>(2*j))&3]<<(2*j) for j in range(r))
  to.append(np.searchsorted(keys,(g<<(2*r))|z))
 y=keys.copy()
 for it0 in range(r+6):
  old=y.copy()
  for z in to:np.minimum(y,y[z],out=y)
  if np.array_equal(old,y):return y
 raise ValueError()
def rooted(r):
 if r==0:yield 0,ind;return
 h=hcode(r);sizes=np.bincount(h);edges=np.cumsum(sizes)
 keys=np.nonzero(sizes)[0]
 r0=rt(r,keys)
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
 p=it.permutations(ex);u=flags(r,next(p),x)
 for t in p:np.minimum(u,flags(r,t,x),out=u)
 return u
def gram(r,k,x,fun):
 a=ff(r,range(r,r+k),x);b=ff(r,range(r+k,r+2*k),x)
 vals=np.nonzero(np.bincount(a))[0]
 d=np.zeros(vals.max()+1,np.int32);d[vals]=np.arange(len(vals))
 n=len(vals);ij=d[a]*n+d[b];del a,b
 for v in fun(x):yield n,vals,mat(ij,x,v,n*n)
def local(r,fun,dist=False):
 h=hcode(r)
 keys,d=np.unique(h,return_inverse=True)
 u=rt(r,keys,dist)
 z=np.unique(u,return_inverse=True)[1][d].astype(np.int32)
 del h,d
 for v in fun():yield mat(z,v=v)
def link():
 import base
 g=base.G;h=G
 def c(g):
  s=permute(g,list(range(6)))
  a=np.nonzero(np.bincount(g))[0]
  m=np.minimum.reduce([permute(a,p) for p in it.permutations(range(6))])
  z=np.zeros(32768,np.int32);z[a]=np.unique(m,return_inverse=True)[1]
  return z[g]
 return base.mat(c(g)),mat(c(h))
def build(kind):
 if kind=='local':
  def loc():
   yield 1
   yield E(0,5)
   yield Z(0)==Z(5)
  yield list(local(5,loc,True))
  yield list(local(4,lambda:[1,E(4,5)]))
 elif kind=='core':
  for r in (0,2,4):
   for key,x in rooted(r):
    n,u,a=next(gram(r,(6-r)//2,x,lambda x:[1]))
    yield r,key,n,u,a
 elif kind=='cuts':
  for r in range(5):
   for key,x in rooted(r):
    (n,u,a),(_,_,b)=gram(r,1,x,lambda x:[E(r,r+1,x),1])
    yield r,key,n,u,a,b
 elif kind=='degree':
  for r in (1,3):
   for key,x in rooted(r):
    def fields(x):
     yield 1
     for j in range(r):yield E(j,5,x)
     for j in range(4):yield Z(5,x)==j
    it0=gram(r,(5-r)//2,x,fields);n,u,a=next(it0)
    yield r,key,n,u,a,[z for _,_,z in it0]
 elif kind=='p':
  for r in (0,2):
   for key,x in rooted(r):
    def cuts(x):
     yield 1
     e=E(4,5,x)
     yield e
     for a in range(1,4):
      yield e*(((Z(4,x)==0)|(Z(4,x)==a))==((Z(5,x)==0)|(Z(5,x)==a)))
    it0=gram(r,(4-r)//2,x,cuts);n,u,a=next(it0)
    yield r,key,n,u,a,[z for _,_,z in it0]
 elif kind=='link':yield link()
def get(kind):
 f=Path('four-'+kind)
 if f.exists():
  with open(f,'rb') as a:return pickle.load(a)
 note('build',kind)
 v=list(build(kind))
 with open(f,'wb') as a:pickle.dump(v,a,protocol=5)
 note(kind,len(v))
 return v
if __name__=='__main__':
 for k in ('cuts','core','local','p','degree','link'):
  q=get(k)
  if k=='core':note('core',max(n for r,key,n,u,a in q),sum(a.nnz for r,key,n,u,a in q))
  del q
