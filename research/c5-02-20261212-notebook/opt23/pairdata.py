import base as single
from base import np,it,sp,tf,edgeid,permute,pcolor,note,permutations
from collections import defaultdict
import os
n=int(os.getenv('DN','5'))
def make():
 a=tf(n);s=np.arange(0,1<<n,2)
 dims=(len(a),len(s),len(s))
 ids=np.arange(np.prod(dims),dtype=np.int32).reshape(dims)
 np.minimum(ids,ids.swapaxes(1,2),out=ids)
 ai=np.zeros(1<<int(n*(n-1)//2),np.int32);ai[a]=np.arange(len(a))
 trans=[]
 for i in range(n-1):
  p=list(range(n));p[i],p[i+1]=i+1,i
  v=pcolor(s,p)//2
  trans.append((ai[permute(a,p)][:,None,None],v[None,:,None],v[None,None,:]))
 for i in range(n*n+2):
  old=ids.copy()
  for z in trans:
   np.minimum(ids,ids[z],out=ids)
  if np.array_equal(old,ids):break
 else:raise ValueError()
 q,c,w=np.unique(ids.ravel(),return_inverse=True,return_counts=True)
 a=a.astype(np.int32);s=s.astype(np.int32)
 return np.repeat(a,len(s)**2),np.tile(np.repeat(s,len(s)),len(a)),np.tile(s,len(a)*len(s)),c.ravel().astype(np.int32),w,q
G,F,T,c,w,rep=make()
D=len(w);I=np.arange(len(c),dtype=np.int32)
note('pair',n,len(c),D)
def adj(i,j):return G>>edgeid(i,j)&1
def Z(i,f=F):return f>>i&1
def mis(i,j,f=F):return adj(i,j)&(Z(i,f)==Z(j,f))
def symkey(g,a,b,r,distinguished=False,flip=True):
 def pp():
  for p in permutations(r):
   if distinguished and p[0]!=0:continue
   u=permute(g,p)
   x,y=[pcolor(c,p) if r else a*0 for c in (a,b)]
   if flip:x,y=np.minimum(x,y),np.maximum(x,y)
   yield ((np.asarray(u,dtype=np.int64)<<r|x)<<r)|y
 itp=pp();res=next(itp)
 for y in itp:res=np.minimum(res,y)
 return res
def labels(r,X=I):
 h=G[X]&((1<<(r*(r-1)//2))-1)
 return h,F[X]&((1<<r)-1),T[X]&((1<<r)-1)
def code(r,X=I):
 h,a,b=labels(r,X)
 return ((h<<r)|a)<<r|b
def groups(h):
 j=np.argsort(h)
 z=np.nonzero(np.diff(h[j]))[0]+1
 return [(h[u[0]],u) for u in np.split(j,z)]
def canonical(h):
 return np.unique(h,return_inverse=True)[1].ravel()
def rr(r,dist=False,onlyf=False):
 h,a,b=labels(r)
 vals,j=np.unique(code(r),return_index=True)
 h,a,b=h[j],a[j],b[j]
 z=symkey(h,a,0*b if onlyf else b,r,dist,False if onlyf or dist else True)
 return canonical(z)[np.searchsorted(vals,code(r))]
def matrix(d,sel=I,values=None,k=None):
 if k is None:k=int(d.max())+1
 cv=c[sel]
 x=1./w[cv] if values is None else values/w[cv]
 return sp.coo_matrix((x,(d,cv)),(k,D)).tocsr()
def factor(X,r,ex,tag):
 y=0
 for a in range(r):
  for b in ex:y=y*2+adj(a,b)[X]
 for a,b in it.combinations(ex,2):y=y*2+adj(a,b)[X]
 for f in tag:
  for b in ex:y=y*2+Z(b,f[X])
 return y
def fmin(X,r,ex,tag=(F,T)):
 return np.minimum.reduce([factor(X,r,p,tag) for p in it.permutations(ex)])
def ukey(X,n):return G[X]&((1<<(n*(n-1)//2))-1)
def rooted(r,mode=2):
 h,a,b=labels(r)
 key=h if mode==0 else ((h<<r|a) if mode==1 else code(r))
 gs=groups(key);j=np.array([x[0] for _,x in gs])
 u,v=a[j]*(mode>=1),b[j]*(mode>=2)
 ok=symkey(h[j],u,v,r,False,mode==2)==((h[j].astype(np.int64)<<r|u)<<r|v)
 for i in np.nonzero(ok)[0]:yield gs[i]
def marginal(r):
 assert r<=5
 g,a,b=labels(r)
 k=rr(r,False,True)
 S=single.S&((1<<r)-1);G0=single.G&((1<<(r*(r-1)//2))-1)
 val,t=np.unique((G0<<r)|S,return_index=True)
 h=symkey(G0[t],S[t],S[t]*0,r,False,False)[np.searchsorted(val,(G0<<r)|S)]
 k=canonical(k); h=canonical(h)
 assert h.max()==k.max()
 return sp.hstack([single.mat(h),-matrix(k)]).tocsr()
def eq(p=.29,mm=.08,reg=False):
 k=rr(n-2)
 if p:yield matrix(k,values=adj(n-2,n-1)-p)
 yield matrix(k,values=mis(n-2,n-1)-mm)
 k=rr(n-1,True,True)
 yield matrix(k,values=mis(0,n-1,T)-mm)
 if reg:yield matrix(rr(n-1,True),values=adj(0,n-1)-p)
def overlap(x,y,mm=.08):
 a=(Z(x)^Z(x,T)); b=Z(y)^Z(y,T)
 return (1.-a)*(1.-b)*(mm-mis(x,y))
def inequalities(mm=.08):
 k=rr(n-1,True)
 for y in (adj(0,n-1)-2*mis(0,n-1),.5-adj(0,n-1),adj(0,n-1)-2*mm):yield matrix(k,values=y)
 for i,j in [(n-2,n-1)]:
  yield matrix(rr(i,True),values=overlap(i,j,mm))
  for sign in [1,-1]:
   b=(1-(Z(i)^Z(i,T)))*(1-(Z(j)^Z(j,T)))
   yield matrix(rr(i,True),values=(1-b)*(adj(i,j)-2*mm))
def block(x,y,X,v=None):
 vals=np.unique(np.r_[x,y])
 k=len(vals)
 return k,vals,matrix(k*np.searchsorted(vals,x)+np.searchsorted(vals,y),X,v,k*k)
def psd(mm=.08):
 for r in range(1,n,2):
  a=(n-r)//2
  if a<1:continue
  for key,X in rooted(r):
   x=fmin(X,r,range(r,r+a)); y=fmin(X,r,range(r+a,r+2*a))
   yield 'base',*block(x,y,X)
 # Additional root weights of one spare
 for r in range(1,n-2):
  a=(n-r-1)//2
  if a<=0:continue
  for key,X in rooted(r):
   x=fmin(X,r,range(r,r+a));y=fmin(X,r,range(r+a,r+2*a))
   for i in range(r):
    for z in [adj(i,n-1)-2*mis(i,n-1),.5-adj(i,n-1),adj(i,n-1)-2*mm]:
     yield 'degree',*block(x,y,X,z[X])
 # joint cut distributions on every rooted graph, covariance by common flags
 for r in range(2,n+1):
  for key,X in rooted(r,mode=0):
   a=F[X]&((1<<r)-1);b=T[X]&((1<<r)-1)
   yield 'rep',*block(a,b,X)
   if r+2<=n:
    x=fmin(X,r,[r],(F,))<<r|a
    y=fmin(X,r,[r+1],(T,))<<r|b
    z=fmin(X,r,[r+1],(F,))<<r|a
    t,k,m=block(x,y,X)
    yield 'repex',t,k,m
    yield 'covex',t,k,block(x,z,X)[2]-m
def cuts(mm=.08):
 for r in range(1,n-1):
  for key,X in rooted(r):
   x=fmin(X,r,[r]);y=fmin(X,r,[r+1])
   k,u,a=block(x,y,X,adj(r,r+1)[X])
   _,_,b=block(x,y,X,(2*mm-adj(r,r+1))[X])
   yield r,key,k,u,a,b
if __name__=='__main__':
 for r in range(1,n+1):note(r,len(list(rooted(r))),len(list(rooted(r,0))))
 for A in eq():note('eq',A.shape)
 if n==5:note('marginal',marginal(5).shape)
 B=list(psd())
 note('pos',len(B),sum(k*k for _,k,u,_ in B),sum(M.nnz for _,_,_,M in B))

