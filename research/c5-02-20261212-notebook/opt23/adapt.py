from plcache import *
import scipy.linalg as la
import sys
def patterns(r,key,ids):
 g=G[ids]
 X=flags(r,[r],g)
 vals=np.unique(X)
 n=len(vals)
 rid=np.searchsorted(vals,X)
 t=X.copy()
 for i in range(1,min(4,7-r)+1):
  sel=(t!=0)&(E(r,r+i,g)>0)
  if not np.any(sel):break
  t[~sel]=0
  h=g[sel]
  code=rid[sel]
  for j in range(1,i+1):
   code=code*n+np.searchsorted(vals,flags(r,[r+j],h))
  yield i,n,vals,mat(code,ids[sel],n=n**(i+1))
def cache():
 f=Path('adaptdb')
 if not f.exists():
  A={}
  for r in range(1,5):
   for key,ids in rooted(r):
    a=list(patterns(r,key,ids))
    A[(r,key)]={i:q for i,n,vals,q in a}
    note('root',r,key,len(ids),len(a))
  with open(f,'wb') as p:pickle.dump(A,p,protocol=5)
 with open(f,'rb') as p:return pickle.load(p)
def intersect(vals):
 # all maximal pairwise intersecting subsets
 z=np.nonzero(vals)[0]
 def bron(R,P,X):
  if not P and not X:yield tuple(sorted(R));return
  while P:
   i=P.pop()
   yield from bron(R+[i],{j for j in P if vals[i]&vals[j]},{j for j in X if vals[i]&vals[j]})
   X.add(i)
 yield from bron([],set(map(int,z)),set())
def subsets(vals):
 n=len(vals)
 for v in intersect(vals):
  u=np.setdiff1d(np.arange(n),v)
  W=np.zeros((1<<(len(u)-1),n))
  W[:,u]=1.-2.*((np.arange(len(W))[:,None]>>np.arange(len(u))[None,:])&1)
  yield np.array(v),W
def init():
 db=cache()
 for r,key,n,u,a,b in get('cuts'):
  if r>4:continue
  mm=db[(r,key)]
  yield r,key,n,u,a,b,mm,list(subsets(u))
def moments(T,t,n,U,k):
 if k==1:return U@T[t]
 if k==2:return np.einsum('ai,ij,aj->a',U,T[t],U,optimize=True)
 q=U[:,:,None]*U[:,None,:]
 d=q.reshape(len(U),-1)
 P=T[t].reshape(n*n,-1)
 return ((d@P)*(d if k==4 else U)).sum(1)
def separate(ctx,x,cap=.5,verbose=False):
 for r,key,n,u,a,b,M,sub in ctx:
  d=np.asarray((a@x)).reshape(n,n)
  b0=(b@x).sum()
  vals={k:(y@x).reshape(*[n]*(k+1)) for k,y in M.items()}
  minv=1.
  G0=d.sum()
  if G0<=0:continue
  for I,U in sub:
   value=.5*(((U@d)*U).sum(1)-b0)
   pay=[]
   for t in I:
    a1=U@d[t]
    a2=moments(vals[2],t,n,U,2)
    costs=[a1,-a1,a2/cap]
    if 4 in vals:
     a4=moments(vals[4],t,n,U,4)
     theta=np.clip(np.sqrt(np.maximum(a2,0.)/np.maximum(a4,1.e-15)),0.,100.)
     costs.append(1.5*theta*a2-.5*theta**3*a4)
    pay.append((np.argmax(costs,axis=0),theta if 4 in vals else None))
    value-=np.max(costs,axis=0)
   minv=min(minv,value.min())
   for k in np.argsort(value)[:5]:
    if value[k]>=-1.e-12:break
    h=U[k]
    row=.5*(np.outer(h,h).ravel()@(a)-np.array(b.sum(axis=0)).ravel())
    for t,(z,theta) in zip(I,pay):
     if z[k]<2:
      row-=(1.-2.*z[k])*(h@a[t*n:t*n+n])
      continue
     H=np.outer(h,h).ravel()
     mc=1./cap if z[k]==2 else 1.5*theta[k]
     row-=mc*(H@M[2][t*n*n:(t+1)*n*n])
     if z[k]==3:
      row+=.5*theta[k]**3*(np.outer(H,H).ravel()@M[4][t*n**4:(t+1)*n**4])
    assert abs(value[k]-row@x)<1.e-10
    yield row,(r,key,I,U[k],value[k])
  if verbose:note('profile',r,key,n,len(sub),'gap',round(minv,10),'rate',round(minv/G0,7))
if __name__=='__main__':
 ctx=list(init())
 x=np.load(sys.argv[1])[-D:]
 bad=list(separate(ctx,x,float(sys.argv[2]),True))
 note('violations',len(bad),sorted([(t[-1],*t[:2]) for _,t in bad])[:6])
