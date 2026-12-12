from covh import *
from nocat import trans
def vec(t,j,p):
 return 1. if p=='U' else float(j==0) if p=='E' else 1-2*j/t
@cache
def atom(n,h,typ,a,b,l):
 if b<a:return atom(n,h,typ,b,a,l).transpose(0,2,1)
 tp,R=kernels(n)
 ids=[tp.index(t)for t in typ];t=(n-h)//3
 v=np.zeros((len(ids),t+1,t+1))
 for k,((r,s),coeff,u)in cells(n,h,a,b,l).items():
  x=R[k][ids]if k in R else 0.
  v[:,r,s]+=n*coeff*((n-1)*x+u)
 return v
@cache
def common(n,h,typ):
 tp,g,mu,C,M=compute(n,h);I=np.array([tp.index(z)for z in typ])
 return g,mu,C[I],{x:y[I]for x,y in M.items()}
@cache
def obs(n,h,typ,a,b,p,q):
 if a>b:return obs(n,h,typ,b,a,q,p)
 if p==q=='U':
  m=common(n,h,typ)[3];v=np.stack([m[a,b,i]for i in range(a+1)])
 else:
  t=(n-h)//3
  x=np.array([vec(t,i,p)for i in range(t+1)]);y=np.array([vec(t,i,q)for i in range(t+1)])
  v=np.stack([x@atom(n,h,typ,a,b,l)@y for l in range(a+1)])
 return trans(h,a,b)[1]@v
def zker(h,typ,raw,r,n=39,moments=None):
 g,mu,C,M=common(n,h,typ);t=(n-h)//3
 if r:return np.array([[obs(n,h,typ,a,b,p,q)[r]for b,q in raw]for a,p in raw])
 if moments is None:moments=np.array([[vec(t,j,p) if a==b else 0. for b,j in g]for a,p in raw if a])
 means=moments@mu;F=np.vstack([np.zeros(len(g)),moments]);w=np.r_[1.,means]
 G=F@C[:,:,:t]+np.outer(w,mu[:t]);V=C[:,:t,:t]+np.outer(mu[:t],mu[:t])
 R=np.linalg.solve(V[0],G[0].T).T
 K=F@C@F.T+np.outer(w,w)
 T=G@R.T
 return (K-T-T.transpose(0,2,1)+R@V@R.T).transpose(1,2,0)

