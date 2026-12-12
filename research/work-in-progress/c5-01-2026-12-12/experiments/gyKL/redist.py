from hessian import *
@lru_cache(None)
def expand(n):
 X,_,v,h=mk(n);W=mk(n-1)[0];r=X[:,0]>=1;ids=np.nonzero(r)[0]
 Y=X[r,:]
 mat=(W[:,None,:]-Y[None,:,1:])
 j,k=np.nonzero((mat>=0).all(2));U=mat[j,k]
 f=np.array([factorial(i) for i in range(n+1)])
 t=f[Y[k,0]]/f[U].prod(1)
 return j,ids[k],U,t
def red(X,p):
 n=X.shape[1]
 G=np.eye(n)+np.ones((n,n))-(X.T*p)@X
 v,h=mk(n)[2:];w,c=mk(n-1)[2:]
 m=p[h]/v[h];N=p@(p/v)
 u,l,Z,t=expand(n)
 ratios=[]
 for i in range(n):
  a=np.r_[i,np.delete(np.arange(n),i)]
  vals1=G[i,a[1:]].clip(0)
  if vals1.sum()<1.e-10:vals1=np.ones(n-1)
  vals1/=vals1.sum()
  from collections import defaultdict
  q=p[reorder(n,i)]
  y=np.bincount(u,t*q[l]*(vals1**Z).prod(1))
  b=y[c]/w[c]
  r=y@(y/w)/N
  ratios.append((r/(b/m)**2,b/m,r,r-(b/m)**2))
 return np.array(ratios)
@lru_cache(None)
def reorder(n,i):
 X=mk(n)[0]
 a=np.r_[i,np.delete(np.arange(n),i)]
 f={tuple(z):k for k,z in enumerate(X[:,a])}
 return np.array([f[tuple(z)] for z in X])
if __name__=='__main__':
 g=np.random.default_rng(95)
 for n in range(3,9):
  a=np.eye(n)
  matrices=[(a+np.roll(a,1,0))/2]
  b=a*(n-2)/(n-1);b[0,:]=b[:,0]=1/(n-1);b[0,0]=0;matrices.append(b)
  print(n,'cycle',red(*coeff(matrices[0]))[0],'star',red(*coeff(b))[:2],flush=True)
  best=999;rows=[]
  for k in range(150 if n<7 else 35):
   a=rds(n,g);q=red(*coeff(a));y=q[:,0]
   rows.append((y.min(),y.mean(),y.max(),q[:,3].mean()))
   if y.max()<best:best=y.max();B=a
  print(n,np.min(rows,0),flush=True)
  if best<.999999:
   print(np.round(B,3),red(*coeff(B)),flush=True)
