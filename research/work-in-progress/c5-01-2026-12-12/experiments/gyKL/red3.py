from redist import *
@lru_cache(None)
def parts(n):
 X=mk(n)[0];Z=np.array(vals(n,n-1));U=mk(n-1)[0]
 h={tuple(x):j for j,x in enumerate(U)}
 f={tuple(x):j for j,x in enumerate(X)}
 d=np.array([[f[tuple(z+e)] for e in np.eye(n,dtype=int)] for z in Z]); cts=Z+1
 r=[];c=[];b=[];a=[]
 for j,x in enumerate(Z):
  for y in vals(n-1,int(x[0])):
   r.append(h[tuple(x[1:]+y)]);c.append(j)
   b.append(factorial(int(x[0]))/np.prod([factorial(z) for z in y]))
   a.append(y)
 return d,cts,np.array(r),np.array(c),np.array(b),np.array(a)
def ren(X,p):
 n=X.shape[1]
 G=np.eye(n)+np.ones((n,n))-(X.T*p)@X
 v,h=mk(n)[2:];w,c=mk(n-1)[2:]
 m=p[h]/v[h];N=p@(p/v)
 d,cts,r,l,b,a=parts(n)
 out=[]
 for i in range(n):
  q=p[reorder(n,i)]
  jset=np.r_[i,np.delete(np.arange(n),i)]
  deriv=q[d]*cts
  o=[]
  for k,j in enumerate(jset):
   u=G[j,jset[1:]].clip(0)
   if u.sum()<1.e-12:u=np.ones(n-1)
   u/=u.sum()
   y=np.bincount(r,b*deriv[l,k]*(u**a).prod(1))
   z=y[c]/w[c]/m;v1=y@(y/w)/N
   o.append(v1/z**2)
  out.append(o)
 return np.array(out)
if __name__=='__main__':
 g=np.random.default_rng(141)
 for n in range(3,7):
  a=np.eye(n);b=a*(n-2)/(n-1);b[0,:]=b[:,0]=1/(n-1);b[0,0]=0
  print(n,'cycle',ren(*coeff((a+np.roll(a,1,0))/2))[0],'star',ren(*coeff(b))[:2],flush=True)
  best=999;rows=[]
  for k in range(12 if n<=6 else 4):
   a=rds(n,g);q=ren(*coeff(a));y=q[:,0]
   rows.append((q.min(),q.mean(),q.max(),y.max(),q[:,1:].max()))
   if q.max()<best:best=q.max();B=a
  print(n,np.min(rows,0),flush=True)
  if best<.999999:
   print(np.round(B,3),ren(*coeff(B)),flush=True)
