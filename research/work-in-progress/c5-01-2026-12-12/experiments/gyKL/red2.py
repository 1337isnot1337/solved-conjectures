from redist import *
from scipy.sparse import csr_matrix
@lru_cache(None)
def pred(n):
 X=mk(n)[0];Z=np.array(vals(n,n-1));U=mk(n-1)[0]
 h={tuple(x):j for j,x in enumerate(U)}
 f={tuple(x):j for j,x in enumerate(Z)}
 r=[];c=[];b=[]
 for j,x in enumerate(X):
  for i,y in enumerate(x):
   if y:
    z=x.copy();z[i]-=1
    r.append(f[tuple(z)]);c.append(j);b.append(y/n)
 D=csr_matrix((b,(r,c)),shape=(len(Z),len(X)))
 r=[];c=[];b=[]
 for j,x in enumerate(Z):
  for y in vals(n-1,int(x[0])):
   r.append(h[tuple(x[1:]+y)]);c.append(j)
   b.append(factorial(int(x[0]))/((n-1)**x[0]*np.prod([factorial(z) for z in y])))
 Q=csr_matrix((b,(r,c)),shape=(len(U),len(Z)))@D
 return Q
def flat(X,p):
 n=X.shape[1]
 v,h=mk(n)[2:];w,c=mk(n-1)[2:]
 m=p[h]/v[h];N=p@(p/v)
 z=pred(n)
 y=z@np.column_stack([p[reorder(n,i)] for i in range(n)])
 t=y[c]/w[c]/m; r=np.sum(y*y/w[:,None],0)/N
 return np.column_stack((r/t**2,t,r,r-t*t))
if __name__=='__main__':
 g=np.random.default_rng(58)
 for n in range(3,9):
  a=np.eye(n);b=a*(n-2)/(n-1);b[0,:]=b[:,0]=1/(n-1);b[0,0]=0
  print(n,'cycle',flat(*coeff((a+np.roll(a,1,0))/2))[0],'star',flat(*coeff(b))[:2],flush=True)
  best=999;rows=[]
  for k in range(270 if n<7 else 40):
   a=rds(n,g);q=flat(*coeff(a));y=q[:,0]
   rows.append((y.min(),y.mean(),y.max(),q[:,3].mean()))
   if y.max()<best:best=y.max();B=a
  print(n,np.min(rows,0),flush=True)
  if best<.999999:
   print(np.round(B,3),flat(*coeff(B)),flush=True)
