from models import *
from numpy.polynomial import polynomial as P
def coeff(a):
 m,n=a.shape; K=m+n+1;d=np.zeros((K,2**n));d[0,0]=1
 c=a.sum(0)
 for i in range(m):
  v=d.copy()
  d[1:]-=v[:-1]*a[i].sum()
  for j,J in enumerate(masks(n)):d[1:,J+(1<<j)]+=v[:-1,J]*a[i,j]
 for j,J in enumerate(masks(n)):d[1:,J]-=d[:-1,J]*c[j]
 return d.sum(1)
def inv(a):
 r=coeff(a)
 return np.roots(r)
if __name__=='__main__':
 g=np.random.default_rng(1)
 for n in range(1,8):
  t,r,angle=0,0,0
  for i in range(250):
   a=g.normal(size=(n,n));a/=np.linalg.norm(a)
   if i%2==1:a=abs(a)
   w=inv(a)
   val=max(abs(w));ang=max(abs(w.real/(abs(w)+1e-15)))
   if t<val:t=val;A=a
   if angle<ang:angle=ang
   r=max(r,max(abs(w.real)))
  print(n,t,angle,r,flush=True)
  if n<=3:print(A,inv(A))
 for aa in [np.array([[-.442,.507],[.507,.54]]),np.array([[1,-1],[-1,1]])/2]:
  print(aa,inv(aa),fg(aa)[0])
