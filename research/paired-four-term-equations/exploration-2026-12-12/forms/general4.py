import numpy as np
from scipy.sparse.linalg import LinearOperator,eigsh
from math import gcd
def weight(q,a,b):
 x=np.arange(q)/q
 aa=np.sin((np.arange(q)*a%q)*np.pi/q)**2
 bb=np.sin((np.arange(q)*b%q)*np.pi/q)**2
 y=np.sqrt(aa*bb/((aa+bb)*a*b*np.sin(np.pi*x)**2+1e-100))
 return y
def cyc(a,b,q):
 idx=np.arange(q);ia=(idx*a)%q;ib=(idx*b)%q
 w=weight(q,a,b)
 def mult(x):
  u=x*w
  r=np.bincount(ia,weights=u,minlength=q)
  p=np.bincount(ib,weights=u,minlength=q)
  return 2*w*(r[ib]+p[ia])
 e,v=eigsh(LinearOperator((q,q),matvec=mult,dtype=float),k=1,which='LA',tol=.0002)
 return e[0]
def grid(a,b,n=10000,it=75):
 # midpoints. map p on frequencies theta to the vectors of normalized fibre sums over a and b
 n=min(n,200000//b)
 # discretize domain with a*b*m intervals, push to a*m and b*m grids, expand blocks
 m=max(4,n//(a*b)); q=m*a*b
 def h(k):
  return np.sin(((np.arange(q)*k+k*.5)%q)*np.pi/q)**2
 aa=h(a);bb=h(b)
 w=np.sqrt(aa*bb/((aa+bb)*a*b*h(1)+1e-120))
 def mult(x):
  u=x*w
  A=u.reshape(a,-1).sum(axis=0).repeat(a).reshape(-1,b).mean(axis=1)
  B=u.reshape(b,-1).sum(axis=0).repeat(b).reshape(-1,a).mean(axis=1)
  return 2*w*(np.sqrt(b/a)*np.tile(A,b)+np.sqrt(a/b)*np.tile(B,a))
 x=np.ones(q)
 for i in range(it):
  z=mult(x)
  x=z/z.mean()
 return np.dot(x,mult(x))/np.dot(x,x)
if __name__=='__main__':
 for a,b in [(1,3),(1,4),(1,5),(1,6),(2,7),(2,9),(3,11),(3,13),(4,15),(4,17),(5,19),(5,21),(8,31),(8,33),(10,39),(10,41),(15,59),(15,61),(21,83),(21,85),(50,199),(50,201)]:
  print(a,b,round(b/a,6),'op',round(grid(a,b,n=12000,it=48),6),'cyc',[(k,round(cyc(a,b,(a+b)*(a*b)**k),6))for k in range(6)if (a+b)*(a*b)**k < 8000],flush=True)
