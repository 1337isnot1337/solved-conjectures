from fam import *
import numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
Q=np.indices((6,)*6).reshape(6,-1)
a,b,c,x,y,z=Q
e=np.ones(len(a),int)
h=lambda i,j,k:(1<<i)|(1<<j)|(1<<k)
def good(F,i,j,k):
 return np.array([a.bit_count()<3 or a in F for a in range(64)])[h(i,j,k)]
def M3(a,b,c,x,y,z):
 j=np.array([36*a+6*b+x,36*a+6*c+y,36*b+6*c+z])
 A=[]
 for i,g in enumerate([(c,y,z),(b,x,z),(a,x,y)]):
  u=j[i] if i!=2 else j[i]
  s=(a,b,x)if i==0 else (a,c,y)if i==1 else (b,c,z)
  for l in range(2):
   t,d,m=(s[0],s[1],s[2])if not l else(s[1],s[0],s[2])
   u=t*36+d*6+m
   A.extend([u*12+g[0],u*12+g[1+l]+6])
 return np.array(A)
def make(j):
 P=M3(*Q[:,j])
 n=len(j)
 B=sp.csc_matrix((np.ones(12*n),P.T.ravel(),np.arange(n+1)*12),shape=(216*12,n))
 return B
def centr(alpha):
 u=np.arange(216)
 a,b,x=u//36,u//6%6,u%6
 k=np.arange(6)[None,None,:]
 L=np.stack([a,a],1)[:,:,None];R=np.stack([b,x],1)[:,:,None]
 P=(1+2*alpha)/6-alpha*((k==L).astype(float)+(k==R))
 return sp.eye(2592)-sp.diags(P.ravel())@sp.kron(sp.eye(432),np.ones((6,6)))
def orbit(a,b,c,x,y,z):
 return np.minimum.reduce([sum(6**(5-u)*v for u,v in enumerate(p))for p in [(a,b,c,x,y,z),(a,c,b,y,x,z),(b,a,c,x,z,y),(b,c,a,z,x,y),(c,b,a,z,y,x),(c,a,b,y,z,x)]])
def run(k,F,alpha):
 j=np.flatnonzero(good(F,a,b,x)&good(F,a,c,y)&good(F,b,c,z)&(orbit(*Q)==np.arange(len(a))))
 n=len(j);B=make(j);M=centr(alpha)@B
 A=sp.vstack([sp.csr_matrix(np.ones((1,n))),M])
 rhs=np.zeros(A.shape[0]);rhs[0]=1
 cst=sp.csr_matrix(M@np.ones((n,1)))
 bnd=sp.vstack([sp.csr_matrix([[float(n)]]),cst])
 A=sp.hstack([A,bnd]).tocsc()
 fn=np.zeros(n+1);fn[-1]=-n
 w=linprog(fn,A_eq=A,b_eq=rhs,method='highs-ipm',options={'threads':1})
 print(k,alpha,n,w.status,(-w.fun if w.success else w.message),flush=True)
if __name__=='__main__':
 for i,(F,g) in enumerate(orbits()):
  for r in [0,1/622]:run(i,F,r)
