import numpy as np
from numpy.linalg import eigvalsh,svd
from math import log
rng=np.random.default_rng(404562)
def f(x):
 v=eigvalsh((x+x.T.conj())/2)
 assert min(v)>-1.e-9
 v=v[v>0]
 return v@np.log(v)
def gen(n,complex):
 A=rng.uniform(-1,1,(n,n))
 if complex:A=A+1j*rng.uniform(-1,1,(n,n))
 return A@A.conj().T/n
def check(g,M,d):
 T=M@np.kron(g,np.eye(d))
 s=np.linalg.svd(T,compute_uv=False)
 di=np.array([[f(T[i*d:(i+1)*d,j*d:(j+1)*d])for j in range(g.shape[1])]for i in range(2)])
 cells=np.array([[svd(T[i*d:(i+1)*d,j*d:(j+1)*d],compute_uv=False)for j in range(g.shape[1])]for i in range(2)])
 C=cells.sum(axis=2);G=C@g.T
 assert abs(f(M)-s@np.log(np.maximum(s,1.e-70)))<1.e-8
 der=f(M)-f(G)-(g*(di-C*np.log(np.maximum(C,1.e-70)))).sum()
 def gap(p):
  return (s**p).sum()-(svd((cells**p).sum(axis=2)**(1/p),compute_uv=False)**p).sum()
 eps=3e-5
 num=(gap(1+eps)-gap(1-eps))/(2*eps)
 assert abs(der-num)<2.e-7, (num,der)
 assert der>=-1.e-8
 return [der,num-der,gap(1.0001),gap(1.17),gap(1.63)]
res=[]
for d in (2,3,6):
 for m in (1,2,3,4):
  for i in range(6):
   # Mix frames on both sides of the axis.
   a=rng.uniform(-0.146,0.146,m); b=np.sqrt(rng.dirichlet(np.ones(m)))
   g=np.hstack([u*np.array([[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]])for t,u in zip(a,b)])
   eye=np.eye(d)
   A=3*eye+gen(d,i%2); D=3*eye+gen(d,i%2); B=eye+.4*gen(d,i%2)
   M=np.block([[A,B],[B,D]])
   res.append(check(g,M,d))
g=np.array([[.8,.6],[-.6,.8]])
for d in (2,3,4):
 for i in range(6):
  A=gen(d,True)
  H=np.diag(rng.uniform(1.,1.22,d))
  M=np.block([[A,A@H],[H@A,H@A@H]])
  # Equality normal form uses the alternative factorization giving positive cells.
  W=np.linalg.cholesky(A)
  M=np.block([[W.T.conj()@W,W.T.conj()@H@W],[W.T.conj()@H@W,W.T.conj()@H@H@W]])
  res.append(check(g,M,d))
for v in [np.array(res[:72]),np.array(res[72:])]:print(len(v),v.min(axis=0),v.max(axis=0))
