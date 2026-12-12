import numpy as n
from scipy.optimize import minimize
from numpy.linalg import norm,eigh,svd,eigvalsh
import scipy.linalg as sla
rng=n.random.default_rng(2167463)
def pro(matrix,p):
 e,U=eigh(matrix)
 return (U*n.maximum(0,e)**p)@U.conj().T
def sumq(S,q):return (svd(S,compute_uv=False)**q).sum()
def gen(d):
 return (rng.standard_normal((d,d))+1j*rng.standard_normal((d,d)))/(3*d)**.5
def herm(d):
 W=gen(d)
 return (W+W.conj().T)/2
def Kfull(E,L,R,q):
 U,s,Vh=svd(E)
 a=s**2
 X=U.conj().T@L@U;Y=Vh@R@Vh.conj().T
 x=a[:,None]; y=a[None,:]
 r=q/2.
 with n.errstate(divide='ignore',invalid='ignore'):
  d=n.where(abs(x-y)<1.e-13,r*((x+y)/2)**(r-1),(x**r-y**r)/(x-y))
 H=(x+y)*d*.5;J=n.sqrt(x*y)*d
 return ((abs(X)**2+abs(Y)**2)*H+2*J*(X.conj()*Y).real).sum()
def K(M,X,q):
 return Kfull(pro(M,1/q),X,n.zeros_like(X),q)
def t(q,c,d):
 A,C,D=gen(d),gen(d),gen(d)
 def fun(a,ret=False):
  B=a.view(n.complex128).reshape(d,d); T=n.block([[A,C],[B,D]])
  if ret:return B,T
  def mul(X):
   U,s,V=svd(X)
   return (U*s**(q-1))@V
  Y=mul(T); W=c*mul(B)
  return ((Y.conj()*T).sum()+(W.conj()*B).sum()).real,(q*(Y[d:,:d]+W)).copy(order="C").view(n.float64).ravel()
 f=minimize(fun,n.zeros(2*d*d),jac=True,method="BFGS",options={'gtol':1.e-10,'maxiter':2000})
 B,T=fun(f.x,True);L,R=herm(d),herm(d)
 E=sla.block_diag(T,c**(1/q)*B)
 rr=q/2;M=pro(T@T.conj().T,rr)[d:,d:]+c*pro(B@B.conj().T,rr)
 N=pro(T.conj().T@T,rr)[:d,:d]+c*pro(B.conj().T@B,rr)
 z=n.zeros_like(L);Le=sla.block_diag(z,L,L);Re=sla.block_diag(R,z,R)
 reference=K(M,L,q)+K(N,R,q)
 lhs=Kfull(E,Le,Re,q)
 def value(t):return sumq(sla.expm(t*Le)@E@sla.expm(t*Re),q)
 eps=.00035/q
 fd=(value(eps)-2*value(0)+value(-eps))/(eps**2*(2*q))
 return norm(f.jac)/f.fun,1-lhs/reference,abs(fd/lhs-1)
for q in [2.005,2.07,2.25,2.5,2.75,3,3.5,3.95]:
 vals=n.array([t(q,c,d) for c in [0.,.2,5.] for d in (2,3,4) for _ in range(3)])
 print(q,len(vals),vals[:,0].max(),vals[:,1].min(),vals[:,2].max(),flush=True)
