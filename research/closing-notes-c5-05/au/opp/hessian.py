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
 r=q/2;mu=1+.65*(r-1)
 z=n.zeros((d,d),complex)
 V=n.diag(rng.uniform(.46,.78,d));v=n.linalg.inv(V)
 U=gen(d)*min((r-1)*.23,.17)
 while True:
  K1=n.eye(d)*1.05**(r-1);K2=K1+c*pro(U@U.conj().T,r-1)
  W=U@v; Z=n.block([[K1,-K2@W],[-W.conj().T@K2,mu*pro(V,q-2)+W.conj().T@K2@W]])
  F=n.vstack([U,V]); RR=pro(Z,1/(r-1))-F@F.conj().T
  if eigvalsh(Z)[0]>1.e-3 and eigvalsh(RR)[0]>1.e-3:break
  U/=2.
 D=pro(RR[d:,d:],.5);C=RR[:d,d:]@n.linalg.inv(D);A=pro(RR[:d,:d]-C@C.conj().T,.5)
 T=n.block([[A,C,U],[z,D,V]])
 G=pro(T@T.conj().T,r-1)@T
 M=D@G[d:,d:2*d].conj().T
 N=A.conj().T@G[:d,:d];stat=norm(G[:d,2*d:]+c*pro(U@U.conj().T,r-1)@U)+norm(G[d:,2*d:]-mu*pro(V,q-1))
 assert min(eigvalsh(M)[0],eigvalsh(N)[0])>0
 E=sla.block_diag(T,c**(1/q)*U,z)[:,:4*d]
 X,Y,H=herm(d),herm(d),herm(d)
 Le=sla.block_diag(z,X,z,z);Re=sla.block_diag(Y,z,H,H)
 reference=K(M,X,q)+K(N,Y,q)
 lhs=Kfull(E,Le,Re,q)-mu*Kfull(V,X,H,q)
 def value(t):return sumq(sla.expm(t*Le)@E@sla.expm(t*Re),q)-mu*sumq(sla.expm(t*X)@V@sla.expm(t*H),q)
 eps=.0007/q
 fd=(value(eps)-2*value(0)+value(-eps))/(eps**2*(2*q))
 return stat,1-lhs/reference,abs(fd-lhs)/reference
for q in [2.005,2.07,2.25,2.5,2.75,3,3.5,3.95,4.4,6,9]:
 vals=n.array([t(q,c,d) for c in [0.,.2,5.] for d in (2,3,4) for _ in range(3)])
 print(q,len(vals),vals[:,0].max(),vals[:,1].min(),vals[:,2].max(),flush=True)
